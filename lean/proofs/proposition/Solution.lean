import Target
import Grouping

lemma Loss.strictGap :
    1 / (1 + Real.sin (5 * Real.pi / 6 / 2)) < Loss.eta := by
  let x := 5 * Real.pi / 6 / 2
  have hp := Real.pi_pos
  have hs : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by unfold x; linarith) (by unfold x; linarith)
  have hc := Real.cos_two_mul x
  rw [show 2*x = Real.pi - Real.pi/6 by unfold x; ring, Real.cos_pi_sub,
    Real.cos_pi_div_six] at hc
  have hr : 3/2 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have ht : 23/25 < Real.sin x := by
    nlinarith [Real.sin_sq_add_cos_sq x]
  change 1/(1+Real.sin x) < 25/48
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hp := Real.pi_pos
  obtain ⟨n,r,_,hr,_,hbad⟩ := h (5*Real.pi/6) (by positivity) (by linarith)
    Loss.eta Loss.strictGap (by norm_num [Loss.eta])
  exact hbad (Loss.feasible r (fun y => (Loss.selfDot (r y)).trans (hr y)))
