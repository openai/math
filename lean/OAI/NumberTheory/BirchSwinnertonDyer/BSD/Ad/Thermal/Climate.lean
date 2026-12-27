module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.SwitchBoard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ambient.Gaussian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.ConvLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Disp

/-!
# Snow displacement estimate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal

open H2 Real MeasureTheory

namespace Storm
section Cropping
variable {X : Type*} [Lattice X] [MetricSpace X] [Shifted X] [Loose X] [Tight X]


variable {R : ℝ}

private theorem clip (x y : X) (h : 0 ≤ R) :
    dist y (crop x R y)^2 ≤ 2 * (dist x y^2 - dist x (crop x R y)^2) := by
  let a := shift (-R) x
  let b := shift R x
  let z := y ⊔ a
  have u : a ≤ x := by simpa [a] using monotone_shift_left x (neg_nonpos.mpr h)
  have v : x ≤ b := by simpa [b] using monotone_shift_left x h
  have p : dist y z ^ 2 + dist x z ^ 2 ≤ dist x y ^ 2 := by
    have t := dist_sq_clip_le x y a
    rw [inf_eq_right.mpr u,sup_eq_left.mpr u, inf_comm y,
      ← (near y a).dist_eq] at t
    exact t
  have q : dist x (crop x R y)^2 + dist z (crop x R y)^2 ≤ dist x z^2 := by
    have t := dist_sq_clip_le x z b
    rw [inf_eq_left.mpr v,sup_eq_right.mpr v, sup_comm z,(near b z).dist_eq] at t
    exact t
  apply (pow_le_pow_left₀ dist_nonneg (dist_triangle y z (crop x R y)) 2).trans
  nlinarith [sq_nonneg (dist y z - dist z (crop x R y))]

theorem loss (x y : X) (h : 0 < R)
    (i : Integrable (fun t => t^4) (disp x y)) :
    dist y (crop x R y)^2 ≤ 2 * ((∫ t, t^4 ∂disp x y) / R^2) := by
  apply (clip x y h.le).trans
  gcongr
  have j := disp_integrable_sq x (crop x R y)
  rw [← (near x y).disp_sq, ← (near x (crop x R y)).disp_sq,disp_crop,
    integral_map (by fun_prop) (by fun_prop)]
  rw [disp_crop,integrable_map_measure (by fun_prop) (by fun_prop)] at j
  simp only [Function.comp_def] at j
  rw [← integral_sub (disp_integrable_sq x y) j, ← integral_div]
  refine integral_mono ((disp_integrable_sq x y).sub j) (i.div_const _) ?_
  intro t
  change t^2 - min (max t (-R)) R ^ 2 ≤ t^4 / R^2
  rw [le_div_iff₀ (by positivity)]
  by_cases p : R^2 ≤ t^2
  · rw [show t^4 = t^2*t^2 by ring]
    exact mul_le_mul (sub_le_self _ (sq_nonneg _)) p (sq_nonneg _) (sq_nonneg _)
  rw [max_eq_left (by nlinarith),min_eq_left (by nlinarith),sub_self,zero_mul]
  positivity

theorem noclip (z x y : X) (h : 0 ≤ R) :
    dist (crop z R x) (crop z R y) ^ 2 ≤ (R - -R) * (gap x y + gap y x) := by
  rw [← (near (crop z R x) (crop z R y)).dist_sup_inf,dist_comm]
  obtain ⟨a,b⟩ := crop_bounds z x h
  obtain ⟨c,d⟩ := crop_bounds z y h
  apply (dist_sq_le_vol_window (le_inf a c) inf_le_sup (sup_le b d)).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have k (x y) : gap (crop z R x) (crop z R y) ≤ gap x y :=
    (gap_inf_le ..).trans (gap_sup_le ..)
  refine le_trans ?_ (add_le_add (k x y) (k y x))
  rw [gap,gap_inf,inf_comm (crop z R y)]
  linarith

end Cropping

open ProbabilityTheory
variable (w : Storm)

abbrev x := (snow w.S).val
abbrev y := w.x.act w.g.change

def cloud := gaussianReal 0 (Info.bits Hot).toNNReal

theorem law : disp 0 w.x = Measure.map (fun t => t*w.k) cloud := by
  have u : disp 0 (0 : Cloud w.S.e (w.S.fullReg Bit)) = Measure.dirac 0 := by
    simpa using w.S.a.disp_zero_q (w.S.fullReg Bit) 0
  rw [x,snow,Core.val_ten,Core.val_zero,← Cloud.ten_zero_zero
      (A:=w.S.fullReg Hot) (B:=w.S.fullReg Bit), Cloud.disp_ten,u]
  rw [w.S.a.disp_zero_q,← w.S.a.q_zero, w.S.a.dist_q_sq, w.S.rate_fullReg]
  simp [cloud,gaussianReal_map_mul_const,k]
  rw [mul_comm (Info.bits Hot), toNNReal_mul (sq_nonneg _)]
  congr 2
  ext; simp [toNNReal_of_nonneg]

def D := √(2 * ∫ t, t^4 ∂cloud)

def rate := w.k * exp (-w.a/48)

def R := w.k * exp (w.a/48)

theorem rate_pos : 0 < w.rate := mul_pos w.kpos (exp_pos _)

theorem Rpos : 0 < w.R := mul_pos w.kpos (exp_pos _)

theorem brush : dist w.x (crop 0 w.R w.x) ≤ D * w.rate := by
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) w.rate_pos.le)
  apply (loss 0 w.x w.Rpos ?_).trans
  · rw [w.law, integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_pow, integral_mul_const]
    rw [sq_sqrt (by positivity)]
    apply le_of_eq
    have := w.kpos
    unfold R rate
    rw [neg_div, exp_neg]
    field_simp
  · rw [w.law,integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def,mul_pow]
    apply Integrable.mul_const
    rw [← integrable_norm_iff (by fun_prop)]
    simp only [norm_pow]
    unfold cloud
    exact (memLp_id_gaussianReal' _ (by simp)).integrable_norm_pow (by decide)

theorem drift : dist 0 ((0 : Cloud w.S.e (tray w.S)).act w.g.change) ≤ w.rate := by
  have b (_ : ℕ) : (flash (exp (-w.a*w.S.k))).Bound (exp (-w.a*w.S.k)) := by
    rw [flash]
    nth_rw 2 [← Complex.norm_of_nonneg (exp_pos _).le]
    exact bound_tx ..
  rw [w.cloudy.eq,Cloud.dist_act_reindex _ (.powered b), Cloud.perm_zero]
  apply (Cloud.dist_zero_powered_le b).trans
  unfold rate
  apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le w.klarge)
  rw [exp_le_exp]
  change -w.a * w.k ≤ _
  nlinarith [w.dry,w.klarge]

theorem acted : ((snow w.S).act w.g).val = w.y := by
  rw [w.cloudy.val_act, ← w.cloudy.eq]

theorem skim : dist (crop 0 w.R w.x) (crop 0 w.R w.y) ≤ 33 * w.rate := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) w.rate_pos.le)
  apply (noclip 0 w.x w.y w.Rpos.le).trans
  have u : vol w.y = 0 := w.acted ▸ ((snow w.S).act w.g).property
  have v : vol w.x = 0 := (snow w.S).property
  have b : vol (w.y ⊔ w.x) ≤ 262 * w.h := w.bound
  rw [gap,gap,u,v,sup_comm w.x,sub_zero]
  apply (mul_le_mul_of_nonneg_left (add_le_add b b) (by linarith [w.Rpos])).trans
  have e : w.R * w.h = w.rate^2 := by
    unfold R h rate
    rw [mul_mul_mul_comm, mul_pow, ← exp_add, ← exp_nat_mul]
    ring_nf
  nlinarith

theorem away : dist (crop 0 w.R w.y) w.y ≤ 2 * w.rate + D * w.rate := by
  refine (dist_triangle _ ((crop 0 w.R w.x).act w.g.change) _).trans (add_le_add ?_ ?_)
  · rw [crop_map _ (Cloud.act_sup w.g.ready) (Cloud.act_inf w.g.ready) (Cloud.act_shift w.g.ready)]
    exact (dist_crop_left ..).trans (by gcongr; exact w.drift)
  · rw [dist_comm,y, Cloud.dist_act w.g.ready]
    exact w.brush

theorem displacement : w.S.μ * dist (snow w.S) ((snow w.S).act w.g) ≤
    (35 + 2*D) * √2 * exp (-(1/48)*w.a) := by
  change _ * dist w.x (((snow w.S).act w.g).val) ≤ _
  rw [w.acted]
  have p := (dist_triangle4 w.x _ _ w.y).trans (add_le_add (add_le_add w.brush w.skim) w.away)
  apply (mul_le_mul_of_nonneg_left p w.S.μ_pos.le).trans
  apply le_of_eq
  rw [show -(1/48)*w.a = -w.a/48 by ring]
  unfold World.μ rate k
  have := w.S.k_pos
  field_simp
  ring

end Storm

theorem climate : Climate := by
  refine ⟨(35 + 2*Storm.D) * √2, 1/48, by unfold Storm.D; positivity, by norm_num,
    fun S a h g p => ?_⟩
  exact Storm.displacement ⟨S,a,h,g,p⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
