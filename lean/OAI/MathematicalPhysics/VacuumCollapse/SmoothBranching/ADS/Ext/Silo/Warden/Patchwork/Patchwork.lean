module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.RepairTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# The quiet repair

Elementary algebra, symmetry and representatives; width by checking
each price disk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Patchwork

set_option autoImplicit false

noncomputable section

open ZoomCalc

open Ultra T.Glide
open scoped Matrix

variable [Zoom]

def arg (a : Ann K) (x : K4) : K := repairArg ((a.pitch x - a.p₀) / a.quiet)

variable {a : Ann K} {w : ℝ} (h : a.toSpine.Regular w) (V : Cloth K) {x : K4}

lemma formula : repairK a V x = V x + K.smoothTransition (arg a x) • (a.gCart x - V x) := rfl

include h

lemma tube (hx : a.Quiet (a.pitch x)) : x ∈ a.tube := h.near_wide (h.quiet_near hx)

lemma arg_neg (hx : ¬ a.Quiet (a.pitch x)) : arg a x < 0 := by
  have one : 1 ≤ |(a.pitch x - a.p₀) / a.quiet| := by
    rw [abs_div, abs_of_pos h.quiet.pos, le_div_iff₀ h.quiet.pos, one_mul]
    exact le_of_not_gt hx
  have sq := pow_le_pow_left₀ zero_le_one one 2
  rw [sq_abs] at sq
  unfold arg repairArg
  linarith

lemma outer (hx : ¬ a.Quiet (a.pitch x)) : repairK a V x = V x := by
  rw [formula, K.smoothTransition.zero_of_nonpos (arg_neg h hx).le, zero_smul, add_zero]

lemma inner (hx : |a.pitch x - a.p₀| ≤ a.quiet / 2) : repairK a V x = a.gCart x := by
  have b : |(a.pitch x - a.p₀) / a.quiet| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h.quiet.pos, div_le_iff₀ h.quiet.pos]
    linarith
  have one : 1 ≤ arg a x := by
    have sq := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at sq
    unfold arg repairArg
    linarith
  rw [formula, K.smoothTransition.one_of_one_le one, one_smul, add_sub_cancel]

lemma price {p : ℝ} (hp : a.Quiet (a.pitch x) → Price p (a.gCart x - V x)) :
    Price p (repairK a V x - V x) := by
  by_cases hx : a.Quiet (a.pitch x)
  · rw [formula, add_sub_cancel_left]
    simpa only [zero_add] using (Price.smoothTransition (arg a x)).smul (hp hx)
  · rw [outer h V hx, sub_self]
    exact Price.zero

lemma symm (hv : (V x).IsSymm) : (repairK a V x).IsSymm := by
  by_cases hx : a.Quiet (a.pitch x)
  · rw [formula]
    exact hv.add (((h.cart_symm (tube h hx)).sub hv).smul _)
  · rwa [outer h V hx]

lemma time {t : K} (hv : V (AxK.shiftT t x) = V x) :
    repairK a V (AxK.shiftT t x) = repairK a V x := by
  by_cases hx : a.Quiet (a.pitch x)
  · simp only [formula, arg, h.pitch_time, hv, (h.toric (tube h hx)).time t]
  · rw [outer h V hx, outer h V (by rwa [h.pitch_time]), hv]

lemma axial {z : K} (hv : V (AxK.rot z x) = AxK.rotM z * V x * (AxK.rotM z)ᵀ) :
    repairK a V (AxK.rot z x) = AxK.rotM z * repairK a V x * (AxK.rotM z)ᵀ := by
  by_cases hx : a.Quiet (a.pitch x)
  · simp only [formula, arg, h.pitch_rot, hv, (h.toric (tube h hx)).axial, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]
  · rw [outer h V hx, outer h V (by rwa [h.pitch_rot]), hv]

public lemma rev (hv : AxK.ReversibleAt V x) : AxK.ReversibleAt (repairK a V) x := by
  unfold AxK.ReversibleAt at *
  by_cases hx : a.Quiet (a.pitch x)
  · have g := h.rev (tube h hx)
    unfold AxK.ReversibleAt at g
    simp only [formula, arg, h.pitch_rev, hv, g, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]
  · rw [outer h V hx, outer h V (by rwa [h.pitch_rev]), hv]

public lemma outside (hr : 4 ≤ Hall.radius x) : ¬ a.Quiet (a.pitch x) := by
  intro hx
  obtain ⟨ha, hb⟩ := h.locus (tube h hx)
  have eq : (Hall.radius x) ^ 2 = (AxK.cylrad x) ^ 2 + (x 3) ^ 2 := by
    rw [Hall.radius, Hall.length, dotProduct, Fin.sum_univ_three]
    change (K.sqrt (x 1 * x 1 + x 2 * x 2 + x 3 * x 3)) ^ 2 = _
    simp only [← sq]
    rw [AxK.cylrad, K.sq_sqrt (by positivity), K.sq_sqrt (by positivity)]
  have upper : |AxK.cylrad x| ≤ 3.1 := by rw [abs_le]; constructor <;> linarith [abs_lt.mp ha]
  have sq₁ := pow_le_pow_left₀ (abs_nonneg _) upper 2
  have sq₂ := pow_le_pow_left₀ (abs_nonneg _) hb.le 2
  rw [sq_abs] at sq₁ sq₂
  linarith [pow_le_pow_left₀ (by positivity) hr 2]

lemma far (hr : 4 ≤ Hall.radius x) : repairK a V x = V x :=
  outer h V (outside h hr)

lemma models {V' G' : Hy (Cloth ℝ)} {p q : Hy ℝ} {f : Hy ((Fin 4 → ℝ) → ℝ)}
    (hp : Reads a.p₀ p) (hq : Reads a.quiet q) (hf : Models a.pitch f)
    (hg : ModelsOn a.gCart G' a.tube) (hv : Models V V') :
    Models (repairK a V) (fun x => V' x +
      Real.smoothTransition (repairArg ((f x - p) / q)) • (G' x - V' x)) := by
  intro x hx y hy
  have r : Reads (arg a x) (repairArg ((f y - p) / q)) :=
    (Reads.ofNat 2).sub ((Reads.ofNat 4).mul
      ((((hf hx hy).sub hp).div hq h.quiet.pos.ne').pow 2))
  have v := hv hx hy
  by_cases t : a.Quiet (a.pitch x)
  · rw [formula]
    exact v.add (r.smoothTransition.smul ((hg (tube h t) hy).sub v))
  · rw [outer h V t]
    refine v.congr ((r.ev_lt Reads.zero (arg_neg h t)).mono (fun hb => ?_))
    simp only [Real.smoothTransition.zero_of_nonpos hb.le, zero_smul, add_zero]

lemma lifts (hv : Lifts V) : Lifts (repairK a V) := by
  obtain ⟨_, m⟩ := hv
  obtain ⟨_, f⟩ := h.pitch_lifts
  obtain ⟨_, g⟩ := h.cart_reg.lifts
  exact ⟨_, models h V (Reads.rep _) (Reads.rep _) f g m⟩

variable [ArcTheory]

lemma arg_price (hx : a.Quiet (a.pitch x)) {y : K4} (hy : y ∈ disc (3 * w) x) : Price 0 (arg a y) := by
  have unit : Price 0 ((a.pitch x - a.p₀) / a.quiet) := by
    apply Price.one.of_abs_le
    rw [abs_one, abs_div, abs_of_pos h.quiet.pos, div_le_iff₀ h.quiet.pos, one_mul]
    exact le_of_lt hx
  have tx := tube h hx
  have diff : Price w (a.pitch y - a.pitch x) := by
    have m : y ∈ disc w x := disc_anti (by linarith [h.width]) hy
    have q : Price (3 * w) (y - x) := High.price hy
    have p := (h.pitch_reg.hol x tx).price_sub_disc (h.pitch_reg.val x tx) m mem_disc_self q
    rwa [show -w + 3 * w - w = w by ring] at p
  have unit' : Price 0 ((a.pitch y - a.p₀) / a.quiet) := by
    rw [show a.pitch y - a.p₀ = (a.pitch y - a.pitch x) + (a.pitch x - a.p₀) by ring, add_div]
    refine Price.add ?_ unit
    simpa only [div_eq_mul_inv, add_neg_cancel] using diff.mul h.quiet.inv
  refine (Price.ofNat 2).sub ?_
  simpa using (Price.ofNat 4).mul (unit'.pow 2)

variable [ElemTheory]

lemma width (hv : UniformZ w V) : UniformZ (3 * w) (repairK a V) := by
  have le : w ≤ 3 * w := by linarith [h.width]
  refine ⟨lifts h V hv.lifts, fun x => ?_⟩
  by_cases ex : ∃ y ∈ disc (3 * w) x, a.Quiet (a.pitch y)
  · obtain ⟨y, hy, q⟩ := ex
    rw [← disc_eq hy]
    have m := tube h q
    have p := (h.pitch_reg.hol y m).mono (disc_anti le)
    have f : Hol (arg a) (disc (3 * w) y) := by
      unfold arg repairArg
      simp_rw [div_eq_mul_inv]
      exact (Hol.const _).sub ((Hol.const _).mul (((p.sub (.const _)).mul (.const _)).pow 2))
    have wgt : Hol (fun x => K.smoothTransition (arg a x)) (disc (3 * w) y) := by
      intro g hg d
      exact (f hg d).smoothTransition fun t ht =>
        (arg_price h q (d ht)).sub (arg_price h q (d zero_mem_delta))
    have m' := (hv.hol y).mono (disc_anti le)
    exact m'.add (wgt.smul (((h.cart_reg.hol y m).mono (disc_anti le)).sub m'))
  · push Not at ex
    exact ((hv.hol x).mono (disc_anti le)).congr (fun _ hy => (outer h V (ex _ hy)).symm)

public theorem law : RepairLaw a V w where
  inner _ := inner h V
  outer _ := outer h V
  width := width h V
  models l := models h V l.p₀ l.quiet l.pitch l.gCart
  price _ := price h V
  far _ := far h V
  symm _ := symm h V
  time := time h V
  axial := axial h V

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Patchwork
