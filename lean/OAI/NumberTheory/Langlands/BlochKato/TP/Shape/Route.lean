module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RadPulse

/-!
# Through-one packet costs with radial depth and an absolute loss
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U}

/-- Cost `r • a + e`, depth `r − b`. Typically nonnegative e and b. -/
def route (X : Shape B ℝ) (a e : U) (b : ℝ) : AddSubgroup B.Trunc :=
  (X.strip .unit a e 1 (-b)).comap B.truncVal

variable {X : Shape B ℝ} {a a' e e' : U} {b b' : ℝ} {x y : B.Trunc}

lemma mem_route : x ∈ X.route a e b ↔ x.val ∈ X.strip .unit a e 1 (-b) := Iff.rfl

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

namespace Regular

variable (h : X.Regular)
include h

lemma costs_closed : B.Closed := by
  intro I d e x he hx
  change x ∈ B.wire I d
  rw [← h.zero]
  refine h.closed he (e := 0) le_rfl (fun ε hε => ?_)
  rw [smul_zero, sub_zero, h.zero]
  exact hx ε hε

lemma route_mono (ha : a ≤ a') (he : e ≤ e') (hb : b ≤ b') :
    X.route a e b ≤ X.route a' e' b' := by
  intro x hx
  rw [mem_route] at *
  refine h.family_mono le_rfl (fun _ hr => ?_) (fun _ _ => ?_) hx
  · exact add_le_add (smul_le_smul_of_nonneg_left ha hr.1) he
  · exact add_le_add le_rfl (neg_le_neg hb)

lemma route_zero (a : U) :
    X.route a 0 0 = (X.sensor a 1).toAddSubgroup := by
  ext
  rw [mem_route, neg_zero, strip_zero]
  exact h.mem_sensor.symm

lemma mul_mem_route (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hx : x ∈ X.route a e b) (hy : y ∈ X.route a e' b') :
    x * y ∈ X.route a (e + e') (b + b') := by
  rw [mem_route] at hx hy ⊢
  rw [Spectrum.Trunc.val_mul, ← B.slice_upto 1 one_pos, neg_add]
  exact h.slice_mem_family _ (h.mul_mem_strip (.inr (by simpa)) (.inr (by simpa)) hx hy)

lemma sensor_le_route (hb : 0 ≤ b) :
    (X.sensor a (1 - b)).toAddSubgroup ≤ X.route a 0 b := by
  intro x hx
  refine mem_route.mpr (h.family_mono le_rfl (fun _ _ => by rw [add_zero])
    (fun r hr => ?_) (h.mem_sensor.mp hx))
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right (show r ≤ 1 from hr.2) hb]

lemma slice_route_strip (hx : x ∈ X.route a e b) (I : Band) :
    B.slice I x.val ∈ X.strip I a e 1 (-b) :=
  h.slice_mem_family I (mem_route.mp hx)

lemma slice_mem_route (hx : x ∈ X.route a e b) (I : Band) :
    B.onTrunc.slice I x ∈ X.route a e b := by
  rw [mem_route, B.val_slice, ← B.mem_part.mp (B.slice_mem_part_of_mem I x.val_mem)]
  exact h.slice_mem_family _ (h.slice_route_strip hx I)

lemma cut_mem_route (hx : x ∈ X.route a e b) (r : ℝ) :
    B.onTrunc.cut r x ∈ X.route a e b := by
  by_cases hr : 0 < r
  · rw [← B.onTrunc.slice_upto r hr]
    exact h.slice_mem_route hx _
  · rw [B.onTrunc.cut_nonpos (le_of_not_gt hr)]
    exact zero_mem _

lemma route_of_strip {I : Band} (hx : x.val ∈ X.strip I a e 1 (-b)) :
    x ∈ X.route a e b := by
  rw [mem_route, ← B.mem_part.mp x.val_mem]
  exact h.slice_mem_family _ hx

lemma truncate_mem_route {I : Band} {z : R} (hz : z ∈ X.strip I a e 1 (-b)) :
    B.truncate z ∈ X.route a e b := by
  rw [mem_route, B.val_truncate, ← B.slice_unit]
  exact h.slice_mem_family _ hz

lemma truncate_mem_route_of_cone {I : Band} (hb : 0 ≤ b)
    {z : R} (hz : z ∈ X.cone I a (1 - b)) :
    B.truncate z ∈ X.route a 0 b := by
  apply h.sensor_le_route hb
  apply h.mem_sensor.mpr
  rw [B.val_truncate, ← B.slice_unit]
  exact h.slice_mem_family _ hz

lemma slice_route_cone (hx : x ∈ X.route a 0 b) {I : Band} {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : b ≤ δ * I.lo) :
    B.slice I x.val ∈ X.cone I a (1 - δ) := by
  refine h.family_mono le_rfl (fun _ _ => by rw [add_zero]) (fun r hr => ?_)
    (h.slice_route_strip hx I)
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hr.1 hδ]

lemma absorb_route (hx : x ∈ X.route a e b) {t : ℝ} (ht : 0 ≤ t)
    (ha : a ≤ a') (he : t • a + e ≤ t • a' + e')
    (hc : B.onTrunc.cut t x ∈ X.route a' e' b) :
    x ∈ X.route a' e' b := by
  let I : Band := ⟨t, max t 1, ht, le_max_left .., one_pos.trans_le (le_max_right ..)⟩
  have eq : B.onTrunc.slice I x + B.onTrunc.cut t x = x := by
    rw [B.onTrunc.slice_apply, sub_add_cancel]
    exact Spectrum.Trunc.ext ((x.below.mono (le_max_right ..)).eq)
  rw [← eq]
  refine add_mem (h.route_of_strip (I := I) ?_) hc
  rw [B.val_slice]
  refine h.family_mono le_rfl (fun r hr => ?_) (fun _ _ => le_rfl) (h.slice_route_strip hx I)
  rw [← sub_add_cancel r t, add_smul, add_smul, add_assoc, add_assoc]
  exact add_le_add (smul_le_smul_of_nonneg_left ha (sub_nonneg.mpr hr.1)) he

lemma cut_route_of_route {Y : Shape B ℝ} (k : Y.Regular)
    (hx : x ∈ Y.route a e b') (b : ℝ) :
    B.onTrunc.cut b x ∈ X.route a e b := by
  by_cases hb : 0 < b
  · apply h.route_of_strip (I := .upto b hb)
    rw [strip, B.val_cut, ← B.slice_upto b hb, h.family_nonpos]
    · exact k.family_le _ _ _ (k.slice_route_strip hx _)
    · exact fun r hr => by simpa using (show r ≤ b from hr.2)
  · rw [B.onTrunc.cut_nonpos (le_of_not_gt hb)]
    exact zero_mem _

end Regular
omit [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
lemma flat_route (a e : U) (b : ℝ) :
    (flat B ℝ).route a e b = (B.ribbon .unit a e).comap B.truncVal := by
  rw [route, strip, flat_family]

end OAI.NumberTheory.Langlands.BlochKato.TP.Shape
