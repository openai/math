module

public import OAI.NumberTheory.Langlands.FocusMeter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Focus.FocusLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FocusClaim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
# The arithmetic focus estimate

Before taking the vanishing-focus limit. At width w with focus lens m,
payable ranks are bounded in terms of two capacities common to all
horizontal witnesses. One from the kernel, one from its (discounted)
quotient. See `ArithmeticIntersections.Arith.FocusClaim` for the mechanism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Focus

open scoped Ac
open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T W X : C}
variable {R : Arith} {F : TFun C R.B} {f : S.Emb (R.wireOver F)}

open MeasureTheory

variable {k : S.pred W} (j : Frame f k)

namespace Frame

/-- Saturated focus kernel. -/
def K : R.C := j.rat.subbundle.obj

private theorem row_aux {A B B' Q : R.C} {u : Mor A B} {w : Mor B Q}
    (h : ShortExactA u w) (i : IsoA B B') :
    ShortExactA (u ≫ₐ i.hom) (i.inv ≫ₐ w) := by
  apply h.of_iso (IsoA.refl _) i (IsoA.refl _) <;> simp

/-- The arithmetic focus quotient map, including spectator. -/
def out (X : C) : Mor (R.obj (F (X ⊗ₒ W))) (R.obj (F X) ⊗ₒ R.obj j.Q) :=
  R.obj.map (j.map X)

private local instance bundle_obj (A : R.B) : IsBundle (R.obj A) := by
  let A' : R.Bundle := A
  change IsBundle A'.obj
  infer_instance

private theorem row (X : C) : ∃ u : Mor (R.obj (F X) ⊗ₒ j.K) _,
    ShortExactA u (j.out X) := by
  have h := row_aux ((R.exact_left (R.obj (F X))) (Bundle.sat (F W) (f k)).short)
    (R.obj.iso (F.mul X W))
  exact ⟨_, h⟩

private theorem clear_aux (A : R.Bundle) {x : A.Cut} (h : A.Clear x) :
    A.Rational x ∧ ∀ ν, R.chi ν (A.sat x).obj = ν * R.rank x.obj := by
  unfold Bundle.Clear at h
  have rat := Bundle.d_ne_bot.mp (by rw [h]; simp)
  refine ⟨rat, fun ν => ?_⟩
  rw [rat.d_eq, EReal.coe_eq_zero] at h
  rw [chi, h, zero_add, ← A.rank_fiber, rat.fiber_sat]

variable {v : R.Place}

/-- Arithmetic image of a horizontal witness. -/
def image (a : S.pred (X ⊗ₒ W)) :
    Sb (R.obj (F X ⊗ₒ j.Q)) :=
  (R.obj.map (j.map X)).push (Bundle.sat (F _) (f a))

private theorem obj_mass (f : S.Emb (R.wireOver F)) (X : C) :
    R.rk (R.obj (F X)) = S.mass X :=
  (Bundle.rank_eq_rk (F X)).symm.trans (WinRead.rank_map_wire f _)

theorem image_lower [R.Compatible] [DeviationAPI]
    {a : S.pred (X ⊗ₒ W)}
    (n : Bundle.Neutral (F X))
    (ha : Bundle.Clear (F _) (f a)) (ν : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ν * rk a ≤ S.mass X * R.capacity ν j.K +
      (S.mass X * R.capacity (ν - v.weight * D) (R.obj j.Q) +
        R.deg ((v.reduce (-D) 0).sub (j.image a)).obj) := by
  obtain ⟨u,hu⟩ := j.row X
  have claim := v.claim_window hu ν hD (Bundle.sat (F _) (f a))
  have hX : NeutralObj (R.obj (F X)) := Bundle.neutral_iff.mp n
  rw [hX.capacity_tensor, hX.capacity_tensor, obj_mass f,
    ← (v.reduce_rightExact ..).sub_push] at claim
  rw [← f.rk_app a]
  exact le_trans ((clear_aux _ ha).2 ν).symm.le claim

variable [RankQuotients.{0}] {s : Specialization v} [s.Good]

theorem slot_image {a : S.pred (X ⊗ₒ W)}
    (ha : Bundle.Clear (F _) (f a)) (e : v.Eval) (d : ℝ) :
    j.slot (s := s) (e := e) (d := d) a = e.face (-d) 0 (j.image a) := by
  unfold slot
  rw [WinRead.chamber_sp, Place.Eval.atSp, ← (e.Q _ _).app_map]
  refine congrArg (e.Q _ _).app ?_
  change ((v.reduce (-d) 0).map (R.obj.map (j.map X))).push (s.sp _ _ _ _) = _
  rw [image, (v.reduce_rightExact ..).sub_push]
  congr 1
  exact s.sp_eq_spRat _ _ (clear_aux _ ha).1

/-- Frame-wise error rate in the lower estimate. The chosen capacity
charge ν is ultimately the profile mass; r ν = m. -/
def penalty (u ν : ℝ) :=
  (R.capacity ν j.K + R.capacity (ν - u) (R.obj j.Q)) / ν

theorem lower [R.TraceKit] [R.Compatible] [DeviationAPI]
    {H : S.Sub} (n : Bundle.Neutral (F X))
    (cl : ∀ a : S.pred (X ⊗ₒ W), H.mem a → Bundle.Clear (F _) (f a))
    {d : v.Eval → ℝ} (i : Integrable d (law v)) (hd : ∀ e, 0 ≤ d e)
    (g : ∀ e, (WinRead.chamber e s f (d e)).Good (d e))
    {u r ν : ℝ} (hu : 0 ≤ u) (hw : S.mass W = r * u) (hp : 0 < ν)
    (he : S.mass W - rk k = r * ν)
    {ε} (herr : S.mass X * (j.penalty u ν +
      r * ((∫ e, d e ∂law v) - held d (u/v.weight))) ≤ ε) (ρ : Mor T W) :
    (lensRoll (fun e => WinRead.chamber e s f (d e)) H ρ k).Lower
      (law v) r X ((S.mass T - r * ∫ e, d e ∂law v) * S.mass X) ε := by
  intro a ha
  let D := u / v.weight
  have hD : 0 ≤ D := div_nonneg hu v.weight_pos.le
  have wt : v.weight * D = u := mul_div_cancel₀ u v.weight_pos.ne'
  have bound := j.image_lower n (cl a ha) ν (v := v) hD
  obtain ⟨z,zi,ze,zz⟩ := minorant (j.image a) i hd hD
  have size : R.rank (R.gen (F X ⊗ₒ j.Q)) = S.mass X * (S.mass W - rk k) := by
    rw [← WinRead.rank_map_wire f X, ← j.rank]
    exact R.rank_tensor ..
  rw [wt, size] at zz
  rw [wt, zz] at bound
  refine ⟨_,zi.div_const (S.mass W - rk k), Filter.Eventually.of_forall (fun e => ?_), ?_⟩
  · change _ ≤ (WinRead.chamber e s f (d e)).tax k a ⊥
    rw [j.tax_bot (g e), j.slot_image (cl a ha)]
    exact div_le_div_of_nonneg_right (ze e) j.pos.le
  · refine le_trans ?_ (add_le_add le_rfl herr)
    change _ ≤ _ + (S.mass W - S.mass T) * _ + _ + _
    rw [integral_div]
    apply le_of_mul_le_mul_left _ hp
    refine bound.trans_eq ?_
    have pa : ν * j.penalty u ν = R.capacity ν j.K + R.capacity (ν - u) (R.obj j.Q) :=
      mul_div_cancel₀ _ hp.ne'
    have pb (t : ℝ) : ν * (r * (t / (S.mass W - rk k))) = t := by
      rw [← mul_assoc, mul_comm ν r, ← he, mul_div_cancel₀ _ j.pos.ne']
    rw [mul_add ν, mul_add ν, pb, mul_left_comm ν (S.mass X), mul_add ν (j.penalty ..),
      pa, he, hw]
    unfold D
    ring

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Focus
