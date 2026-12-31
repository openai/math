module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.SimultaneousCore
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.OC.Scale.Rescale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleLTensor
public import OAI.NumberTheory.Langlands.Ribbon.Arith

/-!
# Scaling active blocks

Local compatibility needed for scaling a synchronized diagram.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith OC Filter
open scoped Ac Topology

variable {s : OC.Scale} {B : Base}

/-- On changing degree unit by the factor c, use the sizes previously indexed by a/c.
This agrees with scaling the archive. -/
def Lens.rescale (l : Lens s) (c : PosReal) : Lens (s.rescale c) where
  index a := l.index (a / c)
  grows a := l.grows _
  ratio a := by
    have e : ((a / c : PosReal) : ℝ) / (c : ℝ)⁻¹ = (a : ℝ) := by
      rw [div_inv_eq_mul]
      exact div_mul_cancel₀ _ c.prop.ne'
    have h := (l.ratio (a / c)).div (s.rescale_ratio c) (inv_ne_zero c.prop.ne')
    rw [e] at h
    refine h.congr fun i => ?_
    exact div_div_div_cancel_right₀ (Nat.cast_pos.mpr (s.K_pos i)).ne' ..

/-- The grade-one charge for rescaling ribbons, written to agree
definitionally with `Prism.charge c 1`. -/
def fee (c : PosReal) : ℝ := -((1 : ℕ) * Real.log c.val)

abbrev rise (c : PosReal) (A : B.R.Bundle) : (B.scale c).R.Bundle :=
  A.scale c

/-- Scale compatibility expressed with places of the designated base. -/
theorem grows (B : Base) (c : PosReal) {F : LField} (v : Place F) :
    (B.place _ v).Scales ((B.scale c).place _ v) c :=
  (B.place _ v).scales_scale c

@[implicit_reducible]
def riseL (B : Base) (c : PosReal) {F : LField} (v : Place F)
    [(B.place F v).Central] [((B.scale c).place F v).Central] {A D : B.R.Bundle}
    (f : (B.place F v).Lhom A D) :
    ((B.scale c).place F v).Lhom (rise c A) (rise c D) :=
  (grows B c v).lMap f

/-- Compatibility of active actions with inserting the ribbon.

For our application the bundle isomorphism may well be the identity. -/
def Rescaled [SlopeTensor B.R] (l : Lens s) (c : PosReal)
    (I : Ribbon B.R.B) (d : Realization s B) (d' : Realization (s.rescale c) (B.scale c)) :
    Prop :=
  ∀ a : PosReal,
  ∃ e : ∀ X, IsoA
      (rise c ((active l d (a / c) X).tensor (I.bun (fee c)))).obj
      (active (l.rescale c) d' a X).obj,
  ∀ (F : LField) (v : Place F) [(B.place F v).Central] [((B.scale c).place F v).Central]
    (X Y : Block) (M : Ink X Y v.Comp), M.Bound 0 →
    let u := (B.scale c).place F v
    riseL B c v (act l d (a / c) v M ⊗ₐ aid ((B.place F v).atL (I.obj (fee c)))) ≫ₐ
      u.ambToL (e Y).hom =
    u.ambToL (e X).hom ≫ₐ act (l.rescale c) d' a v M

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
