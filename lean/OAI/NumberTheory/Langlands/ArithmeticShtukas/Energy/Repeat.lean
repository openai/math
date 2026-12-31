module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Frame
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Overlap
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.PriceCuts

/-! Lenses amplify. Helpers to apply energy in a double-slot frame. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open scoped Ac
open _root_.CategoryTheory Double Depths Diagonal

variable {D : Cloud} {t k : ℝ} {C : TriCat.{0}}
  {P : Price C} {w : C → ℝ}
  {F : Frame D t C} (s : F.Sound P w k)
  {X Y : D.N} {Z : C}

theorem board (X : D.N) : Board (D.W.panel t X) where
  factor f g h := by
    obtain ⟨e, he⟩ := D.W.panel_projective t (f.factor ≫ₐ Sb.ofLE h) g.factor_epic
    refine ⟨e, ?_⟩
    rw [← g.factor_incl, ← Mor.seq_assoc, he, Mor.seq_assoc, Sb.ofLE_incl, Mor.factor_incl]
  cover U := by
    obtain ⟨z, hz⟩ := D.W.column (Y := X) (t := t) (Win.incl.sub U)
    refine ⟨D.W.paneCoeff le_rfl z, (Win.incl_faithful ..).sub_injective ?_⟩
    rw [(Win.incl_exact ..).sub_range]
    exact hz

include s in theorem show_frame (nn : 0 ≤ k / t) :
    Display P F.L (k / t) := ⟨@s.short, s.narrow, s.mass, nn⟩

namespace Lens

variable (ω : Lens) (hc : P.Capped w 1)
include hc

theorem map {T : C ⥤ C} {v : ℝ} (a : P.JPActs w T v)
    {A : C} (z : A ⟶ Z) :
    ω.E P w (T.map z) = v * ω.E P w z := by
  have up p X : w (P.upper p (T.obj X)) = v * w (P.upper p X) := by
    have c := P.cut p X
    have c' : P.IsCut p _ (T.obj X) _ := ⟨a.high c.1, a.low c.2.1, c.2.2.map a.exact⟩
    exact (hc.charge.iso c'.upper.some).trans (a.charge _)
  have obj X : ω.bad P w (T.obj X) = v * ω.bad P w X := by
    simp only [bad, Price.bandHigh_eq, a.mass, up, intervalIntegral.integral_const_mul]
    ring
  have e (z : A ⟶ Z) :
      ω.bad P w (C.coneObj (T.map z)) = v * ω.bad P w (C.coneObj z) := by
    rw [← obj]
    exact ω.bad_iso hc (((C.coneObj_tri _).choose_spec).cone_iso
      (a.exact (C.coneObj_tri _).choose_spec)).choose
  let := a.additive
  rw [E, E, ← T.map_zero A Z, e, e, mul_sub]

theorem amplify (s : F.Sound P w k)
    (u : F.obj Y ⟶ Z) (f : D.W.Mat X Y) (V : D.N) :
    ω.E P w (F.act (D.R.active.wr f V) ≫ F.boost V u) =
      D.W.rank V * ω.E P w (F.act f ≫ u) := by
  rw [← ω.map hc (s.acts V)]
  apply ω.iso hc (F.iso X V) (.refl _)
  erw [Iso.refl_hom, Category.comp_id, Frame.boost, ← Category.assoc, s.left,
    Category.assoc, Functor.map_comp]
  rfl

end Lens
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
