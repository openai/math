module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Arrows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tenor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Frost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Sand

/-!
# The internal matching predicate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P5.Libra

open Common P4 P4.Spec Pin Rect P3.Raw BSDSpec.Libra
open scoped _root_.Matrix

/-- Matching: a reduction of the tower is realized as sections
of a Wide arrow after actualization, transporting by portal
to the matrix on raw coefficients. -/
def Quilled (C : Context) (Y X : Primary) (s : Scene) (r : ℝ)
    (a : Wide.Pole (Place ℚ))
    (hy : ((Backdrop.nominal C).wide Y s r).High a)
    (hx : ((Backdrop.nominal C).wide X s r).High a)
    (p : Nat.Primes) (v : Matrix X.obj.ι Y.obj.ι ℤ)
    (β : Tower p (sand C (((Backdrop.nominal C).wide Y s r).E a))
      (sand C (((Backdrop.nominal C).wide X s r).E a))) : Prop :=
  let D := Sheet.base C
  let σ := s.uniform
  ∀ n, ∃ u : Y.obj.floe p n ⟶ X.obj.floe p n,
    (∀ x, entry (Frost.vector Y.obj p n x) u =
      Frost.vector X.obj p n (v.map (Int.castRingHom _) *ᵥ x)) ∧
    ∃ f : D.deck σ Y r p n ⟶ D.deck σ X r p n,
      Wide.Intertwines f.localMap hy hx (β.val n) ∧
      D.portal σ Y r p n ≫ f = D.coeff σ u ≫ D.portal σ X r p n

end BSD.P5.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
