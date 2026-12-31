module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Funded
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Float.SpectatorBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Render.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Render.Install

/-!
# Funding the denominator category
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Float

open scoped Ac

open ArithmeticGeometry.Langlands.DenomCat Render Arith Mirror Elim
variable {R : Arith} {r : Admits R.B} [Full R] [Input R]
  {h : Float (origin R) r}

private def price (neu : h.frame.Unbiased) : Pricing (.trivial _) h.wire where
  degree {X} _ := h.frame.value X
  same_rat _ _ _ := id
  degree_prod _ _ := neu.sum
  degree_match {_ _ _ _ e} _ := neu.iso e
  le_cyl {X Y} _ _ p hp :=
    (tensor_price X.num Y.num (Cell.val p) hp).ge

private theorem ready (neu : h.frame.Unbiased) : (price neu).Full := by
  apply Mirror.full (R := R)
  intro X Y x y
  exact ⟨{
    A := R.asBundle X.num
    B := R.asBundle Y.num
    left := h.frame.panel X
    right := h.frame.panel Y
    prod := h.frame.panel (X ⊗ₒ Y)
    sharpL := neu.sharp X
    sharpR := neu.sharp Y
    sqL := fun p => cyl_origin Y.num (Cell.val p)
    sqR := fun q => (h.lcyl X q).trans (lcyl_origin X.num (Cell.val q))
  }⟩

public theorem funded [WireLiftAPI] [WrapAPI] [Trimmed R] (cuts : R.DescendsCuts)
    (good : ∀ u, r.good u ↔ Bundle.Neutral u ∧ Bundle.rank u = 1) :
    R.Funded := by
  have h : Float (origin R) r := {
    mass := fun hu => (mass_origin _).trans ((good _).mp hu).2
    descend := fun hu => descend_origin cuts ((good _).mp hu).1 ((good _).mp hu).2
  }
  have neu : h.frame.Unbiased := fun X => ((good _).mp X.ok).1
  exact ⟨r, fun u n k => (good u).mpr ⟨n,k⟩, install (ready neu) h.emb h.onto (fun _ _ => rfl)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Float
