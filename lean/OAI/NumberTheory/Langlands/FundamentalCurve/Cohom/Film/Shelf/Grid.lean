module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf.Complex
import OAI.NumberTheory.Langlands.AFExact

/-!
# Koszul condition reduces to charts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Shelf

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} (s : k.Shelf d)

open Fan Lens

omit [Serre.Available.{0}] in
private theorem map_grid {C D : Ac} [Abel C] [Abel D] {F : AF C D} (hF : F.Exact)
    {O X Y Z : C} {a : Mor O X} {b : Mor O Y} {c : Mor X Z} {e : Mor Y Z}
    (h : ShortExactA (bip.lift a b) (bip.desc c (-e))) :
    ShortExactA (bip.lift (F.map a) (F.map b)) (bip.desc (F.map c) (-(F.map e))) := by
  refine (hF h).of_iso (.refl _) (F.bipIso X Y) (.refl _) ?_ ?_
  · simpa using F.bipIso_lift a b
  · symm
    rw [IsoA.hom_seq_eq_iff]
    simpa using (F.bipIso_desc c (-e)).symm

def Grid (p q : Nat.Primes) (r : Page) {u v w z : ℝ} (h : u ≤ v) (g : u ≤ w)
    (e : u + z = v + w) (X : R.C) : Prop :=
  ShortExactA
    (bip.lift ((s.rad p r h).app X) ((s.rad q r g).app X))
    (bip.desc ((s.rad q r (show v ≤ z by linarith)).app X)
      (-((s.rad p r (show w ≤ z by linarith)).app X)))


theorem koszul_of_grid (p q)
    (hg : ∀ r ⦃u v w z⦄ (h : u ≤ v) (g : u ≤ w)
      (e : u + z = v + w) X, s.Grid p q r h g e X) :
    s.cohom.Koszul p q := by
  intro u v w z h g e X
  dsimp only [cohom]
  rw [s.gammaRad_app p h,s.gammaRad_app q g,
    s.gammaRad_app q (show v ≤ z by linarith),s.gammaRad_app p (show w ≤ z by linarith)]
  exact map_grid (Fan.exact _) (Fan.Q.short_iff.mpr fun r => hg r h g e X)
end Shelf
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
