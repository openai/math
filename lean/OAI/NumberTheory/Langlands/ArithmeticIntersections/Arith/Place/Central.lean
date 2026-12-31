module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line

/-!
# Central places

The shifts can be coherently trivialized on local torsion. This condition
lets us use a single window per width (no shift transports) and central
depth operators on all calculations there.

`Central` includes the choice of trivialization as data. Users can apply
the results for every trivialization. Uniformizers chosen compatibly give
such a trivialization at the ordinary places.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith}

/-- Coherent trivialization of the shifts on local torsion. -/
class Central (v : Place R) where
  triv (t : ℝ) {X : R.C} : v.IsLocal X → IsoA (v.shift t X) X
  nat (t : ℝ) {X Y : R.C} (hx : v.IsLocal X) (hy : v.IsLocal Y) (f : Mor X Y) :
    (v.shift t).map f ≫ₐ (triv t hy).hom = (triv t hx).hom ≫ₐ f
  tensor (t : ℝ) (Y : R.C) {X : R.C} (hx : v.IsLocal X) (hy : v.IsLocal (Y ⊗ₒ X)) :
    (triv t hy).hom = (tAssoc Y X _).hom ≫ₐ Y ◁ₐ (triv t hx).hom
  zero {X : R.C} (hx : v.IsLocal X) : triv 0 hx = v.shiftUnit X
  mul {a b c : ℝ} (h : a + b = c) {X : R.C} (hx : v.IsLocal X) :
    (v.shiftMul h X).hom ≫ₐ (triv c hx).hom =
      (v.shift b).map (triv a hx).hom ≫ₐ (triv b hx).hom

variable (v : Place R) [v.Central]

/-- Trivialize a shift on a local object. -/
def triv (t : ℝ) {X : R.C} (hx : v.IsLocal X) : IsoA (v.shift t X) X :=
  Central.triv t hx

theorem triv_nat (t : ℝ) {X Y : R.C} (hx : v.IsLocal X) (hy : v.IsLocal Y) (f : Mor X Y) :
    (v.shift t).map f ≫ₐ (v.triv t hy).hom = (v.triv t hx).hom ≫ₐ f :=
  Central.nat t hx hy f

theorem triv_tensor (t : ℝ) (Y : R.C) {X : R.C}
    (hx : v.IsLocal X) (hy : v.IsLocal (Y ⊗ₒ X)) :
    (v.triv t hy).hom = (tAssoc Y X _).hom ≫ₐ Y ◁ₐ (v.triv t hx).hom :=
  Central.tensor t Y hx hy

@[simp] theorem triv_zero {X : R.C} (hx : v.IsLocal X) :
    v.triv 0 hx = v.shiftUnit X := Central.zero hx

theorem triv_mul {a b c : ℝ} (h : a + b = c) {X : R.C} (hx : v.IsLocal X) :
    (v.shiftMul h X).hom ≫ₐ (v.triv c hx).hom =
      (v.shift b).map (v.triv a hx).hom ≫ₐ (v.triv b hx).hom :=
  Central.mul h hx

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
