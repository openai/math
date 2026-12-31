module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cohomology
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CxBasic
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Compact specification of rational étale cohomology

`Textbook C` says that the cohomology `C` can be read off
from injective resolutions in the classical definition:

* For each level, give complexes resolving the finite cyclic
  constant sheaf (resolution condition written out locally).
  Terms presented on the small étale site as products of
  skyscrapers of divisible groups (hence injective sheaves,
  by adjunction to stalks).
* Take cohomology, inverse limit, and tensor.
* Including pullbacks: chain maps extending the coefficients map.

As with `Cohomology`, using functor-of-points schemes.
Below, `term n Y` is the complex of sections at `Y`.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Opposite
open scoped TensorProduct

set_option autoImplicit false

namespace Textbook

abbrev Base := Space ℤ

/-- All geometric points. -/
structure Point (Y : Base) where
  F : Type
  [field : Field F]
  [closed : IsAlgClosed F]
  pt : spec F ⟶ Y

attribute [instance] Point.field Point.closed

def Point.map {X Y : Base} (p : Point X) (f : X ⟶ Y) : Point Y :=
  ⟨p.F, p.pt ≫ f⟩

abbrev reduction (ℓ n : ℕ) : ZMod (ℓ^(n+1+1)) →+* ZMod (ℓ^(n+1)) :=
  ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ _)) _

/-- Sitewise injective resolutions, functorial. -/
structure Resolution (ℓ : ℕ) where
  term (n : ℕ) (Y : Base) : Cx
  pull (n : ℕ) {X Y : Base} (f : X ⟶ Y) : (term n Y).Hom (term n X)
  reduce (n : ℕ) (Y : Base) : (term (n+1) Y).Hom (term n Y)
  pull_id (n Y) : pull n (𝟙 Y) = (term n Y).id
  pull_comp (n) {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull n (f ≫ g) = (pull n f).comp (pull n g)
  pull_reduce (n) {X Y} (f : X ⟶ Y) :
    (pull n f).comp (reduce n Y) = (reduce n X).comp (pull (n+1) f)

  -- Augmentation
  unit (n : ℕ) (Y : Base) : ZMod (ℓ^(n+1)) →+ (term n Y).X 0
  closed (n Y z) : (term n Y).d 0 (unit n Y z) = 0
  pull_unit (n) {X Y} (f : X ⟶ Y) (z) : (pull n f).f 0 (unit n Y z) = unit n X z
  reduce_unit (n Y z) : (reduce n Y).f 0 (unit (n+1) Y z) = unit n Y (reduction ℓ n z)

  -- Exactness
  inj (n Y) : Point Y → Function.Injective (unit n Y)
  exact_zero (n Y) (p : Point Y) (x) : (term n Y).d 0 x = 0 →
    ∃ (U : Base) (u : U ⟶ Y) (q : Point U), Etale u ∧ q.map u = p ∧
      ∃ z, unit n U z = (pull n u).f 0 x
  exact_succ (n Y) (p : Point Y) (i x) : (term n Y).d (i+1) x = 0 →
    ∃ (U : Base) (u : U ⟶ Y) (q : Point U), Etale u ∧ q.map u = p ∧
      ∃ y, (term n U).d i y = (pull n u).f (i+1) x

  -- Products of skyscrapers; each factor divisible (summand at Y)
  skyscrapers (n Y i) :
    ∃ (D : Point Y → Ab)
      (e : ∀ U (u : U ⟶ Y), Etale u →
        (term n U).X i ≃+ (∀ q : Point U, D (q.map u))),
      ∀ U V (u : U ⟶ Y) (f : V ⟶ U) hu hv x q,
        e V (f ≫ u) hv ((pull n f).f i x) q = e U u hu x (q.map f)
  divisible (n Y i) (m : ℕ) : m ≠ 0 → ∀ x : (term n Y).X i, ∃ y, m • y = x

/-- Reads as cohomology `C` after limit and tensor. -/
structure Reads {ℓ : ℕ} [Fact ℓ.Prime] (R : Resolution ℓ) (C : Cohomology) where
  killed (Y i n) (x : (R.term n Y).H i) : (ℓ^(n+1)) • x = 0
  lim (Y : Base) (i : ℕ) : ModuleCat.{1} ℤ_[ℓ]
  -- Additive projections (automatically Zℓ-linear since target killed by a power)
  π (Y i n) : lim Y i →+ (R.term n Y).H i
  compat (Y i n y) : (R.reduce n Y).H i (π Y i (n+1) y) = π Y i n y
  limit (Y i) (x : ∀ n, (R.term n Y).H i) :
    (∀ n, (R.reduce n Y).H i (x (n+1)) = x n) →
    ∃! y, ∀ n, π Y i n y = x n
  iso (Y i) : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] lim Y i) ≃ₗ[ℚ_[ℓ]] (C.H ℓ i).obj (op Y)
  pull {X Y} (f : X ⟶ Y) (i) (y : lim Y i) :
    ∃ x, (∀ n, (R.pull n f).H i (π Y i n y) = π X i n x) ∧
      (C.H ℓ i).map f.op (iso Y i (1 ⊗ₜ y)) = iso X i (1 ⊗ₜ x)

end Textbook

/-- Rational étale cohomology, via injective resolutions. -/
def Textbook (C : Cohomology) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ R : Textbook.Resolution ℓ, Nonempty (Textbook.Reads R C)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
