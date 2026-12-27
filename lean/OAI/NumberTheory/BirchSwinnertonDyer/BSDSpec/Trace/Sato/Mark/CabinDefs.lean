module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDefs

/-!
# Retract over the ground field

Interface towards rational tensors: the ambient variety X over ℚ, the
embedding of Galois groups (including control at each place), and the
common matrices expressing A as a retract.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD Common CategoryTheory Abelian _root_.Matrix Matrix

variable {K : Type} [Field K] [NumberField K] [Places K] [Algebra K ℂ]
variable {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ}

open P3

def Route (j : Galois K →* Galois ℚ) : Prop :=
  ∀ (v : FPlace K) (r : ℕ), 0 < r →
    ∃ (h : Galois ℚ) (w : WeilGroup v.p),
      let conj (i : WeilGroup v.p) :=
        h * FPlace.loc (K := ℚ) v.p (WeilGroup.gal i) * h⁻¹
      0 < w.deg ∧ j (v.arithFrob ^ r) = conj w ∧
      (∀ i, i.deg = 0 → ∀ g, j g = conj i → g ∈ v.inertia)

structure Cabin (M : Mark A η) where
  X : AV ℚ
  j : Galois K →* Galois ℚ
  inj : Function.Injective j
  opens : IsOpenMap j
  cont : Continuous j
  cyclo (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (g) : cyclo ℚ ℓ (j g) = cyclo K ℓ g
  route : Route j
  I : Matrix X.cof.ι (Fin M.n) ℤ
  R : Matrix (Fin M.n) X.cof.ι ℤ
  retract : R * I = 1
  i_move (ℓ : Nat.Primes) (g) :
    X.cof.act ℓ (j g) * I.castInt ℤ_[ℓ] =
      I.castInt ℤ_[ℓ] * (M.rhoZ ℓ g).val
  r_move (ℓ : Nat.Primes) (g) :
    (M.rhoZ ℓ g).val * R.castInt ℤ_[ℓ] =
      R.castInt ℤ_[ℓ] * X.cof.act ℓ (j g)
  i_lie : ∃ f : (Fin M.d → ℂ) →ₗ[ℂ] X.LieOver ℂ, ∀ x,
    f ((Matrix.of fun i j => M.periods.P j i) *ᵥ x) = X.per (I.castInt ℂ *ᵥ x)
  r_lie : ∃ f : X.LieOver ℂ →ₗ[ℂ] (Fin M.d → ℂ), ∀ x,
    f (X.per x) = (Matrix.of fun i j => M.periods.P j i) *ᵥ R.castInt ℂ *ᵥ x

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark
