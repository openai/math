module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Etale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.MoonPulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole.Pole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Schur


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

open CategoryTheory AlgebraicGeometry Filter
open Abelian Trace

namespace NF

variable {K : Type} [Field K] [NumberField K] (F : Frame K)
  {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (w : ℕ)

/-- Good reduction: smooth proper model over completion integers. -/
def Reduction (v : FinitePrime K) : Prop :=
  let R := v.adicCompletionIntegers K
  let L := v.adicCompletion K
  ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of R)), Smooth g ∧ IsProper g ∧
    SamePull f (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      g (Spec.map (CommRingCat.ofHom (algebraMap R L)))

/-- Untwisted factors (empty multiset except at good primes). -/
structure LocalData (Λ : F.V → Multiset ℂ) : Prop where
  cofinite : ∀ᶠ v in cofinite, Reduction f (F.index v)
  omit_bad (v) : ¬ Reduction f (F.index v) → Λ v = 0
  purity (v) : PureAt ⊥ (F.q v) w (Λ v)
  cohomology (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : ∃ V, Computes f w ℓ V
  compatible (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : Rho (Galois K)) :
    Computes f w ℓ V →
      IsPure F ℓ ⊥ w V.dual ∧
      ∀ v, Reduction f (F.index v) → ℓ ≠ F.p v →
        F.inertia v ≤ V.ρ.ker ∧ V.roots ((F.frob v)⁻¹) = Λ v

open scoped Classical in
/-- Pair with twist roots D; omit any further finite set S. -/
def product (Λ D : F.V → Multiset ℂ) (S : Finset F.V) : F.V → Multiset ℂ :=
  fun v => if v ∈ S then 0 else
    ((Λ v).product (D v)).map (fun p => p.1 * p.2)

/-- Conclusions for a twist, with its local roots and the pole order as parameters. -/
structure Twist (Λ : F.V → Multiset ℂ) (τ : Rho (Galois K))
    (D : F.V → Multiset ℂ) (r : ℕ) : Prop where
  unram : ∀ᶠ v in cofinite, F.inertia v ≤ τ.ρ.ker
  local_roots (v) : Schur.LocalRoots F v (τ.pull (F.decomp v).subtype) (D v)
  multiplicity (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : Rho (Galois K)) :
    Computes f w ℓ V →
      r = Pole.mult ℓ ((w : ℝ) / 2) V.dual.ss τ ∧
      ∀ j : ℕ, w = 2*j → r = tateDim (V.tprod τ) ℓ j
  continuation (S : Finset F.V) :
    ∃ Z, Pole.Detail F.q (product F Λ D S) ((w : ℝ) / 2) r Z

end NF

/-- Number-field pole formula for cohomology (any Artin twist). -/
def NFGoal (F : Framing) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K))
    [Smooth f] [IsProper f] (w : ℕ),
    ∃ Λ, NF.LocalData (F K) f w Λ ∧
      ∀ τ : Rho (Galois K), τ.Artin → ∃ D r, NF.Twist (F K) f w Λ τ D r

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
