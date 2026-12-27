module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.NF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spectrum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadPulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.NF.Proof.Proof

/-!
# Number-field pole theorem for cohomology
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Moon.NF

open CategoryTheory AlgebraicGeometry Filter IsLocalRing
open Abelian Trace BSD

variable {K : Type} [Field K] [NumberField K] [Places K]
  {X Y Z : Scheme.{0}} {w : ℕ}
  {f : X ⟶ Spec (.of K)} [Smooth f] [IsProper f]
  {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {V : Rho (Galois K)}

/-- Compatibility at a smooth proper model over completion integers;
identify the residue field via the given isomorphism. -/
lemma spectrum_place (v : FPlace K)
    {g : Y ⟶ Spec (.of (LocalInt v.Completion))} [Smooth g] [IsProper g]
    (gen : SamePull f (spm (algebraMap K v.Completion))
      g (spm (algebraMap (LocalInt v.Completion) v.Completion)))
    {L : Type} [Field L] (e : LocalRes v.Completion ≃+* L)
    {h : Z ⟶ Spec (.of L)}
    (sp : Pulls h (spm (e.toRingHom.comp (residue _))) g)
    {Λ : Multiset ℂ} (s : Spectrum h w Λ) (hv : Computes f w ℓ V) (hne : ℓ ≠ v.p) :
    v.inertia ≤ V.ρ.ker ∧ V.roots v.arithFrob⁻¹ = Λ := by
  exact Proof.spectrum_place v gen e sp s hv hne

/-- Pole formula with arbitrary data of places. -/
theorem decree :
    ∃ Λ, LocalData (standard K) f w Λ ∧
      ∀ τ : Rho (Galois K), τ.Artin → ∃ D r, Twist (standard K) f w Λ τ D r := by
  exact Proof.decree

end BSDSpec.Moon.NF

namespace BSDSpec.Moon

/-- Number-field pole theorem with the common framing. -/
theorem nfGoal : NFGoal Trace.canonical := by
  intro K _ _ X f _ _ w
  let := Trace.choices K
  exact NF.decree

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
