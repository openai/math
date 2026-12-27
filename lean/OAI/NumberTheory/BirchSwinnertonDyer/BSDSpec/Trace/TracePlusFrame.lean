module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# The common framing

Translate between internal conventions (Places, FPlace) and framing in
the specification. Also tools for cyclotomic characters.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian BSD BSD.Common

/-- Frame from places data. -/
public abbrev standard (K : Type) [Field K] [NumberField K] [Places K] : Frame K where
  V := FPlace K
  index := { FPlace.equivPrime with toFun := FPlace.toPrime }
  q := FPlace.q
  p := FPlace.p
  prolong := Prolong.canon
  frob := FPlace.arithFrob
  decomp := FPlace.decomp
  inertia := FPlace.inertia
  q_eq v := v.q_eq
  p_dvd v := v.q_eq.symm ▸ (Prolong.dvd_q_iff v v.p).mpr rfl
  arithmetic := Prolong.canon_arithmetic
  mem_decomp v σ := by
    rw [Prolong.decomposition_iff v (Prolong.canon v) (σ := 1) (fun _ => rfl)]
    simp
  mem_inertia v σ := (Prolong.canon_inertia v σ).symm

private structure NFKey where
  K : Type
  [fieldK : Field K]
  [nf : NumberField K]

private noncomputable opaque chosen :
    {f : (k : NFKey) → @Places k.K k.fieldK k.nf //
      f ⟨ℚ⟩ = (inferInstance : Places ℚ)} := by
  classical
  refine ⟨Function.update (β := fun t : NFKey => @Places t.K t.fieldK t.nf)
    (fun t => @Places.canonical t.K t.fieldK t.nf) ⟨ℚ⟩
    (show Places ℚ from inferInstance), ?_⟩
  rw [Function.update_self]

/-- Distinguished places data to use globally (agrees at ℚ with our
builtin choice there). As usual prove supporting results for arbitrary
`[Places K]`. -/
@[instance_reducible] public def choices (K : Type) [Field K] [NumberField K] : Places K :=
  chosen.1 ⟨K⟩

@[expose] public section

theorem choices_rat : choices ℚ = (inferInstance : Places ℚ) :=
  chosen.2

/-- Our framing with the distinguished choices; defeq `standard K`
locally with `letI := choices K`. Use `canonical_rat` for the rational
builtin. -/
def canonical : Framing :=
  fun K _ _ => @standard K _ _ (choices K)

theorem canonical_rat : canonical ℚ = standard ℚ :=
  congrArg (@standard ℚ _ _) choices_rat

section
variable {K L : Type} [Field K] [Field L] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

theorem cyclo_apply (σ : Galois K) :
    cyclo K ℓ σ = algebraMap ℚ_[ℓ] ℂ (cyc K ℓ σ).val := rfl

theorem cyclo_restrict [CharZero K] [CharZero L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (σ : Galois L) :
    cyclo K ℓ (GalAbs.restrict i σ) = cyclo L ℓ σ := by
  rw [cyclo_apply, cyclo_apply, cyc_galRestrict]

variable [NumberField K] [Places K] {ℓ}

theorem cyclo_frob (v : FPlace K) (h : v.p ≠ ℓ) :
    cyclo K ℓ v.arithFrob = v.q := by
  rw [cyclo_apply, cyc_arithFrob v h]
  simp

theorem cyclo_inertia (v : FPlace K) (h : v.p ≠ ℓ) {σ} (hσ : σ ∈ v.inertia) :
    cyclo K ℓ σ = 1 := by
  rw [cyclo_apply, cyc_inertia v h hσ]
  simp

end

theorem cyclo_weak (K : Type) [Field K] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    Weak ℓ (cyclo K ℓ) := by
  intro f
  have h (σ : Galois K) :
      f (cyclo K ℓ σ) = ((cyc K ℓ σ).val : ℚ_[ℓ]) • f 1 := by
    rw [← f.map_smul, Algebra.smul_def, mul_one, cyclo_apply]
  simp_rw [h]
  have hc : Continuous (fun x : ℤ_[ℓ] => (x : ℚ_[ℓ])) := continuous_subtype_val
  exact (hc.comp
    (Units.continuous_val.comp (cyc_continuous K ℓ))).smul continuous_const

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
