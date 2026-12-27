module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Moment


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff

open Abelian Trace Moon Filter

/-- Terms: H²(A), H²(Z), component charges (twisted). -/
inductive Corner
  | alb
  | variety
  | chargeY
  | chargeZ

abbrev Invoice (K : Type) [Field K] :=
  Corner → Rho (Galois K)

variable {K : Type} [Field K] [NumberField K]

def net {T : Type} [AddCommGroup T] (g : Corner → T) : T :=
  g .alb - g .variety - (g .chargeY - g .chargeZ)

def traceW (W : Invoice K) (σ : Galois K) : ℂ :=
  net fun i => (W i).char σ

def multiplicity (W : Invoice K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : ℤ :=
  net fun i => tateDim (W i) ℓ 1

/-- Error scale O(q^(−3/2)). -/
def fine (F : Frame K) (v : F.V) : ℝ := (F.q v : ℝ) ^ (-3/2 : ℝ)

/-- Local comparison. Use geometric Frobenius (except in
`IsPure` on the duals). -/
structure Feed (F : Frame K) (d : ℕ) (δ : FinitePrime K → ℝ) (A : Points K)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (W : Invoice K) : Prop where
  av : A.IsAV
  pure (i) : IsPure F ℓ ⊥ 2 (W i).dual
  error :
    (fun v => (δ (F.index v) : ℂ) - A.normalized (F.index v) 1 +
      traceW W (F.frob v)⁻¹ / (F.q v : ℂ)^2) =O[cofinite] fine F
  alt : ∀ᶠ v in cofinite,
    (W .alb).char (F.frob v)⁻¹ / F.q v = Moment.term .alt A A (F.index v)
  curve : d = 1 → ∀ᶠ v in cofinite,
    (W .variety).char (F.frob v)⁻¹ / F.q v = 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff
