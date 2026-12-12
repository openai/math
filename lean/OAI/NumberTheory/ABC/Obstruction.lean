module

public import OAI.NumberTheory.ABC.Seed
public import OAI.NumberTheory.ABC.Probes
public import OAI.NumberTheory.ABC.Certificate

/-!
# Statement of the finite obstruction

This formulation fixes all the parameters of Theorem 'Finite obstruction'
except for the internal cutoffs on `T` and `p`. Our constants are deliberately
generous: e.g. `k ≥ exp(S^225)`. We always use a Witt length `s ≥ 10^6`.

Other minor differences:

* We allow any number field `K`, not necessarily totally imaginary;
  for Theorem A we use `ℚ`.
* One may use arbitrary reductions into `𝔽_p`; bad primes do not matter.
* Alternative row blocks need only be disjoint from the first.
* Full rank is not a hypothesis here.
* Arbitrarily large values of `T` suffice.

See the modules defining `Scale`, `Seed`, `ProbeData`, and `HasCert` for
details of the respective conventions.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC
open NumberField Filter

/-- Polynomial certificates as in Theorem 'Finite obstruction' (iii). -/
def Seed.Certified {σ : Scale} (seed : Seed σ) {K : Type} [Field K] [NumberField K]
    (T : ℕ) (d : ProbeData K σ) {p : ℕ} [Fact p.Prime]
    (red : 𝓞 K →+* ZMod p) : Prop :=
  ∀ target : Fin σ.N,
    HasCert
      (fun i x => (seed.z i x : Witt.W p seed.s (ZMod p)))
      (fun i l => (d.probe i l).map red)
      d.first target
      (σ.Cstar * T * (p : ℝ) ^ (seed.s - 1))
      (σ.rho * T * (p : ℝ) ^ (seed.s - 1))

/-- Possibility of probes with polynomial certificates and a local saving. -/
def Seed.GivesProbes {σ : Scale} (seed : Seed σ) (K : Type) [Field K] [NumberField K] :
    Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : ProbeData K σ,
      (∀ i, d.h i = T * seed.H i) ∧
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
          seed.Certified T d red

/-- Finite obstruction. -/
def FiniteObstruction : Prop :=
  ∀ (σ : Scale) (seed : Seed σ) (K : Type) [Field K] [NumberField K],
    ¬ seed.GivesProbes K

end OAI.NumberTheory.ABC
