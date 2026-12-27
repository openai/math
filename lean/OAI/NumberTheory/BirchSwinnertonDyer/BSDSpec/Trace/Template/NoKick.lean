module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Kick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template.Application

/-!
# Unequal digit allocation forbids strong responses

An output of the P7 prime graph, energy and transport proof.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template

open scoped Abelian
open BSD BSD.P7 Filter

variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [T2Space Γ] [Field E] [NumberField E]

/-- Choose exponents for polynomial responses, beating the translation,
budget and allocated-strength costs by a positive power.
Then there cannot be such responses for large X (Run allowed to vary
with X if sum of log of exceptional primes is subpower). -/
theorem noKick (T : Template ℓ Γ E) (hc : T.c ≠ 0)
    {u : ℕ} (hu : 0 < u) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (za : T.Z * a < 1) (w s : Fin u → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, T.d * w i < 1)
    (budget : T.Z * a < ∑ i, T.d * w i)
    (strong : ∀ i, 0 < w i → T.weight - 1/2 + a/2 + w i < s i)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ r : Run (standard ℚ) T,
        r.cost ≤ X ^ δ →
        ¬ Kicks T.real w s X (X ^ a) C
          (primeTest r.atPlace X) := by
  by_contra! hf
  exact Failure.impossible ⟨hc,u,hu,a,ha,ha',za,w,s,hw,hw',budget,strong,C,hC,hf⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template
