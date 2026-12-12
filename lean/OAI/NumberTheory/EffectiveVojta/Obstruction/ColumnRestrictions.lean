module

public import OAI.NumberTheory.ABC.Certificate
import OAI.NumberTheory.ABC.Witt.JetBasic

/-!
# Changes of columns preserving a probe certificate

We restrict the target probes to a common subset of columns. At each helper
we can produce the same number of columns using arbitrary linear combinations
common to both probes. This allows the helper probes to simulate Taylor expansions
at the target.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

/-- Certificate stability under changing columns, expressed before reduction by
a ring homomorphism. -/
public theorem cert_columns {σ I Alt Row Col Col' R K : Type*}
    [Fintype Row] [Fintype Col] [DecidableEq Col] [DecidableEq Col']
    [Semiring R] [Field K] {p s : ℕ} [Fact p.Prime]
    (reduce : R →+* K)
    {z : I → σ → OAI.NumberTheory.ABC.Witt.W p s K} {first : Alt} {target : I} {degree radius : ℝ}
    {S : I → Alt → Matrix Row Col R} {S' : I → Alt → Matrix Row Col' R}
    (j : Col' → Col) (hj : Function.Injective j)
    (ht : ∀ a, S' target a = (S target a).submatrix id j)
    (hm : ∀ i ≠ target, ∃ m : Matrix Col Col' R, ∀ a, S' i a = S i a * m)
    (hc : HasCert z (fun i a ↦ (S i a).map reduce) first target degree radius) :
    HasCert z (fun i a ↦ (S' i a).map reduce) first target degree radius := by
  obtain ⟨G, deg, agree, one⟩ := hc
  refine ⟨G.submatrix j id, fun c r ↦ deg (j c) r, ?_, ?_⟩
  · intro i a c c'
    by_cases hi : i = target
    · subst i
      simp only [ht]
      exact agree target a (j c) (j c')
    obtain ⟨m, hm⟩ := hm i hi
    simp only [hm, Matrix.map_mul, ← Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    conv => arg 4; rw [Matrix.mul_apply]
    exact Jet.sum fun d _ ↦ (agree i a (j c) d).mul_right _
  · intro c c'
    simp only [ht]
    refine (one (j c) (j c')).trans (Jet.of_eq ?_)
    simp only [Matrix.one_apply, hj.eq_iff]

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
