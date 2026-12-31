module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-!
# Tangent selection at hyperfinite collections of tests

A quantitative counting substitute for choosing a regular seed by
measure-zero exclusions. The tests needn't
have any regularity.

For a given test, `K.Tangent m I err x` is the external predicate
we want of a seed. `TangentAPI` gives a nontrivial filter of seeds
such that this predicate holds eventually.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false
open Filter Topology

variable {D : ℋ Type} [∀ [Cur], Fintype D] (K : Scale)
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {ι : ℋ Type}

/-- Seed variation strategy involving only standard-many coordinates. -/
def SeedSparse {n : ℕ} (a : ℋ (Fin n → D → ℝ)) : Prop :=
  ∃ s : ℕ, Ev (∃ S : Finset D, S.card ≤ s ∧ ∀ d ∉ S, ∀ j, a j d = 0)

/-- Tangency datum at a witness for one test index, relative to given
variation strategies `a` (seed) and `b` (nuisance). -/
structure SeedPair {n : ℕ}
    (err : ℋ ((D → ℝ) → T → ℝ)) (x : ℋ (D → ℝ)) (t : ℋ T)
    (a : ℋ (Fin n → D → ℝ)) (b : ℋ (Fin n → T))
    (h : ℋ ℝ) (v : ℋ (X n)) (x' : ℋ (D → ℝ)) (t' : ℋ T) : Prop where
  small : ¬ K.Lo 0 h
  pos : Ev (0 < h)
  unit : Ev (‖v‖ = 1)
  ball : Ev (‖x'‖ ≤ 1)
  error : ¬ K.Lo 0 (err x t / h)
  error' : ¬ K.Lo 0 (err x' t' / h)
  seed : ¬ K.Lo 0 (h⁻¹ • (x'-x) - ∑ j, v j • a j)
  param : ¬ K.Lo 0 (h⁻¹ • (t'-t) - ∑ j, v j • b j)
  freeze : Ev (∀ d, (∀ j, a j d = 0) → x' d = x d)

/-- Tangent selection property for one test (dimension `m` of the
nuisance, hyperfinite index set `I`, error signal `err`). For any
power-close-to-zero witness and any sparse `m+1` dimensional linear
variation, one can move to a second witness along the variation. -/
def Tangent (m : ℕ) (I : ℋ (Finset ι))
    (err : ℋ (ι → (D → ℝ) → T → ℝ)) (x : ℋ (D → ℝ)) : Prop :=
  ∀ {i : ℋ ι} {t : ℋ T}, Ev (i ∈ I) → K.Bd 0 t → ¬ K.Lo 0 (err i x t) →
    ∀ (a : ℋ (Fin (m+1) → D → ℝ)) (b : ℋ (Fin (m+1) → T)),
      K.Bd 0 a → K.Bd 0 b → SeedSparse a →
      ∃ (h : ℋ ℝ) (v : ℋ (X (m+1))) (x' : ℋ (D → ℝ)) (t' : ℋ T),
        K.SeedPair (err i) x t a b h v x' t'

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
