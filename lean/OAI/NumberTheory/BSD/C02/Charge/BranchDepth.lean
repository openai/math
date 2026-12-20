module

public import OAI.NumberTheory.RankCircuits.WTag

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open RankCircuits

variable {p : Nat.Primes}
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
variable {K : Type} [Field K]

/-- Branch test of given multiplicity and depth. Intersect over positive
Teich thresholds up to the given depth. -/
def BranchDeep (v : FinEmb K p) (j : ℤ) (m : ℕ) (h : ℝ)
    (x : Over K (W p A)) : Prop :=
  ∀ (r : ℝ), 0 < r → r ≤ h → ∀ t : Ainf p, W.IsTeich t →
    ‖W.ghost 0 t‖ = Real.exp (-r) →
    x ∈ (W.branch v j) ^ m ⊔ Ideal.span {Over.ofL K (W.scalar A t)}

namespace BranchDeep
variable {v : FinEmb K p} {j : ℤ} {m : ℕ} {h : ℝ} {x y : Over K (W p A)}

lemma of_mem (hx : x ∈ (W.branch v j)^m) : BranchDeep v j m h x := by
  intro _ _ _ _ _ _
  exact (le_sup_left (a := (W.branch v j)^m)) hx

lemma of_nonpos (hh : h ≤ 0) : BranchDeep v j m h x :=
  fun _ hr hrh => (not_lt_of_ge (hrh.trans hh) hr).elim

lemma mono (hx : BranchDeep v j m h x) {h' : ℝ} (hh : h' ≤ h) :
    BranchDeep v j m h' x :=
  fun r hr hrh => hx r hr (hrh.trans hh)

lemma shorten (hx : BranchDeep v j m h x) {m' : ℕ} (hm : m' ≤ m) :
    BranchDeep v j m' h x := by
  intro r hr hrh t ht he
  have le : (W.branch (A := A) v j)^m ≤ (W.branch v j)^m' :=
    Ideal.pow_le_pow_right hm
  exact (sup_le_sup_right le _) (hx r hr hrh t ht he)

lemma add (hx : BranchDeep v j m h x) (hy : BranchDeep v j m h y) :
    BranchDeep v j m h (x+y) :=
  fun r hr hrh t ht he => add_mem (hx r hr hrh t ht he) (hy r hr hrh t ht he)

lemma mul_left (hx : BranchDeep v j m h x) (z : Over K (W p A)) :
    BranchDeep v j m h (z*x) :=
  fun r hr hrh t ht he => Ideal.mul_mem_left _ _ (hx r hr hrh t ht he)

end BranchDeep

end OAI.NumberTheory.BSD.C02
