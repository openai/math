module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend.Main
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Subobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Restating rank criterion in terms of subobjects
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend

open _root_.CategoryTheory CategoryTheory SharedCat
open scoped Classical

variable {d : Type} {p : SVal d} {C : Type*} [Category* C] [Abelian C] [Linear ℚ C]
    [Length C]

lemma continuous_gap {X : C} {T : Test d} (P : T.Ports X) (j : T.I) :
    Continuous (P.gap j) := by
  apply continuous_dirDist.comp (f := fun U => (Subobject.push (P.w j) U, P.denom j U))
  unfold Test.Ports.denom
  fun_prop

variable [MonoidalCategory C] [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C]

theorem cut (hp : Regular p) (K : Set C)
    (pow : ∀ X ∈ K, ∀ n : ℕ, 0 < n → stroke X n ∈ K)
    (gen : ∀ A, ∃ X ∈ K, ∃ (B : C) (u : B ⟶ X) (v : B ⟶ A), Mono u ∧ Epi v) :
    (∃ w : AVal d C, Extension p w) ↔
      ∀ X ∈ K, ∀ T : Test d, T.t ≠ 0 →
        ∃ j, T.t j ≠ 0 ∧ Dense
          {U | T.price p * (T.standard X).gap j U ≤ T.budget p * len X} := by
  rw [criterion hp]
  constructor
  · intro h X _ T ht
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ht
    exact ⟨j,hj,fun U => subset_closure ((h X).criterion _ j U)⟩
  intro h
  have step (X) (hx : X ∈ K) : Safe p X := by
    intro T Y Z g f
    by_cases ht : T.t = 0
    · rw [Test.price,ht,hp.zero,zero_mul]
      exact mul_nonneg (hp.toScalar.nonneg ..) (len_nonneg X)
    obtain ⟨j,hj,e⟩ := h X hx T ht
    obtain ⟨U,k⟩ := (T.standard X).bound f hj
    exact (mul_le_mul_of_nonneg_left k (hp.toScalar.nonneg ..)).trans
      ((isClosed_le ((continuous_gap _ j).const_mul _) continuous_const).closure_subset
        (e U))
  intro A
  obtain ⟨X,hx,B,u,v,hu,hv⟩ := gen A
  exact Safe.safe_subquot hp.toScalar u v (fun n hn => step _ (pow X hx n hn))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend
