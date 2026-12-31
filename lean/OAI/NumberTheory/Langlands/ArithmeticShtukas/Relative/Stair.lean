module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Kernel
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Existence of cofinal good Lie choices
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative

open GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] (g : Config F)
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

private lemma splitter :
    ∃ e : LieQuotient K, e.kernel = KF K g.i := by
  refine ⟨.ofHom (g.frob.comp (ContinuousMonoidHom.inr _ _)), ?_⟩
  ext k
  exact g.frob_one (1,k)

private lemma sup_good (H : Subgroup K) (q : ℕ → LieQuotient K) (I : Finset ℕ)
    (h : ∀ i ∈ I, H ≤ (q i).kernel) :
    H ≤ (I.sup q).kernel := by
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sup_insert, LieQuotient.kernel_sup]
    exact le_inf (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma exists_stair [FirstCountableTopology K] [Evaluators K] [DonorLaws K]
    [HasPicard K] [Hushed K] : Nonempty (Stair g K) := by
  classical
  obtain ⟨e,he⟩ := splitter g K
  obtain ⟨q,-,cofinal⟩ := LieQuotient.exists_cofinal K
  let I (S : Finset Nat.Primes) := (Finset.range S.card).filter fun i =>
    subtotal K S ≤ (q i).kernel
  refine ⟨⟨fun S => e ⊔ (I S).sup q, ?_, ?_, ?_, ?_⟩⟩
  · intro S T h
    refine sup_le_sup_left (Finset.sup_mono ?_) _
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.range_mono (Finset.card_le_card h) a,
      (subtotal_antitone h).trans b⟩
  · intro r
    obtain ⟨i,hi⟩ := cofinal r
    obtain ⟨S,hS⟩ := DonorLaws.cofinal (q i)
    rw [LieQuotient.ker_proj] at hS
    obtain ⟨T,h,c⟩ := Infinite.exists_superset_card_eq S (S.card+i+1) (by omega)
    have mem : i ∈ I T :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (subtotal_antitone h).trans hS⟩
    exact ⟨T,hi.trans ((Finset.le_sup (f := q) mem).trans le_sup_right)⟩
  · intro S
    rw [LieQuotient.kernel_sup, he]
    exact inf_le_left
  · intro S s
    rw [LieQuotient.kernel_sup, he]
    exact le_inf (Hushed.small _ s) (sup_good _ _ _ _ fun _ hi => (Finset.mem_filter.mp hi).2)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative
