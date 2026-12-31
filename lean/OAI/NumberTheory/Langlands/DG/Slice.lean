module

public import OAI.NumberTheory.Langlands.DG.Eff

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace cpx

open _root_.CategoryTheory Limits Preadditive

variable {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℚ C]
variable {I J K : Type}
variable (A : (cpx C).Obj)

/-- Slice indexing enumerates exactly the cells at a given shift. -/
structure Enumerates (n : ℤ) (s : I → A.idx) : Prop where
  inj : Function.Injective s
  shift (i) : A.shift (s i) = n
  all (i) : A.shift i = n → ∃ j, s j = i

def Focus (n : ℤ) {x : C} (f : ∀ i, x ⟶ A.cell i) :=
  ∀ i, A.shift i ≠ n → f i = 0

variable {A}
variable {n : ℤ} {s : I → A.idx} {t : J → A.idx} {x : C}
variable {f g : ∀ i, x ⟶ A.cell i}

lemma Focus.ext (hf : Focus A n f) (hg : Focus A n g)
    (hs : Enumerates A n s) (e : ∀ i, f (s i) = g (s i)) : f = g := by
  funext j
  by_cases h : A.shift j = n
  · obtain ⟨i,rfl⟩ := hs.all j h; exact e i
  · rw [hf j h,hg j h]

lemma Enumerates.sum [Fintype I] (hs : Enumerates A n s) {M} [AddCommMonoid M]
    (f : A.idx → M) (hf : ∀ i, A.shift i ≠ n → f i = 0) :
    ∑ i, f (s i) = ∑ i, f i := by
  refine Fintype.sum_of_injective s hs.inj _ _ ?_ (fun _ => rfl)
  exact fun j h => hf j (h <| hs.all j ·)


lemma Enumerates.expand (hs : Enumerates A n s) (f : ∀ i, x ⟶ A.cell (s i)) :
    ∃ g, Focus A n (x := x) g ∧ ∀ i, g (s i) = f i := by
  have h (j) : ∃ g : x ⟶ A.cell j, (A.shift j ≠ n → g = 0) ∧
      ∀ i, s i = j → HEq g (f i) := by
    by_cases e : A.shift j = n
    · obtain ⟨i,rfl⟩ := hs.all j e
      refine ⟨f i, fun h => (h e).elim, fun j h => ?_⟩
      cases hs.inj h; rfl
    · exact ⟨0,fun _ => rfl,by rintro i rfl; exact (e (hs.shift i)).elim⟩
  choose g t k using h
  exact ⟨g,t,fun i => eq_of_heq (k _ i rfl)⟩

lemma Focus.d (hf : Focus A n f) :
    Focus A (n-1) (fun j => ∑ i, f i ≫ A.d i j) := by
  intro j hj
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases hi : A.shift i = n
  · rw [A.d_zero i j (by omega),comp_zero]
  · rw [hf i hi,zero_comp]


lemma Focus.eqn [Fintype I] (hf : Focus A n f) (hg : Focus A (n-1) g)
    (hs : Enumerates A n s) (ht : Enumerates A (n-1) t) :
    (∀ j, ∑ i, f i ≫ A.d i j = g j) ↔
      (∀ j, ∑ i, f (s i) ≫ A.d (s i) (t j) = g (t j)) := by
  have red j := hs.sum (fun i => f i ≫ A.d i j)
    (fun i h => by rw [hf i h, zero_comp])
  constructor
  · exact fun e j => (red _).trans (e _)
  · intro e
    exact congrFun (hf.d.ext hg ht (fun j => (red _).symm.trans (e j)))

lemma Focus.cycle_iff [Fintype I] (hf : Focus A n f)
    (hs : Enumerates A n s) (ht : Enumerates A (n-1) t) :
    Cycle A n x f ↔ ∀ j, ∑ i, f (s i) ≫ A.d (s i) (t j) = 0 := by
  rw [← hf.eqn (g := fun _ => 0) (fun _ _ => rfl) hs ht]
  exact ⟨Cycle.sum,fun h => ⟨hf,h⟩⟩

end cpx
end OAI.NumberTheory.Langlands.DG
