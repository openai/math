module

public import Mathlib.Data.Set.Subsingleton

/-!
# Binding vertices into a cover

Abstract step in TP EXACT reconstruction. On a pair of axes i,j, say two
vertex port-values match if they agree on all test edges. We suppose:
* The family can be restricted without loss to nonempty "large edge" tests;
  each such test determines the left value uniquely given the right.
* Matching is symmetric.
* Triple gluing: a matched pair transports to any shared central vertex,
  for a single-test choice on each side.

Then an arbitrary matching family on ≥2 axes extends uniquely.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

variable {I : Type}

structure Binder (V : I → Type) (Good : ∀ {i}, V i → Prop)
    (Rel : ∀ {i j}, V i → V j → Prop) where
  Test : I → I → Type
  Pass : ∀ {i j}, Test i j → V i → V j → Prop
  has : ∀ {i j}, i ≠ j → Nonempty (Test i j)
  iff : ∀ {i j} {x : V i} {y : V j}, i ≠ j → (Rel x y ↔ ∀ e, Pass e x y)
  uniq : ∀ {i j} {e : Test i j} {x y x'}, i ≠ j → Pass e x y → Pass e x' y → x = x'
  sym : ∀ {i j} {x : V i} {y : V j}, i ≠ j → Rel x y → Rel y x
  triangle : ∀ {i j k} {y : V j} {z : V k}, i ≠ j → i ≠ k → j ≠ k →
    Good y → Good z → Rel y z → ∀ (e : Test i j) (f : Test i k),
    ∃ x, Good x ∧ Pass e x y ∧ Pass f x z

namespace Binder

variable {V : I → Type} {Good : ∀ {i}, V i → Prop}
  {Rel : ∀ {i j}, V i → V j → Prop} (B : Binder V Good Rel)
  {i j k : I} {x x' : V i} {y : V j} {z : V k}

include B

lemma unique (ij : i ≠ j) (h : Rel x y) (h' : Rel x' y) : x = x' := by
  obtain ⟨e⟩ := B.has ij
  exact B.uniq ij ((B.iff ij).mp h e) ((B.iff ij).mp h' e)

lemma glue (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (gy : Good y) (gz : Good z) (h : Rel y z) :
    ∃ x : V i, Good x ∧ Rel x y ∧ Rel x z := by
  obtain ⟨e⟩ := B.has ij
  obtain ⟨f⟩ := B.has ik
  obtain ⟨x,g,a,b⟩ := B.triangle ij ik jk gy gz h e f
  refine ⟨x,g,(B.iff ij).mpr (fun e' => ?_), (B.iff ik).mpr (fun f' => ?_)⟩
  · obtain ⟨x',-,a',b'⟩ := B.triangle ij ik jk gy gz h e' f
    exact B.uniq ik b' b ▸ a'
  · obtain ⟨x',-,a',b'⟩ := B.triangle ij ik jk gy gz h e f'
    exact B.uniq ij a' a ▸ b'

lemma extend (A : Set I) (ha : A.Nontrivial) (v : ∀ i, V i)
    (good : ∀ i ∈ A, Good (v i))
    (rel : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Rel (v i) (v j)) :
    ∃ w : ∀ i, V i, (∀ i ∈ A, w i = v i) ∧ (∀ i, Good (w i)) ∧
      ∀ i j, i ≠ j → Rel (w i) (w j) := by
  obtain ⟨j,hj,k,hk,jk⟩ := ha
  have pick (i : I) : ∃ x : V i,
      (i ∈ A → x = v i) ∧ Good x ∧ (i ≠ j → Rel x (v j)) := by
    by_cases hi : i ∈ A
    · exact ⟨_,fun _ => rfl,good _ hi, rel _ hi _ hj⟩
    obtain ⟨x,g,r,-⟩ := B.glue (show i ≠ j from fun e => hi (e ▸ hj))
      (fun e => hi (e ▸ hk)) jk (good _ hj) (good _ hk) (rel _ hj _ hk jk)
    exact ⟨x,fun h => (hi h).elim,g,fun _ => r⟩
  choose w agree g star using pick
  refine ⟨w,agree,g,fun i l il => ?_⟩
  rcases eq_or_ne l j with rfl|lj
  · rw [agree _ hj]; exact star i il
  rcases eq_or_ne i j with rfl|ij
  · rw [agree _ hj]; exact B.sym lj (star _ lj)
  obtain ⟨x,-,r,s⟩ := B.glue il ij lj (g l) (good _ hj) (star _ lj)
  exact B.unique ij s (star _ ij) ▸ r

end Binder

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
