module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Recipe

/-! # Closure properties of good formulas -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Fan
open SharedCat
variable {I J K : Face}

def All (f : Fan I J) (P : ∀ {a b}, Path a b → Prop) : Prop :=
  ∀ i j, (f.entry i j).All P

variable {P Q R : ∀ {a b}, Path a b → Prop}

@[simp] lemma all_zero : All (0 : Fan I J) P := by simp [All]

@[simp] lemma all_neg (f : Fan I J) : (-f).All P ↔ f.All P := by simp [All]

@[simp] lemma all_add (f g : Fan I J) : (f+g).All P ↔ f.All P ∧ g.All P := by
  simp [All, forall_and]

@[simp] lemma all_sub (f g : Fan I J) : (f-g).All P ↔ f.All P ∧ g.All P := by
  simp [All, forall_and]

@[simp] lemma all_sum {α : Type*} (s : Finset α) (f : α → Fan I J) :
    (∑ k ∈ s, f k).All P ↔ ∀ k ∈ s, (f k).All P := by
  simp only [All, entry_sum, Expr.all_sum]
  exact ⟨fun h k hk i j => h i j k hk, fun h i j k hk => h k hk i j⟩

lemma All.imp {f : Fan I J} (hf : f.All P) (h : ∀ {a b} (p : Path a b), P p → Q p) :
    f.All Q :=
  fun i j => (hf i j).imp h

lemma All.comp {f : Fan I J} {g : Fan J K} (hf : f.All P) (hg : g.All Q)
    (h : ∀ {a b c} (p : Path a b) (q : Path b c), P p → Q q → R (p.comp q)) :
    (f.comp g).All R := by
  intro i k
  rw [entry_comp, Expr.all_sum]
  exact fun j _ => (hf i j).comp (hg j k) h


variable {s : Scale} {n m l l' : ℕ} {lo lo' hi hi' : ℝ}
variable {f g : Fan I J}

structure Specs (s : Scale) (n l : ℕ) (lo hi : ℝ) {a b} (p : Path a b) : Prop where
  plain : p.All Step.Plain
  vertices : p.On fun x => x.I ⊆ Finset.range n
  len : p.length ≤ l
  delays : Delays s p lo hi

namespace Good

lemma all (h : f.Good s n l lo hi) : f.All (Specs s n l lo hi) :=
  fun _ _ x hx => ⟨h.plain _ _ x hx, h.vertices _ _ x hx, h.len _ _ x hx, h.delays _ _ x hx⟩

lemma make (h : f.All (Specs s n l lo hi)) (hc : ∀ i j, (f.entry i j).card ≤ 2^l) :
    f.Good s n l lo hi where
  plain i j x hx := (h i j x hx).plain
  vertices i j x hx := (h i j x hx).vertices
  len i j x hx := (h i j x hx).len
  delays i j x hx := (h i j x hx).delays
  card := hc

lemma zero : (0 : Fan I J).Good s n l lo hi :=
  make all_zero (by simp)

lemma mono (hf : f.Good s n l lo hi) (hn : n ≤ m) (hl : l ≤ l') (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    f.Good s m l' lo' hi' :=
  make (hf.all.imp fun _ hp => ⟨hp.plain,
    hp.vertices.imp (fun _ h => h.trans (Finset.range_mono hn)), hp.len.trans hl,
    hp.delays.mono hlo hhi⟩)
    (fun i j => (hf.card i j).trans (Nat.pow_le_pow_right (by decide) hl))

lemma cost (hf : f.Good s n l lo hi) (hl : l ≤ l') :
    f.Good s n l' lo hi := hf.mono le_rfl hl le_rfl le_rfl

lemma neg (hf : f.Good s n l lo hi) : (-f).Good s n l lo hi :=
  make ((all_neg _).mpr hf.all) (by simpa using hf.card)

lemma add (hf : f.Good s n l lo hi) (hg : g.Good s n l lo hi) :
    (f+g).Good s n (l+1) lo hi := by
  refine make ((all_add ..).mpr ⟨(hf.cost (Nat.le_succ l)).all, (hg.cost (Nat.le_succ l)).all⟩) ?_
  intro i j
  rw [entry_add, Multiset.card_add, pow_succ, mul_two]
  exact Nat.add_le_add (hf.card i j) (hg.card i j)

lemma sub (hf : f.Good s n l lo hi) (hg : g.Good s n l lo hi) :
    (f-g).Good s n (l+1) lo hi := hf.add hg.neg

lemma add' (hf : f.Good s n l lo hi) (hg : g.Good s n l' lo hi) :
    (f+g).Good s n (l+l'+1) lo hi :=
  (hf.cost (Nat.le_add_right ..)).add (hg.cost (Nat.le_add_left ..))

lemma sub' (hf : f.Good s n l lo hi) (hg : g.Good s n l' lo hi) :
    (f-g).Good s n (l+l'+1) lo hi := hf.add' hg.neg

lemma sum {α : Type*} {s' : Finset α} {f : α → Fan I J}
    (h : ∀ k ∈ s', (f k).Good s n l lo hi) :
    (∑ k ∈ s', f k).Good s n (l+s'.card) lo hi := by
  classical
  induction s' using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (I := I) (J := J))
  | insert k t hk ih =>
    rw [Finset.sum_insert hk, Finset.card_insert_of_notMem hk, ← Nat.add_assoc]
    exact ((h k (by simp)).cost (Nat.le_add_right ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma comp (hf : f.Good s n l lo hi) {g : Fan J K} (hg : g.Good s n l' lo' hi') :
    (f.comp g).Good s n (l+l'+n) (lo+lo') (hi+hi') := by
  refine make (hf.all.comp hg.all fun p q hp hq => ?_) ?_
  · exact ⟨(Word.all_comp ..).mpr ⟨hp.plain, hq.plain⟩,
      (Word.on_comp ..).mpr ⟨hp.vertices, hq.vertices⟩,
      by rw [Word.length_comp]; exact (Nat.add_le_add hp.len hq.len).trans (Nat.le_add_right ..),
      hp.delays.comp hq.delays⟩
  intro i k
  rw [entry_comp, Multiset.card_sum]
  simp only [Expr.card_comp]
  by_cases hJ : J ⊆ Finset.range n

  · calc
      _ ≤ ∑ _j : J, 2^l * 2^l' :=
        Finset.sum_le_sum (fun j _ => Nat.mul_le_mul (hf.card i j) (hg.card j k))
      _ = J.card * 2^(l+l') := by simp [pow_add]
      _ ≤ _ := by
        rw [pow_add 2 (l+l'), mul_comm _ (2^n)]
        refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.lt_two_pow_self (n := n)).le)
        simpa using Finset.card_le_card hJ
  · have h (j : J) : f.entry i j = 0 :=
      Multiset.eq_zero_iff_forall_notMem.mpr fun x hx => hJ (hf.vertices _ _ x hx).dst
    simp [h]

lemma delays' (hf : f.Good s n l lo hi) (h : f.All fun p => Delays s p lo' hi') :
    f.Good s n l lo' hi' :=
  { hf with delays := h }

lemma lower (hf : f.Good s n l lo hi)
    (h : f.All fun {a b} p => ∀ {t u}, Fits s p t u → lo' ≤ t a.r - u b.r) :
    f.Good s n l lo' hi :=
  hf.delays' (fun i j x hx => ⟨h i j x hx, (hf.delays i j x hx).budget⟩)

lemma persist (hf : f.Good s n l lo hi) (i : ℕ)
    (h : f.All fun p => p.On fun x => i ∈ x.I) :
    f.Good s n l lo s.horizon :=
  hf.delays' (fun i' j x hx => ⟨(hf.delays i' j x hx).lower, .persist i (h i' j x hx)⟩)

end Good

@[simp] lemma all_unit :
    (unit I).All P ↔ ∀ i : I, P (Word.nil (a := room I i)) := by
  constructor
  · intro h i
    simpa [entry, unit] using h i i
  · intro h i j
    by_cases he : i = j
    · subst j; simpa [entry, unit] using h i
    · simp [entry, unit, he]

variable {x : ℕ}

@[simp] lemma all_leaf (e : Adds x I J) :
    (leaf e).All P ↔ ∀ i j (he : _), @P (room I i) (room J j) (.single (.leaf x e he)) := by
  constructor
  · intro h i j he
    simpa [entry, leaf, show i.val = j.val from he] using h i j
  · intro h i j
    unfold entry leaf
    split
    · rw [Expr.all_single]; exact h i j _
    · exact Expr.all_zero _

@[simp] lemma all_rm (e : Adds x I J) :
    (rm e).All P ↔ ∀ i j (he : _), @P (room J i) (room I j) (.single (.drop x e he)) := by
  constructor
  · intro h i j he
    simpa [entry, rm, show i.val = j.val from he] using h i j
  · intro h i j
    unfold entry rm
    split
    · rw [Expr.all_single]; exact h i j _
    · exact Expr.all_zero _

@[simp] lemma all_swap (e : Adds x I J) :
    (swap e).All P ↔ ∀ i (j : J) (he : x = j.val), @P (room I i) (room J j)
      (.single (.switch (show Adds j.val I J from he ▸ e))) := by
  constructor
  · intro h i j he
    simpa [entry, swap, _root_.dite_eq_left he] using h i j
  · intro h i j
    unfold entry swap
    split
    · rename_i he; rw [Expr.all_single]; exact h i j he
    · exact Expr.all_zero _

namespace Good

lemma unit (h : I ⊆ Finset.range n) : (Fan.unit I).Good s n 0 0 0 := by
  refine make (all_unit.mpr fun i => ⟨trivial, h, le_rfl, .nonneg .nil⟩) ?_
  intro i j
  by_cases he : i = j
  · subst j; simp [entry, Fan.unit]
  · simp [entry, Fan.unit, he]

lemma leaf (e : Adds x I J) (h : J ⊆ Finset.range n) :
    (Fan.leaf e).Good s n 1 0 0 := by
  refine make ((all_leaf e).mpr fun i j he => ⟨⟨trivial,trivial⟩, ⟨e.subset.trans h,h⟩, le_rfl,
    .nonneg (.constant _ ⟨he,rfl⟩)⟩) ?_
  intro i j; unfold entry Fan.leaf; split <;> simp

lemma rm (e : Adds x I J) (h : J ⊆ Finset.range n) :
    (Fan.rm e).Good s n 1 0 0 := by
  refine make ((all_rm e).mpr fun i j he => ⟨⟨trivial,trivial⟩, ⟨h,e.subset.trans h⟩, le_rfl,
    .nonneg (.constant _ ⟨he,rfl⟩)⟩) ?_
  intro i j; unfold entry Fan.rm; split <;> simp

lemma swap (e : Adds x I J) (h : J ⊆ Finset.range n) :
    (Fan.swap e).Good s n 1 0 s.horizon := by
  refine make ((all_swap e).mpr fun i j he => ⟨⟨trivial,trivial⟩, ⟨e.subset.trans h,h⟩, le_rfl,
    .nonneg (.single _)⟩) ?_
  intro i j; unfold entry Fan.swap; split <;> simp

lemma ins (e : Adds x I J) (h : J ⊆ Finset.range n) :
    (Fan.ins e).Good s n 2 0 s.horizon :=
  ((leaf e h).mono le_rfl le_rfl le_rfl s.horizon_pos.le).add (swap e h)

end Good
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Fan
