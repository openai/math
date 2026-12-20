module
public import OAI.NumberTheory.BSD.C04.G.Planner.Shuffle

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

open Finset Function
open scoped BigOperators

variable {b : GRW} {r : Round b} {i : Fin b.D}

variable (r) (i)

private lemma cellPos (c : r.Cell i) : 0 < r.mass i c := by
  have hlen (p : Partition) (t : p.Idx) : 0 < p.len t :=
    sub_pos.mpr (p.strictMono (by simp))
  refine div_pos (mul_pos (hlen _ _) (hlen _ _)) ?_
  unfold denom
  split
  · exact mul_pos (Nat.cast_pos.mpr b.W_pos) (Nat.cast_pos.mpr r.d_bounds.1)
  · exact Nat.cast_pos.mpr b.R_pos

/-- Mass of a group of cells. -/
def weigh (s : Finset (r.Cell i)) : ℝ := ∑ c ∈ s, r.mass i c

lemma weigh_nonneg (s : Finset (r.Cell i)) : 0 ≤ r.weigh i s :=
  sum_nonneg fun _ _ ↦ (cellPos ..).le

lemma weigh_empty : r.weigh i ∅ = 0 := sum_empty

lemma weigh_mono {s t : Finset (r.Cell i)} (h : s ⊆ t) :
    r.weigh i s ≤ r.weigh i t :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ (cellPos ..).le)

lemma weigh_union {s t : Finset (r.Cell i)} (h : Disjoint s t) :
    r.weigh i (s ∪ t) = r.weigh i s + r.weigh i t := sum_union h

lemma weigh_insert {s : Finset (r.Cell i)} {c : r.Cell i} (h : c ∉ s) :
    r.weigh i (insert c s) = r.mass i c + r.weigh i s := sum_insert h

variable {r i}

/-- Single-label prefix. -/
def Stem (a : Finset (r.Cell i)) : Prop :=
  ∀ (x y : r.Cell i), x.col = y.col → x.age ≤ y.age → y ∈ a → x ∈ a

lemma Stem.empty : Stem (∅ : Finset (r.Cell i)) := by simp [Stem]
lemma Stem.univ : Stem (univ : Finset (r.Cell i)) := by simp [Stem]

/-- Deposit on one label. -/
def batch (l : r.Label i) (a : Finset (r.Cell i)) : r.Stock i :=
  a.map (Embedding.sectR l _)

/-! ### Stocks of deposits -/

namespace Stock

/-- The prefix condition of stock validity. -/
def Rooted (s : r.Stock i) : Prop :=
  ∀ (l : r.Label i) (x y : r.Cell i),
    x.col = y.col → x.age ≤ y.age → (l, y) ∈ s → (l, x) ∈ s

/-- The label is available, i.e., not yet represented in the stock. -/
def Fresh (s : r.Stock i) (l : r.Label i) : Prop :=
  ∀ c, (l, c) ∉ s

variable {s t : r.Stock i} {a d : Finset (r.Cell i)} {l : r.Label i}

lemma mass_mono (h : s ⊆ t) : s.mass ≤ t.mass :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ (cellPos ..).le)

lemma mass_union_le (s t : r.Stock i) : Stock.mass (s ∪ t) ≤ s.mass + t.mass := by
  unfold mass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ (cellPos ..).le)

lemma Valid.rooted (h : s.Valid) : s.Rooted := h.2

lemma Valid.of_subset (h : t.Valid) (hs : s.Rooted) (hst : s ⊆ t) :
    s.Valid := ⟨(mass_mono hst).trans h.1, hs⟩

lemma Rooted.union (hs : s.Rooted) (ht : t.Rooted) : Rooted (s ∪ t) := by
  intro l x y hc ha
  rw [mem_union, mem_union]
  exact Or.imp (hs l x y hc ha) (ht l x y hc ha)

section

variable {ι : Type*} (u : Finset ι) (f : ι → r.Stock i)

lemma mass_biUnion_le :
    Stock.mass (u.biUnion f) ≤ ∑ k ∈ u, (f k).mass := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Stock.mass]
  | insert k u hk ih =>
    rw [biUnion_insert, sum_insert hk]
    exact (mass_union_le ..).trans (by gcongr)

lemma Rooted.biUnion (h : ∀ k ∈ u, (f k).Rooted) : Rooted (u.biUnion f) := by
  intro l x y hc ha hy
  obtain ⟨k, hk, hky⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨_, hk, h k hk l x y hc ha hky⟩

lemma Fresh.biUnion (h : ∀ k ∈ u, (f k).Fresh l) : Fresh (u.biUnion f) l := by
  intro c hc
  obtain ⟨k, hk, hkc⟩ := mem_biUnion.mp hc
  exact h k hk c hkc

end

lemma Fresh.union (hs : s.Fresh l) (ht : t.Fresh l) : Fresh (s ∪ t) l :=
  fun c hc ↦ (mem_union.mp hc).elim (hs c) (ht c)

lemma Fresh.move (h : s.Fresh l) (π : Equiv.Perm (r.Label i)) :
    (s.move π).Fresh (π l) := by
  intro c
  rw [mem_move, Equiv.symm_apply_apply]
  exact h c

lemma Fresh.move_swap {l' : r.Label i} (h : s.Fresh l) (h' : s.Fresh l') :
    s.move (Equiv.swap l l') = s := by
  apply move_eq_of_fixed
  rintro ⟨k,c⟩ hkc
  change Equiv.swap l l' k = k
  exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact h _ hkc)
    (by rintro rfl; exact h' _ hkc)

end Stock

section Batch

variable (l : r.Label i) (a : Finset (r.Cell i))

lemma mem_batch (k : r.Label i) (c : r.Cell i) :
    (k, c) ∈ batch l a ↔ k = l ∧ c ∈ a := by
  simp [batch, eq_comm, and_comm]

lemma mass_batch : (batch l a).mass = r.weigh i a := by
  unfold Stock.mass batch
  rw [sum_map]; rfl

lemma move_batch (π : Equiv.Perm (r.Label i)) :
    (batch l a).move π = batch (π l) a := by
  unfold Stock.move batch
  rw [map_map]; rfl

lemma batch_insert (c : r.Cell i) : batch l (insert c a) = insert (l, c) (batch l a) :=
  map_insert ..

lemma insert_union_batch (c : r.Cell i) (s : r.Stock i) :
    insert (l, c) (s ∪ batch l a) = s ∪ batch l (insert c a) := by
  rw [batch_insert, union_insert]

lemma batch_empty : batch l ∅ = ∅ := map_empty _

variable {l a}

lemma batch_subset {d : Finset (r.Cell i)} (h : a ⊆ d) : batch l a ⊆ batch l d :=
  map_subset_map.mpr h

lemma Stem.batch (h : Stem a) : (batch l a).Rooted := by
  intro k x y hc ha
  rw [mem_batch, mem_batch]
  exact And.imp_right (h x y hc ha)

lemma Stock.Fresh.batch {k : r.Label i} (h : k ≠ l) : (batch l a).Fresh k :=
  fun _ hc ↦ h ((mem_batch ..).mp hc).1

lemma Stock.Fresh.disjoint {s : r.Stock i} (h : s.Fresh l) :
    Disjoint s (Round.batch l a) := by
  rw [disjoint_left]
  rintro ⟨k,c⟩ hs hb
  obtain ⟨rfl,-⟩ := (mem_batch ..).mp hb
  exact h c hs

end Batch

/-! ### Repetition lemma -/

/-- Repeating a deposit on fresh labels costs at least the number of
repetitions times one marginal price. Uses both symmetry and supermodularity. -/
lemma Market.Fair.repetition {M : r.Market i} (h : M.Fair)
    {s t : r.Stock i} {a : Finset (r.Cell i)} {l : r.Label i}
    {ι : Type*} (u : Finset ι) (f : ι → r.Label i)
    (inj : Injective f)
    (hs : s.Valid) (ht : t.Valid) (hst : s ⊆ t) (ha : Stem a)
    (hl : s.Fresh l)
    (hf : ∀ k ∈ u, s.Fresh (f k))
    (hb : ∀ k ∈ u, batch (f k) a ⊆ t) :
    M.bill s + u.card * (M.bill (s ∪ batch l a) - M.bill s) ≤ M.bill t := by
  classical
  induction u using Finset.induction_on generalizing t with
  | empty => simpa using h.mono hs ht hst
  | @insert k u hk ih =>
    have hkf := hf k (mem_insert_self ..)
    let v : r.Stock i := s ∪ u.biUnion fun y ↦ batch (f y) a
    have hsv : s ⊆ v := subset_union_left
    have hvt : v ⊆ t :=
      union_subset hst (biUnion_subset.mpr fun y hy ↦ hb y (mem_insert_of_mem hy))
    have hv : v.Valid := ht.of_subset
      (hs.rooted.union (Stock.Rooted.biUnion _ _ fun _ _ ↦ ha.batch)) hvt
    have hi := ih hv hsv (fun y hy ↦ hf y (mem_insert_of_mem hy)) (fun y hy ↦
      (subset_biUnion_of_mem (fun z ↦ batch (f z) a) hy).trans subset_union_right)

    let p : r.Stock i := s ∪ batch (f k) a
    have hpt : p ⊆ t := union_subset hst (hb k (mem_insert_self ..))
    have hp : p.Valid := ht.of_subset (hs.rooted.union ha.batch) hpt
    have hpvt := union_subset hvt hpt
    have hpv := ht.of_subset (hv.rooted.union hp.rooted) hpvt

    have hvf : v.Fresh (f k) :=
      hkf.union (Stock.Fresh.biUnion _ _ fun y hy ↦
        Stock.Fresh.batch fun e ↦ hk ((inj e).symm ▸ hy))
    have inter : v ∩ p = s := by
      unfold p; rw [inter_union_distrib_left,
        disjoint_iff_inter_eq_empty.mp hvf.disjoint, union_empty, inter_eq_right.mpr hsv]

    have hp_eq : M.bill p = M.bill (s ∪ batch l a) := by
      rw [← h.move (Equiv.swap l (f k)) (s ∪ batch (f k) a), Stock.move_union,
        hl.move_swap hkf, move_batch, Equiv.swap_apply_right]

    have hm := h.mono hpv ht hpvt
    have hn := h.supermod hv hp (inter.symm ▸ hs) hpv
    rw [inter, hp_eq] at hn
    rw [card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one]
    linarith only [hm, hn, hi]

/-! ### Listing single-label requests in valid order -/

/-- Listing of cells by specifying all the cells strictly earlier.
(For traversal of one label.) -/
abbrev Roll (r : Round b) (i : Fin b.D) := r.Cell i → Finset (r.Cell i)

namespace Roll

structure Stage (a d : Finset (r.Cell i)) (c : r.Cell i) (p : Finset (r.Cell i)) : Prop where
  low : a ⊆ p
  high : insert c p ⊆ d
  notMem : c ∉ p
  stem : Stem p
  stem_insert : Stem (insert c p)

/-- Roll valid from one deposit to another. Lists the difference.
We use concatenation as well as a basic traversal sorted by age. -/
structure Good (f : r.Roll i) (a d : Finset (r.Cell i)) : Prop where
  sub : a ⊆ d
  stage {c} : c ∈ d \ a → Stage a d c (f c)
  pair {c c'} : c ∈ d \ a → c' ∈ d \ a → c ≠ c' →
    insert c (f c) ⊆ f c' ∨ insert c' (f c') ⊆ f c

/-- Concatenate two rolls. -/
def thenVia (f : r.Roll i) (d : Finset (r.Cell i)) (g : r.Roll i) : r.Roll i :=
  fun c ↦ if c ∈ d then f c else g c

/-- List `d` after `a` in the fixed cell order (dropping repetitions). -/
def list (a d : Finset (r.Cell i)) : r.Roll i :=
  fun c ↦ a ∪ {x ∈ d | x < c}

variable {a d e : Finset (r.Cell i)} {f g : r.Roll i}

lemma Good.thenVia (hf : f.Good a d) (hg : g.Good d e) :
    (f.thenVia d g).Good a e := by
  have parts {c} (hc : c ∈ e \ a) :
      (c ∈ d \ a ∧ f.thenVia d g c = f c) ∨ (c ∈ e \ d ∧ f.thenVia d g c = g c) := by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hc
    by_cases c ∈ d <;> simp [*, Roll.thenVia]
  refine ⟨hf.sub.trans hg.sub, ?_, ?_⟩
  · intro c hc
    rcases parts hc with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h']
    · exact { hf.stage h with high := (hf.stage h).high.trans hg.sub }
    · exact { hg.stage h with low := hf.sub.trans (hg.stage h).low }
  · intro x y hx hy ne
    rcases parts hx with ⟨p,p'⟩|⟨p,p'⟩ <;>
      rcases parts hy with ⟨q,q'⟩|⟨q,q'⟩ <;> rw [p', q']
    · exact hf.pair p q ne
    · exact .inl ((hf.stage p).high.trans (hg.stage q).low)
    · exact .inr ((hf.stage q).high.trans (hg.stage p).low)
    · exact hg.pair p q ne

lemma good_list (ha : Stem a) (had : Stem (a ∪ d)) :
    (list a d).Good a (a ∪ d) := by
  have mem (c x) :
      x ∈ list a d c ↔ x ∈ a ∨ (x ∈ a ∪ d ∧ x < c) := by
    simp only [list, mem_union, mem_filter]
    tauto
  have mem' (c x) (hc : c ∈ a ∪ d) :
      x ∈ insert c (list a d c) ↔ x ∈ a ∨ (x ∈ a ∪ d ∧ x ≤ c) := by
    rw [mem_insert, mem, le_iff_eq_or_lt]
    obtain rfl | h := eq_or_ne x c
    · tauto
    · simp [h]
  have le {x y : r.Cell i} (hc : x.col = y.col) (h : x.age ≤ y.age) : x ≤ y :=
    Cell.le_iff.mpr (h.lt_or_eq.imp_right fun e ↦ ⟨e, hc.le⟩)
  refine ⟨subset_union_left, ?_, ?_⟩
  · intro c hc
    obtain ⟨hc, hc'⟩ := mem_sdiff.mp hc
    refine ⟨subset_union_left, insert_subset hc ?_, ?_, ?_, ?_⟩
    · exact union_subset_union (Subset.refl _) (filter_subset ..)
    · simp [mem, hc']
    · intro x y he hy
      rw [mem, mem]
      exact Or.imp (ha _ _ he hy) (And.imp (had _ _ he hy) (lt_of_le_of_lt (le he hy)))
    · intro x y he hy
      rw [mem' c _ hc, mem' c _ hc]
      exact Or.imp (ha _ _ he hy) (And.imp (had _ _ he hy) (le_trans (le he hy)))
  · intro x y hx hy ne
    have aux {x y} (h : x ∈ (a ∪ d) \ a) (hlt : x < y) :
        insert x (list a d x) ⊆ list a d y := by
      intro z hz
      rw [mem' x z (mem_sdiff.mp h).1] at hz
      rw [mem]
      exact hz.imp_right (And.imp_right fun hle ↦ hle.trans_lt hlt)
    exact (lt_or_gt_of_ne ne).imp (aux hx) (aux hy)

lemma good_list_of_subset (ha : Stem a) (hd : Stem d) (had : a ⊆ d) :
    (list a d).Good a d := by
  have h := union_eq_right.mpr had
  simpa only [h] using good_list (d := d) ha (by rwa [h])

end Roll

namespace Step

/-- Use the stock `s` for other labels and the stated deposit on this label. -/
def forward (s : r.Stock i) (l : r.Label i) (p : Finset (r.Cell i)) (c : r.Cell i) : r.Step i :=
  ⟨c, some (s ∪ batch l p, l)⟩

lemma move_forward (s : r.Stock i) (l : r.Label i) (p : Finset (r.Cell i)) (c : r.Cell i)
    (π : Equiv.Perm (r.Label i)) :
    (forward s l p c).move π = forward (s.move π) (π l) p c := by
  simp [move, forward, Stock.move_union, move_batch]

def rev (c : r.Cell i) : r.Step i := ⟨c, none⟩

/-- Pairwise compatibility: identical or strictly ordered. -/
def Compat (p q : r.Step i) : Prop := p = q ∨ p.Before q ∨ q.Before p

lemma Compat.symm {p q : r.Step i} (h : p.Compat q) : q.Compat p :=
  h.imp Eq.symm Or.symm

lemma compat_rev (c d : r.Cell i) (h : c.col = d.col) :
    Compat (rev c) (rev d) := by
  rcases lt_trichotomy c.age d.age with h'|h'|h'
  · exact .inr (.inr h')
  · exact .inl (congrArg rev (Cell.ext h h'))
  · exact .inr (.inl h')

end Step

namespace Roll
open Step

variable {a d p a' d' p' : Finset (r.Cell i)}
  {s t : r.Stock i} {l l' : r.Label i} {c c' : r.Cell i}

lemma Stage.forward_valid (h : Stage a d c p)
    (hs : s.Rooted) (hv : Stock.Valid (s ∪ batch l d)) (hl : s.Fresh l) :
    (forward s l p c).Valid := by
  simp only [Step.Valid, forward, mem_union, mem_batch, true_and, insert_union_batch]
  exact ⟨hv.of_subset (hs.union h.stem.batch)
      (union_subset_union (Subset.refl _) (batch_subset ((subset_insert ..).trans h.high))),
    not_or.mpr ⟨hl c, h.notMem⟩,
    hv.of_subset (hs.union h.stem_insert.batch)
      (union_subset_union (Subset.refl _) (batch_subset h.high))⟩

lemma Stage.forward_before (h : Stage a d c p) (h' : Stage a' d' c' p')
    (hsub : s ∪ batch l d ⊆ t ∪ batch l' a') :
    (forward s l p c).Before (forward t l' p' c') := by
  simp only [Step.Before, forward, insert_union_batch]
  exact (union_subset_union (Subset.refl _) (batch_subset h.high)).trans
    (hsub.trans (union_subset_union (Subset.refl _) (batch_subset h'.low)))

lemma Good.forward_compat {f : r.Roll i} (hf : f.Good a d)
    (hc : c ∈ d \ a) (hc' : c' ∈ d \ a) :
    (forward s l (f c) c).Compat (forward s l (f c') c') := by
  obtain rfl | ne := eq_or_ne c c'
  · exact .inl rfl
  right
  simp only [Step.Before, forward, insert_union_batch]
  exact (hf.pair hc hc' ne).imp
    (fun h ↦ union_subset_union (Subset.refl _) (batch_subset h))
    (fun h ↦ union_subset_union (Subset.refl _) (batch_subset h))

end Roll

/-- For two distinct addresses, compare the steps at a first difference.
Only the earlier cells need to agree. -/
lemma Addr.before_or_before {a a' : r.Addr} (hne : a ≠ a')
    (hstep : ∀ i, (∀ j < i, (a j).cell = (a' j).cell) → (a i).Compat (a' i)) :
    a.Before a' ∨ a'.Before a := by
  classical
  have h : ({i | a i ≠ a' i} : Finset _).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, by simp [hi]⟩
  let i := min' _ h
  have hi := (mem_filter.mp (min'_mem _ h)).2
  have hag : a.Agree a' i.val := fun j hj ↦ by
    by_contra hj'
    exact (not_le_of_gt (show j < i from hj)) (min'_le _ _ (by simp [hj']))
  exact ((hstep i (fun _ hj ↦ congrArg _ (hag _ hj))).resolve_left hi).imp
    (fun h ↦ ⟨i, hag, h⟩) (fun h ↦ ⟨i, fun _ hj ↦ (hag _ hj).symm, h⟩)

end OAI.NumberTheory.BSD.C04.G.Round
