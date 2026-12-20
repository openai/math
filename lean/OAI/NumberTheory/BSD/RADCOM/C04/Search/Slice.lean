module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Window

/-!
Axis-local slices (interval on age and, at axis zero, interval in x-offset).
A shape is a prefix-type slice on one axis. For a placement of labels,
each shape can be represented by a global cut (under the Atlas hypotheses).

Also, length calculations for boxes of slices on disjoint axes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open Set OAI.NumberTheory.HeckeWeil.AR

variable {g n : ℕ} {i : Axis g}

namespace Seg.Inside

variable {s t u : Seg}

lemma trans (h : s.Inside t) (k : t.Inside u) : s.Inside u :=
  ⟨k.1.trans h.1, h.2.1, h.2.2.trans k.2.2⟩

lemma subset (h : s.Inside t) : s.set ⊆ t.set :=
  Ioc_subset_Ioc h.1 h.2.2

lemma nonneg (h : s.Inside t) : 0 ≤ s.width :=
  sub_nonneg.mpr h.2.1

lemma refl (h : 0 ≤ s.width) : s.Inside s :=
  ⟨le_rfl, sub_nonneg.mp h, le_rfl⟩

end Seg.Inside

lemma Coord.u_pos (c : Coord g n) (i) : 0 < c.u i := (c.umem i).1

lemma Coord.zero_le (c : Coord g n) : c.u 0 ≤ 1 / n := by
  simpa only [uspan, bound, ite_true] using (c.umem 0).2

lemma bound_nonneg (n) (i : Axis g) : 0 ≤ bound n i := by
  unfold bound; split <;> positivity

structure Slice (n : ℕ) (i : Axis g) where
  x : Seg
  u : Seg

/-- Transverse factor of amount. -/
def transverse (i : Axis g) (x : Seg) : ℝ :=
  if i = 0 then x.width else 1

lemma transverse_nonneg {x : Seg} (h : i = 0 → x.Inside (xspan n)) :
    0 ≤ transverse i x := by
  unfold transverse
  split
  · exact (h ‹_›).nonneg
  · exact zero_le_one

namespace Slice

variable (s : Slice n i)

def Ok : Prop :=
  (i = 0 → s.x.Inside (xspan n)) ∧ s.u.Inside (uspan n i)

def event : Set (Coord g n) :=
  {c | (i = 0 → c.x ∈ s.x.set) ∧ c.u i ∈ s.u.set}

def amount : ℝ := transverse i s.x * s.u.width

lemma Ok.nonneg {s : Slice n i} (h : s.Ok) : 0 ≤ s.amount :=
  mul_nonneg (transverse_nonneg h.1) h.2.nonneg

def full (n : ℕ) (i : Axis g) : Slice n i :=
  ⟨xspan n, uspan n i⟩

lemma full_ok (n) (i : Axis g) : (full n i).Ok := by
  refine ⟨fun _ => ⟨le_rfl, ?_,le_rfl⟩, le_rfl, bound_nonneg .., le_rfl⟩
  exact neg_le_self (by positivity)

lemma full_mem (c : Coord g n) (i) : c ∈ (full n i).event :=
  ⟨fun _ => c.xmem, c.umem i⟩

lemma full_amount (n) (hi : i ≠ 0) : (full n i).amount = 1 := by
  simp [amount, transverse, hi, full, Seg.width, uspan, bound]

end Slice

structure Shape (n : ℕ) (i : Axis g) where
  x : Seg
  top : ℝ

namespace Shape

variable (s : Shape n i)

def Ok : Prop :=
  (i = 0 → s.x.Inside (xspan n)) ∧ s.top ∈ Icc 0 (bound n i)

def event : Set (Coord g n) :=
  {c | (i = 0 → c.x ∈ s.x.set) ∧ c.u i ≤ s.top}

def amount : ℝ := transverse i s.x * s.top

def slice : Slice n i := ⟨s.x, ⟨0,s.top⟩⟩

def empty : Shape n i := ⟨⟨0,0⟩,0⟩

instance : Inhabited (Shape n i) := ⟨empty⟩

lemma slice_event : s.slice.event = s.event := by
  ext c
  exact ⟨fun p => ⟨p.1,p.2.2⟩, fun p => ⟨p.1,c.u_pos _,p.2⟩⟩

lemma slice_amount : s.slice.amount = s.amount := by
  simp only [Slice.amount, slice, Seg.width, sub_zero, amount]

lemma event_ne (hi : i ≠ 0) : s.event = {c | c.u i ≤ s.top} := by
  simp only [event, hi, false_implies, true_and]

lemma amount_ne (hi : i ≠ 0) : s.amount = s.top := by
  simp [amount, transverse, hi]

variable {s}

lemma Ok.slice (h : s.Ok) : s.slice.Ok :=
  ⟨h.1, le_rfl, h.2⟩

lemma Ok.nonneg (h : s.Ok) : 0 ≤ s.amount :=
  mul_nonneg (transverse_nonneg h.1) h.2.1

lemma Ok.height (h : s.Ok) (hi : i ≠ 0) : s.top ∈ Icc 0 1 := by
  simpa [bound, hi] using h.2

lemma subset {t : Shape n i} (col : i = 0 → s.x.set ⊆ t.x.set)
    (le : s.top ≤ t.top) : s.event ⊆ t.event :=
  fun _ p => ⟨fun e => col e (p.1 e), p.2.trans le⟩

lemma empty_ok : (empty : Shape n i).Ok :=
  ⟨fun _ => ⟨neg_nonpos.mpr (by positivity), le_rfl, one_div_nonneg.mpr (by positivity)⟩,
    le_rfl, bound_nonneg ..⟩

lemma empty_event : (empty : Shape n i).event = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun c p => (c.u_pos i).not_ge p.2

lemma empty_amount : (empty : Shape n i).amount = 0 := mul_zero _

section
variable {r : Shape n (0 : Axis g)}

lemma event_zero (r : Shape n (0 : Axis g)) :
    r.event = {c | c.x ∈ r.x.set ∧ c.u 0 ≤ r.top} := by
  simp only [event, true_implies]

lemma amount_zero (r : Shape n (0 : Axis g)) :
    r.amount = r.x.width * r.top := by
  simp [amount, transverse]

lemma Ok.height_zero (h : r.Ok) : r.top ∈ Icc 0 (1 / (n : ℝ)) := by
  simpa [bound] using h.2
end

end Shape

variable {L : Type 1}

namespace Atlas

def put (A : Atlas g n L) (l : Labs g n) (s : Shape n i) : L :=
  if i = 0 then A.west (l 0) s.x s.top
  else A.front (l 0) i (l i) s.top

end Atlas

def Match (i : Axis g) (l m : Labs g n) : Prop :=
  l 0 = m 0 ∧ l i = m i

variable {A : Atlas g n L} {l m : Labs g n}

lemma Match.symm (e : Match i l m) : Match i m l := ⟨e.1.symm, e.2.symm⟩

lemma Match.refl : Match i l l := ⟨rfl,rfl⟩

lemma Match.put (e : Match i l m) (s : Shape n i) :
    A.put l s = A.put m s := by
  unfold Atlas.put; rw [e.1, e.2]

namespace Atlas.Ok
variable [RankLat L] (h : A.Ok)
include h

lemma shape (l : Labs g n) {s : Shape n i} (hs : s.Ok) :
    A.Has l s.event (A.put l s) := by
  unfold put
  split
  · subst i
    rw [s.event_zero]
    exact h.west l (hs.1 rfl) hs.height_zero
  · rename_i hi
    rw [s.event_ne hi]
    exact h.front l hi (hs.height hi)

lemma shape_match (e : Match i l m) {s : Shape n i} (hs : s.Ok) :
    A.Has m s.event (A.put l s) := by
  rw [e.put]
  exact h.shape _ hs

lemma put_mono (l : Labs g n) {s t : Shape n i} (hs : s.Ok) (ht : t.Ok)
    (inc : s.event ⊆ t.event) : A.put l s ≤ A.put l t :=
  h.mono (h.shape l hs) (h.shape l ht) inc

end Atlas.Ok

/-- Box of slices on given axes, with product of amounts. -/
def Box (I : Finset (Axis g)) (d : Set (Coord g n)) (v : ℝ) : Prop :=
  ∃ s : (i : Axis g) → Slice n i,
    (∀ i ∈ I, (s i).Ok) ∧
    d = {c | ∀ i ∈ I, c ∈ (s i).event} ∧ v = ∏ i ∈ I, (s i).amount

variable {I J : Finset (Axis g)} {d e : Set (Coord g n)} {v w : ℝ}

namespace Box

lemma empty : Box ∅ (univ : Set (Coord g n)) 1 :=
  ⟨Slice.full n, by simp⟩

lemma slice {s : Slice n i} (ok : s.Ok) :
    Box {i} s.event s.amount :=
  ⟨Function.update (Slice.full n) i s, by simp [ok]⟩

lemma shape {s : Shape n i} (ok : s.Ok) :
    Box {i} s.event s.amount := by
  simpa only [s.slice_event, s.slice_amount] using slice ok.slice

lemma union (h : Box I d v) (k : Box J e w) (dis : Disjoint I J) :
    Box (I ∪ J) (d ∩ e) (v * w) := by
  obtain ⟨s,ok,rfl,rfl⟩ := h
  obtain ⟨t,yes,rfl,rfl⟩ := k
  let r : (i : Axis g) → Slice n i := fun i => if i ∈ I then s i else t i
  have left i (hi : i ∈ I) : r i = s i := ite_eq_left hi
  have right i (hi : i ∈ J) : r i = t i := ite_eq_right (Finset.disjoint_right.mp dis hi)
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [Finset.forall_mem_union]
    exact ⟨fun i hi => left i hi ▸ ok i hi, fun i hi => right i hi ▸ yes i hi⟩
  · ext
    simp +contextual only [mem_inter_iff, mem_ofPred, Finset.forall_mem_union, left, right]
  · rw [Finset.prod_union dis]
    exact congrArg₂ _ (Finset.prod_congr rfl (fun i hi => by rw [left i hi]))
      (Finset.prod_congr rfl (fun i hi => by rw [right i hi]))

lemma insert (h : Box I d v) (k : Box {i} e w) (hi : i ∉ I) :
    Box (insert i I) (d ∩ e) (v * w) := by
  simpa only [Finset.union_singleton] using h.union k (by simpa)

lemma extend (h : Box I d v) (z : 0 ∈ I) :
    Box Finset.univ d v := by
  have k : Box Iᶜ (univ : Set (Coord g n)) 1 := by
    refine ⟨_, fun i _ => Slice.full_ok n i, ?_, ?_⟩
    · simp only [Slice.full_mem, implies_true, ofPred_true]
    · refine (Finset.prod_eq_one (fun i hi => Slice.full_amount n ?_)).symm
      exact fun eq => (Finset.mem_compl.mp hi) (eq ▸ z)
  simpa using h.union k disjoint_compl_right

lemma rect (h : Box I d v) (z : 0 ∈ I) :
    ∃ b : Rect g, b.Ok n ∧ d = b.event ∧ v = b.vol := by
  obtain ⟨s,ok,rfl,rfl⟩ := h.extend z
  simp only [Finset.mem_univ, true_implies] at ok ⊢
  refine ⟨⟨(s 0).x, fun i => (s i).u⟩, ⟨(ok 0).1 rfl, fun i => (ok i).2⟩, ?_, ?_⟩
  · ext
    simp [Slice.event, Rect.event, forall_and]
  · simp only [Rect.vol, Slice.amount, Finset.prod_mul_distrib]
    simp [transverse]

end Box

section
variable [RankLat L] {X : L} {W : Window L} {c : Set (Coord g n)}

lemma Atlas.Ok.len_box (h : A.Ok) (hx : A.Has l e X) (b : Box I e v)
    (z : 0 ∈ I) : len X = v := by
  obtain ⟨_,ok,eq,rfl⟩ := b.rect z
  exact h.event_len hx ok eq

lemma Chart.len_box (h : Chart A l W c) (hx : A.Has l e X) (b : Box I (c ∩ e) v)
    (z : 0 ∈ I) : OAI.NumberTheory.HeckeWeil.AR.len (W.view X) - OAI.NumberTheory.HeckeWeil.AR.len W.base = v := by
  obtain ⟨_,ok,eq,rfl⟩ := b.rect z
  exact h.len hx ok eq

lemma Descent.rank_box {Z W'} (h : Descent A l W Z W' c) (b : Box I c v)
    (z : 0 ∈ I) : W'.step.rank = v := by
  obtain ⟨_,ok,eq,rfl⟩ := b.rect z
  exact h.rank ok eq

end

/-- Axes in the first l places. -/
def early (g l : ℕ) : Finset (Axis g) :=
  Finset.univ.filter (·.val < l)

lemma mem_early {l : ℕ} : i ∈ early g l ↔ i.val < l := by simp [early]

lemma zero_mem_early (g) {l : ℕ} (pos : 0 < l) : 0 ∈ early g l := mem_early.mpr pos

lemma not_mem_early (i : Axis g) : i ∉ early g i.val := by simp [mem_early]

lemma early_zero (g) : early g 0 = ∅ := by ext; simp [mem_early]

lemma early_all (g) : early g (g+1) = Finset.univ := by
  ext a
  simp only [Finset.mem_univ, mem_early, iff_true]
  exact a.isLt

lemma early_succ (i : Axis g) :
    early g (i.val + 1) = insert i (early g i.val) := by
  ext
  simp only [Finset.mem_insert, mem_early, Fin.ext_iff]
  omega

namespace Box

lemma next (h : Box (early g i.val) d v) (k : Box {i} e w) :
    Box (early g (i.val+1)) (d ∩ e) (v * w) := by
  rw [early_succ]
  exact h.insert k (not_mem_early i)

lemma next_shape (h : Box (early g i.val) d v) {s : Shape n i} (hs : s.Ok) :
    Box (early g (i.val+1)) (d ∩ s.event) (v * s.amount) :=
  h.next (shape hs)

end Box
end OAI.NumberTheory.BSD.RADCOM.Find.Search
