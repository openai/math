module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Almost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Around

/-!
# Restriction to smaller batches
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : ℕ → Type}
variable {X : World P S} {A : System X}

variable {u : Gauge A} {x y : ℕ} {d e : Plan P S I} {z : A.ambient I}

namespace Space

omit [Lattice P] [PartialOrder S] [Turn S] in
theorem focused_around (hd : Focused d)
    (h : ∀ᶠ n in Scale.uf.f, ∀ i, Around {x,y} (d n i) (e n i)) :
    Focused e := by
  obtain ⟨a, ha⟩ := hd
  refine ⟨{x,y} ∪ a, ?_⟩
  filter_upwards [ha,h] with n ha h i
  exact (h i).symm.axes (by simp [Set.insert_subset_iff]) ((ha i).trans Finset.subset_union_right)

abbrev Compatible (s : Space P S) (x y : ℕ) (p q : Twist P S) : Prop :=
  Around {x,y} p q ∧ ∀ i ≠ x, s.bed.w p i = s.bed.w q i

variable {p q : Twist P S} {s : Space P S}

omit [Lattice P] in
theorem Compatible.symm (h : s.Compatible x y p q) : s.Compatible x y q p :=
  ⟨h.1.symm, fun i hi ↦ (h.2 i hi).symm⟩

theorem OK.align [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] (ok : s.OK) (h : Around {x,y} p q)
    (hp : s.High p) (hle : p ≤ q) :
    ∃ r, s.High r ∧ p ≤ r ∧ s.bed.w r ≤ s.bed.w q ∧
      s.Compatible y y p r ∧ s.Compatible x y r q := by
  have hw := ok.bed.w_mono hle
  obtain ⟨m, hm, eq⟩ := ok.fresh le_rfl (sub_nonneg.mpr (hw y))
  let r := p + mark y m
  have le : p ≤ r := le_add_of_nonneg_right (mark_nonneg.mpr hm.left)
  have par : Parallel y p r := by
    simpa [r] using (Parallel.cut (d := r) (x := y) (m := m))
  have ar := (par.symm.around (by simp : y ∈ ({x,y} : Set ℕ))).trans h
  have ey : s.bed.w r y = s.bed.w q y := by simp [r, Bed.w_add, eq]
  refine ⟨_, ok.high_mono hp hp.1.add_mark le, le, ?_,
    ⟨par.around (by simp), fun _ ↦ par.width⟩, ar, ?_⟩
  · intro i
    by_cases hi : i = y
    · subst i; exact ey.le
    exact (par.width hi).ge.trans (hw i)
  intro i hi
  by_cases hy : i = y
  · subst i; exact ey
  exact ar.width (by simp [hi, hy])

end Space

namespace Gauge.Closed

variable (hu : u.Closed)
include hu
variable (ok : A.OK)
include ok
variable [IsOrderedAddMonoid P]

theorem across (hd : X.s.Good d) (he : X.s.Good e)
    (h : ∀ᶠ n in Scale.uf.f, ∀ i, X.s.Compatible x y (d n i) (e n i))
    (hz : z ∈ u.val d) (hw : z ∈ A.w e) :
    z ∈ u.val e := by
  obtain ⟨m, hm⟩ := choose_rows (he.high.mono fun n hn i ↦
    ok.space.fresh (abs_nonneg ((d n i).1 x - (e n i).1 x)) ((hn i).2 x))
  let C : Deck I I P := fun n i ↦ ⟨{m n i}, fun _ ↦ some i⟩
  refine hu.reads x y hd he (C := C) ?_ hz hw ?_
  · filter_upwards [h,hm] with n h hm i
    refine ⟨Space.critical_singleton (hm i).1.left (hm i).2, fun a ha ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.mp ha
    exact ⟨(h i).1, (h i).2, (hm i).1.symm⟩
  exact Eventually.of_forall fun _ _ _ _ ↦ by simp [Card.pick, C]

theorem across_iff (hd : X.s.Good d) (he : X.s.Good e)
    (h : ∀ᶠ n in Scale.uf.f, ∀ i, X.s.Compatible x y (d n i) (e n i))
    (hz : z ∈ A.w d) (hw : z ∈ A.w e) :
    z ∈ u.val d ↔ z ∈ u.val e :=
  ⟨fun h' ↦ hu.across ok hd he h h' hw,
    fun h' ↦ hu.across ok he hd (h.mono fun _ h i ↦ (h i).symm) h' hz⟩

variable [IsOrderedAddMonoid S]

theorem restrict_pair (hd : X.s.Good d) (he : X.s.Good e)
    (hle : ∀ᶠ n in Scale.uf.f, d n ≤ e n)
    (h : ∀ᶠ n in Scale.uf.f, ∀ i, Around {x,y} (d n i) (e n i))
    (hz : z ∈ A.w d) :
    z ∈ u.val d ↔ z ∈ u.val e := by
  obtain ⟨r, hr⟩ := choose_rows (((h.and hd.high).and hle).mono fun _ ⟨⟨h,hd⟩,le⟩ i ↦
    ok.space.align (h i) (hd i) (le i))
  have hp := hr.mono fun _ hr i ↦ (hr i).2.2.2.1
  have hq := hr.mono fun _ hr i ↦ (hr i).2.2.2.2
  have good : X.s.Good r := ok.space.good_narrow he
    (hr.mono fun _ hr i ↦ (hr i).1)
    (Space.focused_around hd.axes (hp.mono fun _ hp i ↦ (hp i).1))
    (hr.mono fun _ hr i ↦ (hr i).2.2.1)
  have hw := ok.batch_mono hd.high good.high (hr.mono fun _ hr i ↦ (hr i).2.1) hz
  exact (hu.across_iff ok hd good hp hz hw).trans
    (hu.across_iff ok good he hq hw (ok.batch_mono hd.high he.high hle hz))

end Gauge.Closed

namespace Restrict

abbrev Gates := Finset (ℕ × ℕ)
variable {a b : Gates}

omit [Lattice P] [PartialOrder S] [Turn S] in
def Same (a : Gates) (p q : Twist P S) : Prop :=
  (∀ i, (i,i) ∉ a → p.1 i = q.1 i) ∧
    ∀ r, (r.i,r.j) ∉ a → p.2 r = q.2 r

variable {s : Space P S} {p q : Twist P S}

theorem step (ok : s.OK) (hp : s.High p) (hq : s.High q) (hle : p ≤ q)
    (h : Same (insert (x,y) a) p q) :
    ∃ t, p ≤ t ∧ t ≤ q ∧ s.High t ∧ Around {x,y} p t ∧ Same a t q := by
  let t : Twist P S :=
    (p.1 + (q.1-p.1).filter (fun i ↦ (i,i) = (x,y)),
      p.2 + (q.2-p.2).filter (fun r ↦ (r.i,r.j) = (x,y)))
  have fst i : t.1 i = if (i,i) = (x,y) then q.1 i else p.1 i := by
    simp only [t, Finsupp.add_apply, Finsupp.filter_apply, Finsupp.sub_apply]
    split <;> simp
  have snd r : t.2 r = if (r.i,r.j) = (x,y) then q.2 r else p.2 r := by
    simp only [t, Finsupp.add_apply, Finsupp.filter_apply, Finsupp.sub_apply]
    split <;> simp
  have le : p ≤ t :=
    ⟨fun i ↦ by rw [fst]; split; exact hle.1 i; exact le_rfl,
      fun r ↦ by rw [snd]; split; exact hle.2 r; exact le_rfl⟩
  refine ⟨_, le,
    ⟨fun i ↦ by rw [fst]; split; exact le_rfl; exact hle.1 i,
      fun r ↦ by rw [snd]; split; exact le_rfl; exact hle.2 r⟩,
    ok.high_mono hp (fun r ↦ by rw [snd]; split; exact hq.1 _; exact hp.1 _) le,
    ⟨?_,?_⟩, ?_, ?_⟩
  · intro i hi
    rw [fst, ite_eq_right]
    rintro ⟨⟩
    exact hi (by simp)
  · intro r hr
    rw [snd, ite_eq_right]
    rintro ⟨⟩
    exact hr (by simp)
  · intro i hi
    rw [fst]
    split
    · rfl
    exact h.1 _ (Finset.mem_insert.not.mpr (not_or.mpr ⟨‹_›,hi⟩))
  intro r hr
  rw [snd]
  split
  · rfl
  exact h.2 _ (Finset.mem_insert.not.mpr (not_or.mpr ⟨‹_›,hr⟩))

omit [Lattice P] [PartialOrder S] [Turn S] in
theorem gates (hd : Space.Focused d) (he : Space.Focused e) :
    ∃ a, ∀ᶠ n in Scale.uf.f, ∀ i, Same a (d n i) (e n i) := by
  obtain ⟨c,hc⟩ := hd
  obtain ⟨b,hb⟩ := he
  refine ⟨(c ∪ b) ×ˢ (c ∪ b), ?_⟩
  filter_upwards [hc,hb] with n hc hb i
  have h := Twist.axes_subset.mp ((hc i).trans (Finset.subset_union_left (s₂ := b)))
  have g := Twist.axes_subset.mp ((hb i).trans (Finset.subset_union_right (s₁ := c)))
  refine ⟨fun i hi ↦ ?_, fun r hr ↦ ?_⟩
  · have hn := fun hm ↦ hi (Finset.mem_product.mpr ⟨hm,hm⟩)
    rw [h.1 i hn, g.1 i hn]
  have hn := Finset.mem_product.not.mp hr
  rw [h.2 r hn, g.2 r hn]

end Restrict

namespace Gauge.Closed

open Restrict

variable (hu : u.Closed)
include hu
variable (ok : A.OK)
include ok
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

theorem restrict_iff (hd : X.s.Good d) (he : X.s.Good e)
    (hle : ∀ᶠ n in Scale.uf.f, d n ≤ e n)
    (hz : z ∈ A.w d) :
    z ∈ u.val d ↔ z ∈ u.val e := by
  obtain ⟨a,h⟩ := gates hd.axes he.axes
  induction a using Finset.induction_on generalizing d with
  | empty =>
    apply hu.restrict_pair (x := 0) (y := 0) ok hd he hle _ hz
    exact h.mono fun _ h i ↦ ⟨fun _ _ ↦ (h i).1 _ (by simp), fun _ _ ↦ (h i).2 _ (by simp)⟩
  | @insert r a _ ih =>
    obtain ⟨x,y⟩ := r
    obtain ⟨t,ht⟩ := choose_rows ((((hd.high.and he.high).and hle).and h).mono
      fun _ ⟨⟨⟨p,q⟩,le⟩,h⟩ i ↦ Restrict.step ok.space (p i) (q i) (le i) (h i))
    have dt : ∀ᶠ n in Scale.uf.f, d n ≤ t n := ht.mono fun _ ht i ↦ (ht i).1
    have te : ∀ᶠ n in Scale.uf.f, t n ≤ e n := ht.mono fun _ ht i ↦ (ht i).2.1
    have ar := ht.mono fun _ ht i ↦ (ht i).2.2.2.1
    have good := ok.space.good_narrow he
      (ht.mono fun _ ht i ↦ (ht i).2.2.1) (Space.focused_around hd.axes ar)
      (te.mono fun _ te i ↦ ok.space.bed.w_mono (te i))
    exact (hu.restrict_pair ok hd good dt ar hz).trans
      (ih good te (ok.batch_mono hd.high good.high dt hz)
        (ht.mono fun _ ht i ↦ (ht i).2.2.2.2))

theorem restrict (hd : X.s.Good d) (he : X.s.Good e)
    (hle : ∀ᶠ n in Scale.uf.f, d n ≤ e n) :
    u.val d = A.w d ⊓ u.val e := by
  ext z
  exact ⟨fun hz ↦ ⟨hu.le hd hz, (hu.restrict_iff ok hd he hle (hu.le hd hz)).mp hz⟩,
    fun hz ↦ (hu.restrict_iff ok hd he hle hz.1).mpr hz.2⟩

end Gauge.Closed

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
