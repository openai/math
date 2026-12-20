module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Plan

/-!
Pane invariant and independence.

At each depth of a history there is a window with charts: the cell is the product
of earlier-axis cells. After a first axis the carrier cut corresponds (in each
chart's placement of labels) to a box, the "shadow".

This invariant ensures that distinct labels on the next axis are independent
within the window: given shapes with sum of amounts ≤ 1, each at a different label,
the cuts viewed in the window are independent over its base. On a positive axis
the key is, after enlarging to sum exactly 1, to fill first the carrier then the window.

All finite independence here is plain len-additivity relative to a base.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open OAI.NumberTheory.HeckeWeil.AR

section

variable {L : Type*} [RankLat L] {ι κ : Type*}

def stack (x : L) (P : ι → L) (s : Finset ι) : L :=
  x ⊔ s.sup P

lemma stack_empty (x : L) (P : ι → L) : stack x P ∅ = x := by simp [stack]

lemma stack_insert [DecidableEq ι] (x : L) (P : ι → L) (i) (s) :
    stack x P (insert i s) = stack x P s ⊔ P i := by
  rw [stack, Finset.sup_insert, sup_comm (P i), ← sup_assoc]
  rfl

lemma stack_univ [Fintype ι] (x : L) (P : ι → L) :
    stack x P Finset.univ = x ⊔ ⨆ i, P i := by simp [stack, Finset.sup_eq_iSup]

variable {x y : L} {P Q : ι → L} {s t : Finset ι}

lemma stack_mono (sub : s ⊆ t) : stack x P s ≤ stack x P t :=
  sup_le_sup le_rfl (Finset.sup_mono sub)

lemma stack_congr (e : x = y) (f : ∀ i ∈ s, P i = Q i) :
    stack x P s = stack y Q s := congrArg₂ _ e (Finset.sup_congr rfl f)

lemma stack_le (base : x ≤ y) (h : ∀ i ∈ s, P i ≤ y) : stack x P s ≤ y :=
  sup_le base (Finset.sup_le h)

lemma le_stack {i} (m : i ∈ s) : P i ≤ stack x P s :=
  le_sup_of_le_right (Finset.le_sup m)

lemma stack_map (x : L) (P : ι → L) {Q : κ → L} (f : ι ↪ κ)
    (eq : ∀ i, Q (f i) = P i) (s) :
    stack x Q (s.map f) = stack x P s := by
  simp [stack, Finset.sup_map, show Q ∘ f = P from funext eq]

lemma len_stack_le (h : ∀ i, x ≤ P i) (s : Finset ι) :
    len (stack x P s) - len x ≤ ∑ i ∈ s, (len (P i) - len x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [stack_empty]
  | insert i s m ih =>
    rw [stack_insert, Finset.sum_insert m]
    have le : x ≤ stack x P s ⊓ P i := le_inf le_sup_left (h i)
    linarith only [ih, len_mono le, len_val (stack x P s) (P i)]

structure Free (x : L) (P : ι → L) : Prop where
  le (i) : x ≤ P i
  meet {s : Finset ι} {i} : i ∉ s → stack x P s ⊓ P i = x

namespace Free

lemma of_rank [Fintype ι] (h : ∀ i, x ≤ P i)
    (full : len (stack x P Finset.univ) - len x = ∑ i, (len (P i) - len x)) :
    Free x P := by
  classical
  refine ⟨h, ?_⟩
  intro s i hi
  symm
  refine eq_of_len (le_inf le_sup_left (h i)) ?_
  have sub : s ⊆ Finset.univ.erase i :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _,hi⟩
  refine le_trans (len_mono (inf_le_inf (stack_mono sub) le_rfl)) ?_
  rw [← Finset.insert_erase (Finset.mem_univ i), stack_insert,
    Finset.sum_insert (Finset.notMem_erase _ _)] at full
  linarith only [full, len_stack_le h (Finset.univ.erase i),
    len_val (stack x P (Finset.univ.erase i)) (P i)]

lemma rank (f : Free x P) (s) :
    len (stack x P s) - len x = ∑ i ∈ s, (len (P i) - len x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [stack_empty]
  | insert i s m ih =>
    rw [stack_insert, Finset.sum_insert m]
    have v := len_val (stack x P s) (P i)
    rw [f.meet m] at v
    linarith only [v, ih]

lemma bot_iff [Fintype ι] : Free ⊥ P ↔ len (⨆ i, P i) = ∑ i, len (P i) := by
  constructor
  · intro f; simpa [stack_univ] using f.rank Finset.univ
  · intro eq
    exact of_rank (fun _ => bot_le) (by simp [stack_univ, eq])

lemma shrink (f : Free x Q) (h : ∀ i, x ≤ P i) (k : ∀ i, P i ≤ Q i) : Free x P := by
  refine ⟨h, ?_⟩
  intro s i m
  have sub : stack x P s ≤ stack x Q s :=
    stack_le le_sup_left (fun i hi => (k i).trans (le_stack hi))
  exact ((inf_le_inf sub (k i)).trans_eq (f.meet m)).antisymm (le_inf le_sup_left (h i))

lemma restrict {Q : κ → L} (f : Free x Q) (e : ι ↪ κ) (eq : ∀ i, Q (e i) = P i) :
    Free x P := by
  refine ⟨fun i => (f.le _).trans_eq (eq i), ?_⟩
  intro s i m
  rw [← stack_map x P e eq, ← eq i]
  exact f.meet (by simpa)

/-- If it's free to include one more element, stacking never touches that element. -/
lemma apart {Q : Option ι → L} (f : Free x Q) (eq : ∀ i, Q (some i) = P i) (s) :
    stack x P s ⊓ Q none = x := by
  rw [← stack_map x P (Function.Embedding.some) eq]
  exact f.meet (by simp)

end Free
end

variable {g n k : ℕ} {L : Type 1}

namespace Atlas

/-- A shape on any label of this axis (earlier labels fixed). -/
def onLabel (A : Atlas g n L) (r : Frame g n k) {i : Axis g}
    (a : Lab n i) (s : Shape n i) : L :=
  A.put (r.withLab i a) s

variable (A : Atlas g n L) (r : Frame g n k) {i : Axis g}

lemma onLabel_lab (s : Shape n i) :
    A.onLabel r (r.lab i) s = A.put r.lab s := by rw [onLabel, r.withLab_lab]

lemma onLabel_zero (a) (s : Shape n (0 : Axis g)) :
    A.onLabel r a s = A.west a s.x s.top := by
  rw [onLabel, put, ite_eq_left rfl, r.withLab_self]

lemma onLabel_ne (hi : i ≠ 0) (a) (s : Shape n i) :
    A.onLabel r a s = A.front (r.lab 0) i a s.top := by
  rw [onLabel, put, ite_eq_right hi, r.withLab_self, r.withLab_zero hi]

lemma Ok.onLabel [RankLat L] {A : Atlas g n L} (h : A.Ok)
    (r : Frame g n k) (a) {s : Shape n i} (ok : s.Ok) :
    A.Has (r.withLab i a) s.event (A.onLabel r a s) :=
  h.shape _ ok

end Atlas

variable [RankLat L]

/-- Pane invariant. -/
structure Pane (A : Atlas g n L) (r : Frame g n k) (l : ℕ)
    (W : Window L) (c : Set (Coord g n)) (ρ : ℝ) : Prop where
  start : l = 0 → W = .root
  box : Box (early g l) c ρ
  rank : W.step.rank = ρ
  chart {m} : r.Agrees l m → Chart A m W c
  full : 0 < l → ∀ {m}, r.Agrees l m → Full A m W c
  shadow : 0 < l → ∃ d v, Box (early g l) d v ∧ ∀ {m}, r.Agrees l m → A.Has m d W.cap

namespace Pane

variable {A : Atlas g n L} {r : Frame g n k}
  {W : Window L} {c : Set (Coord g n)} {ρ : ℝ}

lemma root (ok : A.Ok) (one : total L = 1) :
    Pane A r 0 .root Set.univ 1 := by
  refine ⟨fun _ => rfl, early_zero g ▸ Box.empty, ?_, fun _ => root_chart ok,
    fun pos => False.elim ((lt_irrefl _) pos), by simp⟩
  simpa [Window.root_step, Step.rank, Step.diff, Step.full] using one

lemma atlas {l} (h : Pane A r l W c ρ) : A.Ok :=
  (h.chart (r.agrees_lab l)).atlas

variable {i : Axis g}

/-- View length of an individual shape, independent of earlier and current labels. -/
lemma view_len (h : Pane A r i.val W c ρ) {m} (e : r.Agrees i.val m)
    {s : Shape n i} (ok : s.Ok) :
    len (W.view (A.put m s)) - len W.base = ρ * s.amount :=
  (h.chart e).len_box (h.atlas.shape _ ok) (h.box.next_shape ok)
    (zero_mem_early g (Nat.zero_lt_succ _))

lemma view_len_label (h : Pane A r i.val W c ρ) (a) {s : Shape n i} (ok : s.Ok) :
    len (W.view (A.onLabel r a s)) - len W.base = ρ * s.amount :=
  h.view_len (r.agrees_with i a) ok

lemma free_zero (h : Pane A r 0 W c ρ)
    (s : Lab n (0 : Axis g) → Shape n (0 : Axis g)) (ok : ∀ a, (s a).Ok)
    (small : ∑ a, (s a).amount ≤ 1) :
    Free W.base (fun a => W.view (A.onLabel r a (s a))) := by
  rw [h.start rfl]
  simp only [Window.root_view, A.onLabel_zero]
  refine Free.bot_iff.mpr (h.atlas.west_free (fun a => (s a).x) (fun a => (s a).top)
    (fun a => (ok a).1 rfl) (fun a => (ok a).height_zero) ?_)
  simpa only [Shape.amount_zero] using small

/-- Fill the carrier on a positive axis. -/
lemma fill (h : Pane A r i.val W c ρ) (hi : i ≠ 0)
    (s : Lab n i → Shape n i) (ok : ∀ a, (s a).Ok)
    (all : ∑ a, (s a).amount = 1) :
    (⨆ a, W.cap ⊓ A.onLabel r a (s a)) = W.cap := by
  have free : Free ⊥ (fun a => A.onLabel r a (s a)) := by
    simp_rw [A.onLabel_ne _ hi]
    exact Free.bot_iff.mpr (h.atlas.front_free _ hi (fun a => (s a).top)
      (fun a => (ok a).height hi) (by simpa only [Shape.amount_ne _ hi] using all))
  have restricted : Free ⊥ (fun a => W.cap ⊓ A.onLabel r a (s a)) :=
    free.shrink (fun _ => bot_le) (fun _ => inf_le_right)
  have pos := Fin.pos_of_ne_zero hi
  obtain ⟨d,v,b,cap⟩ := h.shadow pos
  have each (a) : len (W.cap ⊓ A.onLabel r a (s a)) = v * (s a).amount :=
    h.atlas.len_box (h.atlas.inf (cap (r.agrees_with i a)) (h.atlas.onLabel r a (ok a)))
      (b.next_shape (ok a)) (zero_mem_early _ (Nat.zero_lt_succ _))
  refine eq_of_len_eq (iSup_le fun _ => inf_le_left) ?_
  simp only [Free.bot_iff.mp restricted, each, ← Finset.mul_sum, all, mul_one]
  exact (h.atlas.len_box (cap (r.agrees_lab _)) b (zero_mem_early _ pos)).symm

lemma free_full (h : Pane A r i.val W c ρ) (hi : i ≠ 0)
    (s : Lab n i → Shape n i) (ok : ∀ a, (s a).Ok)
    (all : ∑ a, (s a).amount = 1) :
    Free W.base (fun a => W.view (A.onLabel r a (s a))) := by
  have high : stack W.base (fun a => W.view (A.onLabel r a (s a))) Finset.univ = W.roof := by
    refine (stack_le W.le_roof (fun _ _ => W.view_le _)).antisymm
      (sup_le le_sup_left ((h.fill hi s ok all).ge.trans (iSup_le fun a => ?_)))
    exact le_sup_right.trans
      (le_stack (P := fun a => W.view (A.onLabel r a (s a))) (Finset.mem_univ a))
  apply Free.of_rank (fun _ => W.le_view _)
  rw [high]
  simp only [h.view_len_label _ (ok _), ← Finset.mul_sum, all, mul_one]
  exact h.rank

lemma enlarge (hi : i ≠ 0)
    (s : Lab n i → Shape n i) (ok : ∀ a, (s a).Ok)
    (small : ∑ a, (s a).amount ≤ 1) :
    ∃ t : Lab n i → Shape n i, (∀ a, (t a).Ok) ∧ ∑ a, (t a).amount = 1 ∧
      ∀ a, (s a).event ⊆ (t a).event := by
  let z : Lab n i := ⟨0, cnt_pos ..⟩
  have le : ∑ a, (s a).top ≤ 1 := by
    simpa only [Shape.amount_ne _ hi] using small
  let lift (a) := if a = z then 1 - ∑ a, (s a).top else 0
  have nn (a) : 0 ≤ lift a := by unfold lift; split <;> linarith only [le]
  let t (a) : Shape n i := ⟨(s a).x, (s a).top + lift a⟩
  have sum : ∑ a, (t a).top = 1 := by simp [t, lift, Finset.sum_add_distrib]
  have pos (a) : 0 ≤ (t a).top := add_nonneg (ok a).2.1 (nn a)
  refine ⟨t, fun a => ⟨(ok a).1, pos a, ?_⟩, ?_,
    fun a => Shape.subset (fun _ => Set.Subset.rfl) (le_add_of_nonneg_right (nn a))⟩
  · rw [bound, ite_eq_right hi, ← sum]
    exact Finset.single_le_sum (fun a _ => pos a) (Finset.mem_univ _)
  · simpa only [Shape.amount_ne _ hi]

lemma free (h : Pane A r i.val W c ρ)
    (s : Lab n i → Shape n i) (ok : ∀ a, (s a).Ok)
    (small : ∑ a, (s a).amount ≤ 1) :
    Free W.base (fun a => W.view (A.onLabel r a (s a))) := by
  by_cases hi : i = 0
  · subst i
    exact h.free_zero s ok small
  · obtain ⟨t,valid,all,inc⟩ := enlarge hi s ok small
    exact (h.free_full hi t valid all).shrink (fun _ => W.le_view _)
      (fun a => W.view_mono (h.atlas.put_mono (r.withLab i a) (ok a) (valid a) (inc a)))

lemma free_labels {ι : Type*} [Fintype ι] (h : Pane A r i.val W c ρ)
    (f : ι → Lab n i) (inj : Function.Injective f) (s : ι → Shape n i)
    (ok : ∀ a, (s a).Ok) (small : ∑ a, (s a).amount ≤ 1) :
    Free W.base (fun a => W.view (A.onLabel r (f a) (s a))) := by
  let t := Function.extend f s (fun _ => .empty)
  have eq (a) : t (f a) = s a := inj.extend_apply ..
  have empty (b) (hb : b ∉ Set.range f) : t b = .empty := Function.extend_apply' _ _ _ hb
  have valid (b) : (t b).Ok := by
    by_cases hb : b ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hb
      rw [eq]
      exact ok a
    · rw [empty b hb]
      exact Shape.empty_ok
  have sum : ∑ a, (s a).amount = ∑ b, (t b).amount :=
    Fintype.sum_of_injective f inj _ _ (fun b hb => by rw [empty b hb, Shape.empty_amount])
      (fun a => by rw [eq])
  exact (h.free t valid (sum.ge.trans small)).restrict ⟨f,inj⟩
    (fun a => congrArg (fun x => W.view (A.onLabel r (f a) x)) (eq a))

end Pane
end OAI.NumberTheory.BSD.RADCOM.Find.Search
