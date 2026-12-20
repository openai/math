module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Step
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Statement

/-! Window geometry.

We work with actual endpoints in the full lattice.
A *window* on an interval (step) determines how cuts of interest
are viewed within that step. Intersect the cut with the *carrier* first,
then join with the lower endpoint. In general this yields less than the grade;
a cut is *direct* if we have equality. We will use the view for the event rule
(all the way down a history), and directness for the levels of targets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR Set

structure Window (L : Type*) where
  base : L
  cap : L

namespace Window

variable {L : Type 1} [RankLat L] (W : Window L)

def roof : L := W.base ⊔ W.cap

def view (Y : L) : L := W.base ⊔ (W.cap ⊓ Y)

def step : Step L := ⟨W.base, W.roof⟩

def Direct (Y : L) : Prop := W.step.grade Y = W.view Y

def root : Window L := ⟨⊥, ⊤⟩

/-- A new window: include the extra cut E, then view through H over L₀.
Note L₀ needn't be contained in H. -/
def zoom (E L₀ H : L) : Window L :=
  ⟨E ⊔ W.view L₀, W.cap ⊓ H⟩

lemma valid : W.step.Valid := le_sup_left
lemma le_roof : W.base ≤ W.roof := W.valid
lemma cap_le : W.cap ≤ W.roof := le_sup_right
lemma le_view (Y) : W.base ≤ W.view Y := le_sup_left
lemma view_le (Y) : W.view Y ≤ W.roof := sup_le_sup_left inf_le_left _

lemma view_mono : Monotone W.view :=
  fun _ _ h => sup_le_sup le_rfl (inf_le_inf le_rfl h)

lemma view_le_grade (Y) : W.view Y ≤ W.step.grade Y :=
  sup_le_sup le_rfl (inf_le_inf W.cap_le le_rfl)

lemma view_bot : W.view ⊥ = W.base := by simp [view]
lemma view_cap : W.view W.cap = W.roof := by simp [view, roof]

lemma root_roof : (root : Window L).roof = ⊤ := by simp [roof, root]
lemma root_step : (root : Window L).step = Step.full := by rw [step, root_roof]; rfl
lemma root_view (Y : L) : root.view Y = Y := by simp [view, root]
lemma root_direct (Y : L) : root.Direct Y := by rw [Direct, root_step, Step.full_grade, root_view]

lemma zoom_base (E L₀ H) : (W.zoom E L₀ H).base = E ⊔ W.view L₀ := rfl

lemma zoom_roof (E L₀ H) :
    (W.zoom E L₀ H).roof = E ⊔ W.view L₀ ⊔ W.view H := by
  simp only [roof, zoom, view]; ac_rfl

lemma zoom_view (E L₀ H Y) :
    (W.zoom E L₀ H).view Y = E ⊔ W.view L₀ ⊔ W.view (H ⊓ Y) := by
  simp only [zoom, view, inf_assoc]; ac_rfl

lemma zoom_inside {E} (h : E ≤ W.roof) (L₀ H) :
    (W.zoom E L₀ H).step.Inside W.step := by
  refine ⟨(W.le_view L₀).trans le_sup_right, ?_⟩
  simpa only [step, zoom_roof] using sup_le (sup_le h (W.view_le L₀)) (W.view_le H)

/-- Room beside component z for extra cut E. Both are actually placed cuts. -/
structure Room (W : Window L) (E z : L) : Prop where
  roof : E ≤ W.roof
  meet : E ⊓ z = W.base

namespace Room
variable {W} {E z} (r : W.Room E z)
include r

lemma base : W.base ≤ E := r.meet ▸ inf_le_left

lemma inf {x : L} (b : W.base ≤ x) (h : x ≤ z) : E ⊓ x = W.base :=
  le_antisymm ((inf_le_inf le_rfl h).trans_eq r.meet) (le_inf r.base b)

lemma len {x : L} (b : W.base ≤ x) (h : x ≤ z) :
    len (E ⊔ x) = len E + len x - len W.base := by
  have t := len_val E x
  rw [r.inf b h] at t
  linarith

lemma inf_sup {x y : L} (b : W.base ≤ y) (h : x ≤ z) (k : y ≤ z) :
    x ⊓ (E ⊔ y) = x ⊓ y := by
  have eq : z ⊓ (E ⊔ y) = y := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ k, r.meet, sup_eq_left.mpr b]
  conv => rhs; rw [← eq]
  rw [← inf_assoc, inf_eq_left.mpr h]

lemma slide {x y : L} (b : W.base ≤ y) (h : x ≤ z) (k : y ≤ z) :
    (E ⊔ x) ⊓ (E ⊔ y) = E ⊔ (x ⊓ y) := by
  rw [sup_inf_assoc_of_le _ le_sup_left, r.inf_sup b h k]

lemma gap_sup {x y : L} (a : W.base ≤ x) (b : W.base ≤ y) (h : x ≤ z) (k : y ≤ z) :
    gap (E ⊔ x) (E ⊔ y) = gap x y := by
  rw [gap_eq, r.slide b h k, r.len a h, r.len (le_inf a b) (inf_le_left.trans h), gap_eq]
  ring

lemma low {Y} (d : W.Direct Y) (h : W.view Y ≤ z)
    {s : Step L} (v : s.Valid) (lo : W.base ≤ s.lo) (hi : s.hi ≤ E) :
    s.grade Y = s.lo := by
  rw [← v.grade_comp (t := W.step) ⟨lo, hi.trans r.roof⟩ Y, d]
  exact sup_eq_left.mpr ((inf_le_inf hi h).trans (r.meet.trans_le lo))

end Room

end Window

variable {g n : ℕ} {L : Type 1} [RankLat L]

/-- The event rule in a window, after restricting to a cell. -/
structure Chart (A : Atlas g n L) (l : Labs g n) (W : Window L)
    (c : Set (Coord g n)) : Prop where
  atlas : A.Ok
  mono {e f X Y} : A.Has l e X → A.Has l f Y → c ∩ e ⊆ f → W.view X ≤ W.view Y
  inf {e f X Y} : A.Has l e X → A.Has l f Y → W.view (X ⊓ Y) = W.view X ⊓ W.view Y
  sup {e f X Y} : A.Has l e X → A.Has l f Y → W.view (X ⊔ Y) = W.view X ⊔ W.view Y
  rect {e f X Y} : A.Has l e X → A.Has l f Y →
    ∀ {b : Rect g}, b.Ok n → ((c ∩ e) \ f = b.event) → gap (W.view X) (W.view Y) = b.vol

/-- Cell fills the window. May not hold at the root. -/
def Full (A : Atlas g n L) (l : Labs g n) (W : Window L) (c : Set (Coord g n)) : Prop :=
  ∀ {e X}, A.Has l e X → c ⊆ e → W.view X = W.roof

variable {A : Atlas g n L} {l : Labs g n} {W : Window L} {c : Set (Coord g n)}

lemma root_chart (h : A.Ok) : Chart A l .root univ := by
  constructor
  · exact h
  · intro _ _ _ _ hx hy
    simpa only [univ_inter, Window.root_view] using h.mono hx hy
  · intros; simp only [Window.root_view]
  · intros; simp only [Window.root_view]
  · intro _ _ _ _ hx hy b ok eq
    rw [univ_inter] at eq
    simpa only [Window.root_view] using h.rect hx hy b ok eq

lemma Chart.len {e X} (h : Chart A l W c) (hx : A.Has l e X)
    {b : Rect g} (ok : b.Ok n) (eq : c ∩ e = b.event) :
    len (W.view X) - len W.base = b.vol := by
  have t := h.rect hx (h.atlas.bot l) ok (by simpa)
  rw [W.view_bot, gap_eq, inf_eq_right.mpr (W.le_view X)] at t
  exact t

lemma Chart.view_empty {e X} (h : Chart A l W c) (hx : A.Has l e X)
    (none : ∀ x ∈ c, x ∉ e) :
    W.view X = W.base := by
  apply (W.le_view _).antisymm'
  rw [← W.view_bot]
  exact h.mono hx (h.atlas.bot l) (fun x p => none x p.1 p.2)

lemma Full.high {e X} (h : Full A l W c) (hx : A.Has l e X) (inc : c ⊆ e) :
    W.step.grade X = W.roof :=
  (W.valid.grade_hi X).antisymm ((h hx inc).ge.trans (W.view_le_grade X))

lemma Chart.direct_clean (h : Chart A l W c)
    {e f X Y} (hx : A.Has l e X) (hy : A.Has l f Y)
    (dx : W.Direct X) (dy : W.Direct Y) :
    W.step.Clean X Y := by
  apply (le_inf (W.step.grade_mono inf_le_left) (W.step.grade_mono inf_le_right)).antisymm
  rw [dx, dy, ← h.inf hx hy]
  exact W.view_le_grade _

/-- Consequences of zooming within component z. -/
structure Descent (A : Atlas g n L) (l : Labs g n) (W : Window L) (z : L)
    (W' : Window L) (c' : Set (Coord g n)) : Prop where
  chart : Chart A l W' c'
  full : Full A l W' c'
  rank {b : Rect g} : b.Ok n → c' = b.event → W'.step.rank = b.vol
  direct {e X} : A.Has l e X → W.Direct X → W.view X ≤ z → W'.Direct X

namespace Chart

variable {E z L₀ H : L} {d u c' : Set (Coord g n)}
  (h : Chart A l W c) (r : W.Room E z)
  (dHas : A.Has l d L₀) (uHas : A.Has l u H)
  (db : W.view L₀ ≤ z) (ub : W.view H ≤ z)
  (eq : c' = (c ∩ u) \ d)

include h dHas uHas

lemma drop {e X} (hx : A.Has l e X) :
    (W.zoom E L₀ H).view X = E ⊔ W.view (L₀ ⊔ (H ⊓ X)) := by
  rw [Window.zoom_view, sup_assoc, h.sup dHas (h.atlas.inf uHas hx)]

lemma roof :
    (W.zoom E L₀ H).roof = E ⊔ W.view (L₀ ⊔ H) := by
  rw [Window.zoom_roof, sup_assoc, h.sup dHas uHas]

include r db ub eq

lemma zoom :
    Descent A l W z (W.zoom E L₀ H) c' := by
  subst c'
  have both := h.atlas.sup dHas uHas
  have bound : W.view (L₀ ⊔ H) ≤ z := by rw [h.sup dHas uHas]; exact sup_le db ub
  have low X : W.view (L₀ ⊔ (H ⊓ X)) ≤ z :=
    (W.view_mono (sup_le_sup le_rfl inf_le_left)).trans bound
  have restrict {e X} (hx : A.Has l e X) := h.atlas.sup dHas (h.atlas.inf uHas hx)
  have respect {e f X Y} (hx : A.Has l e X) (hy : A.Has l f Y) (same : e = f) : W.view X = W.view Y := by
    subst f
    exact le_antisymm (h.mono hx hy inter_subset_right) (h.mono hy hx inter_subset_right)
  refine ⟨⟨h.atlas, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro e f X Y hx hy inc
    rw [h.drop dHas uHas hx, h.drop dHas uHas hy]
    exact sup_le_sup le_rfl (h.mono (restrict hx) (restrict hy) (by intro x; have := @inc x; clear *- this; grind))
  · intro e f X Y hx hy
    rw [h.drop dHas uHas hx, h.drop dHas uHas hy, h.drop dHas uHas (h.atlas.inf hx hy),
      r.slide (W.le_view _) (low _) (low _), ← h.inf (restrict hx) (restrict hy)]
    exact congrArg (E ⊔ ·) (respect (restrict (h.atlas.inf hx hy))
      (h.atlas.inf (restrict hx) (restrict hy)) (by clear *-; grind))
  · intro e f X Y hx hy
    rw [h.drop dHas uHas hx, h.drop dHas uHas hy, h.drop dHas uHas (h.atlas.sup hx hy),
      respect (restrict (h.atlas.sup hx hy)) (h.atlas.sup (restrict hx) (restrict hy)) (by clear *-; grind),
      h.sup (restrict hx) (restrict hy)]
    ac_rfl
  · intro e f X Y hx hy b ok cell
    rw [h.drop dHas uHas hx, h.drop dHas uHas hy,
      r.gap_sup (W.le_view _) (W.le_view _) (low _) (low _)]
    refine h.rect (restrict hx) (restrict hy) ok (Eq.trans ?_ cell)
    clear *-; grind
  · intro e X hx inc
    rw [h.roof dHas uHas, h.drop dHas uHas hx]
    refine congrArg (E ⊔ ·) (le_antisymm (W.view_mono (sup_le_sup le_rfl inf_le_left))
      (h.mono both (restrict hx) ?_))
    intro x
    have := @inc x; clear *- this; grind
  · intro b ok cell
    have v : W.view L₀ ≤ W.view (L₀ ⊔ H) := W.view_mono le_sup_left
    simp only [Step.rank, Step.diff, Window.step]
    rw [Window.zoom_base, h.roof dHas uHas,
      ← inf_eq_right.mpr (sup_le_sup_left v E), ← gap_eq,
      r.gap_sup (W.le_view _) (W.le_view _) bound db]
    exact h.rect both dHas ok (Eq.trans (by clear *-; grind) cell)
  · intro e X hx direct le
    unfold Window.Direct
    apply le_antisymm _ (Window.view_le_grade ..)
    rw [← (W.zoom E L₀ H).valid.grade_comp (W.zoom_inside r.roof _ _) X, direct]
    simp only [Step.grade, Window.step, Window.zoom_base, h.roof dHas uHas, h.drop dHas uHas hx]
    refine sup_le (sup_le_sup le_rfl (W.view_mono le_sup_left)) ?_
    rw [inf_comm, r.inf_sup (W.le_view _) le bound, ← h.inf hx both]
    exact le_sup_of_le_right (h.mono (h.atlas.inf hx both) (restrict hx) (by clear *-; grind))

end Chart

namespace Atlas.Ok
variable (h : A.Ok)
include h

lemma event_len {e X} (hx : A.Has l e X)
    {b : Rect g} (ok : b.Ok n) (eq : e = b.event) : len X = b.vol := by
  have r := h.rect hx (h.bot l) b ok (by simpa)
  simpa [gap_eq] using r

lemma sup_finset {ι : Type*} (s : Finset ι) (X : ι → L) (e : ι → Set (Coord g n))
    (hs : ∀ i ∈ s, A.Has l (e i) (X i)) :
    A.Has l (⋃ i ∈ s, e i) (s.sup X) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using h.bot l
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact h.sup (hs i (Finset.mem_insert_self ..))
      (ih (fun j hj => hs _ (Finset.mem_insert_of_mem hj)))

lemma cap_inf_finset {d C} (hc : A.Has l d C)
    {ι : Type*} (s : Finset ι) (X : ι → L) (e : ι → Set (Coord g n))
    (hs : ∀ i ∈ s, A.Has l (e i) (X i)) :
    A.Has l (d ∩ ⋂ i ∈ s, e i) (C ⊓ s.inf X) := by
  classical
  induction s using Finset.induction with
  | empty => simpa
  | insert i s _ ih =>
    rw [Finset.set_biInter_insert, Finset.inf_insert, inter_left_comm, inf_left_comm]
    exact h.inf (hs i (Finset.mem_insert_self ..))
      (ih (fun j hj => hs _ (Finset.mem_insert_of_mem hj)))

end Atlas.Ok
end OAI.NumberTheory.BSD.RADCOM.Find.Search
