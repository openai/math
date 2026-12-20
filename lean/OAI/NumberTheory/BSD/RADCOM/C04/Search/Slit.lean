module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Face

/-!
Insertion of probes into windows, piece by piece indexed by suffix cells.
The piece uses only reserve (rear) cuts from later axes, which carry no
dependence on the probe label selection on those later axes.

Within the probe shape C, for each suffix tuple y use the event
"above cells' lower endpoints". This **stair** is visible using rear cuts.
Remove the higher stairs (in a linear extension order on tuples) and the overflow
part of the stair (some upper endpoint exceeded). We get the right cell event;
and a pair of global cuts to realize the difference. Crucially these can be used
in sequence (higher tuples first). The slit for y is just an appropriate zoom.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open OAI.NumberTheory.HeckeWeil.AR Set

variable {g n k : ℕ} {i : Axis g}

/-- Higher tuples for insertion. -/
def higher (y : Tail k i) : Finset (Tail k i) :=
  Finset.univ.filter (fun w => toLex y < toLex w)

lemma mem_higher {w y : Tail k i} : w ∈ higher y ↔ toLex y < toLex w := by simp [higher]

lemma higher_exists {w y : Tail k i} (hw : w ∈ higher y) : ∃ a, y a < w a := by
  obtain ⟨a,-,lt⟩ := mem_higher.mp hw
  exact ⟨a,lt⟩

namespace Layout

variable {L : Type 1}
  (p : Layout g n k L)

def aboveSet (a : Axis g) (t : ℕ) : Set (Coord g n) :=
  {c | (p.rule a).tick t < c.u a}

def stairSet (d : Set (Coord g n)) (y : Tail k i) : Set (Coord g n) :=
  d ∩ ⋂ a : Later i, p.aboveSet a (y a)

def overflowSet (y : Tail k i) : Set (Coord g n) :=
  ⋃ a : Later i, p.aboveSet a ((y a)+1)

def removeSet (d : Set (Coord g n)) (y : Tail k i) : Set (Coord g n) :=
  (p.stairSet d y ∩ p.overflowSet y) ∪ ⋃ w ∈ higher y, p.stairSet d w

variable [RankLat L] (z : Lab n (0 : Axis g))

def stair (C : L) (y : Tail k i) : L :=
  C ⊓ Finset.univ.inf (fun a : Later i => p.A.rear z a ((p.rule a).tick (y a)))

def overflow (y : Tail k i) : L :=
  Finset.univ.sup (fun a : Later i => p.A.rear z a ((p.rule a).tick ((y a)+1)))

def removeCut (C : L) (y : Tail k i) : L :=
  (p.stair z C y ⊓ p.overflow z y) ⊔ (higher y).sup (p.stair z C)

lemma stair_le (C : L) (y : Tail k i) : p.stair z C y ≤ C := inf_le_left

lemma remove_le (C : L) (y : Tail k i) : p.removeCut z C y ≤ C :=
  sup_le (inf_le_left.trans (p.stair_le ..)) (Finset.sup_le (fun _ _ => p.stair_le ..))

lemma higher_le (C : L) {w y : Tail k i} (lt : toLex y < toLex w) :
    p.stair z C w ≤ p.removeCut z C y :=
  le_sup_of_le_right (Finset.le_sup (mem_higher.mpr lt))

lemma remove_mono (C : L) {w y : Tail k i} (lt : toLex y < toLex w) :
    p.removeCut z C w ≤ p.removeCut z C y :=
  sup_le (inf_le_left.trans (p.higher_le z C lt))
    (Finset.sup_le (fun _ mem => p.higher_le z C (lt.trans (mem_higher.mp mem))))

def slit (W : Window L) (E P C : L) (y : Tail k i) : Window L :=
  W.zoom E (P ⊔ p.removeCut z C y) (p.stair z C y)

section

variable (W : Window L) (E P C : L)

lemma slit_base (y : Tail k i) : E ≤ (p.slit z W E P C y).base :=
  le_sup_left

lemma slit_floor (y : Tail k i) : E ⊔ W.view P ≤ (p.slit z W E P C y).base :=
  sup_le_sup le_rfl (W.view_mono le_sup_left)

lemma slit_roof {Z} (pad : P ≤ Z) (inc : C ≤ Z) (y : Tail k i) :
    (p.slit z W E P C y).roof ≤ E ⊔ W.view Z := by
  rw [slit, W.zoom_roof]
  exact sup_le
    (sup_le_sup le_rfl (W.view_mono (sup_le pad ((p.remove_le ..).trans inc))))
    (le_sup_of_le_right (W.view_mono ((p.stair_le ..).trans inc)))

lemma slit_before {w y : Tail k i} (lt : toLex y < toLex w) :
    (p.slit z W E P C w).roof ≤ (p.slit z W E P C y).base := by
  rw [slit, slit, W.zoom_base, W.zoom_roof]
  exact sup_le
    (sup_le_sup le_rfl (W.view_mono (sup_le_sup le_rfl (p.remove_mono z C lt))))
    (le_sup_of_le_right (W.view_mono ((p.higher_le z C lt).trans le_sup_right)))

lemma slit_apart {y w : Tail k i} (ne : y ≠ w) :
    (p.slit z W E P C y).step.Apart (p.slit z W E P C w).step :=
  Or.imp (p.slit_before z W E P C) (p.slit_before z W E P C)
    (lt_or_gt_of_ne (toLex.injective.ne ne.symm))

end

namespace Valid

variable {p} (h : p.Valid)
include h

lemma above (l : Labs g n) {a : Axis g} (ne : a ≠ 0) {t} (le : t ≤ k) :
    p.A.Has l (p.aboveSet a t) (p.A.rear (l 0) a ((p.rule a).tick t)) :=
  h.atlas.rear l ne (by simpa [bound, ne] using (h.ready a).tick_bound le)

variable {l : Labs g n} {d : Set (Coord g n)} {C : L}

lemma stair (cap : p.A.Has l d C) (y : Tail k i) :
    p.A.Has l (p.stairSet d y) (p.stair (l 0) C y) := by
  unfold stairSet Layout.stair
  simpa using h.atlas.cap_inf_finset cap Finset.univ _ _
    (fun a _ => h.above l (Later.ne_zero a) (y a).isLt.le)

lemma overflow (y : Tail k i) :
    p.A.Has l (p.overflowSet y) (p.overflow (l 0) y) := by
  unfold overflowSet Layout.overflow
  simpa using h.atlas.sup_finset Finset.univ _ _ (fun a _ =>
    h.above l (Later.ne_zero a) (y a).isLt)

lemma remove (cap : p.A.Has l d C) (y : Tail k i) :
    p.A.Has l (p.removeSet d y) (p.removeCut (l 0) C y) :=
  h.atlas.sup (h.atlas.inf (h.stair cap y) (h.overflow y))
    (h.atlas.sup_finset _ _ _ (fun w _ => h.stair cap w))

lemma difference (y : Tail k i) :
    p.stairSet d y \ p.removeSet d y = d ∩ p.rearCell y := by
  ext c
  constructor
  · rintro ⟨st,no⟩
    refine ⟨st.1, fun a => ⟨mem_iInter.mp st.2 a, ?_⟩⟩
    by_contra! over
    exact no (.inl ⟨st, mem_iUnion.mpr ⟨a,over⟩⟩)
  · rintro ⟨mem,rear⟩
    refine ⟨⟨mem, mem_iInter.mpr (fun a => (rear a).1)⟩, ?_⟩
    rintro (spill|high)
    · obtain ⟨a,over⟩ := mem_iUnion.mp spill.2
      exact (rear a).2.not_gt over
    · obtain ⟨w,m,st⟩ := mem_iUnion₂.mp high
      obtain ⟨a,lt⟩ := higher_exists m
      exact ((rear a).2.trans ((h.ready a).tick_mono lt)).not_gt (mem_iInter.mp st.2 a)

end Valid

structure Visit (r : Frame g n k) (i : Axis g) (x : Hist k i.val)
    (s : Shape n i) (y : Tail k i) (l : Labs g n) (Z : L) (W : Window L) : Prop where
  rank : W.step.rank = p.margin i * s.amount
  descend : Descent p.A l (p.win r x) ((p.win r x).view Z) W (p.region r i x s y)

variable {p} {r : Frame g n k} {x : Hist k i.val} {s : Shape n i}

lemma Setup.visit (h : p.Setup r)
    {l} (e : r.Agrees i.val l)
    {E Z} (room : (p.win r x).Room E ((p.win r x).view Z))
    (ok : s.Ok) (inc : p.A.put l s ≤ Z)
    {d P} (pad : p.A.Has l d P) (pz : P ≤ Z)
    (out : ∀ c ∈ s.event, c ∉ d) (y : Tail k i) :
    p.Visit r i x s y l Z (p.slit (l 0) (p.win r x) E P (p.A.put l s) y) := by
  have diff : p.region r i x s y =
      (p.cell r x ∩ p.stairSet s.event y) \ (d ∪ p.removeSet s.event y) := by
    ext c
    have iff := Set.ext_iff.mp (h.difference (d := s.event) y) c
    constructor
    · rintro ⟨⟨cell,shape⟩,rear⟩
      obtain ⟨st,no⟩ := iff.mpr ⟨shape,rear⟩
      exact ⟨⟨cell,st⟩, fun m => m.elim (out c shape) no⟩
    · rintro ⟨⟨cell,st⟩,no⟩
      obtain ⟨m,rear⟩ := iff.mp ⟨st,fun c => no (.inr c)⟩
      exact ⟨⟨cell,m⟩,rear⟩
  have cap := h.atlas.shape l ok
  have des := ((h.node i x).chart e).zoom room (h.atlas.sup pad (h.remove cap y))
    (h.stair cap y)
    ((p.win r x).view_mono (sup_le pz ((p.remove_le ..).trans inc)))
    ((p.win r x).view_mono ((p.stair_le ..).trans inc)) diff
  exact ⟨des.rank_box (h.region_box x ok y) (Finset.mem_univ _), des⟩

open OAI.NumberTheory.ShaFiniteness
variable [FlagTheory.{1}] {f : Target g n L}

lemma Visit.solid {y Z W}
    (v : p.Visit r i x s y r.lab Z W)
    (law : ShapeLaw p.A p.j f)
    (m : Fin (grids g n)) {a} (inc : ∀ t ∈ UnitBand, t ≤ a →
      p.region r i x s y ⊆ simplex p.j r.bin m t) :
    W.step.Solid (f r.lab r.bin m) a :=
  fun _ ht low => Full.high v.descend.full (law.level _ _ _ ht) (inc _ ht low)

lemma Visit.dark {y W}
    (v : p.Visit r i x s y r.lab (p.shield r i) W)
    (h : p.Setup r)
    (law : ShapeLaw p.A p.j f)
    (m : Fin (grids g n))
    (out : ∀ c ∈ p.region r i x s y, c.x ∉ (band n p.j r.bin m).set) :
    W.step.Dark (f r.lab r.bin m) := by
  intro t ht
  have level := law.level r.lab r.bin m ht
  rw [v.descend.direct level (h.direct law m ht i.isLt.le x)
    ((p.win r x).view_mono (h.protected_by r law i m ht))]
  exact v.descend.chart.view_empty level (fun c mem mc => out c mem mc.1)

lemma Setup.dark_pile (h : p.Setup r)
    (law : ShapeLaw p.A p.j f) (ts)
    (u : Step L) (valid : u.Valid)
    (lo : (p.win r x).base ≤ u.lo) (hi : u.hi ≤ p.pile r i x ts)
    (m) : u.Dark (f r.lab r.bin m) :=
  fun _ ht => (h.room i x ts).low (h.direct law m ht i.isLt.le x)
    ((p.win r x).view_mono (h.protected_by r law i m ht)) valid lo hi

end Layout

/-! ### Book and locality -/

lemma Frame.pos (r : Frame g n k) : 0 < k :=
  Nat.zero_lt_of_lt (r.block 0).isLt

namespace Layout

variable {L : Type 1} [RankLat L] (p : Layout g n k L) (r : Frame g n k)

/-- Probe slot for suffix y. Note this uses the queried label a, not the selected label. -/
def probe (i : Axis g) (q : Pos n k i) (a : Lab n i) (y : Tail k i) : Window L :=
  p.slit (r.withLab i a 0) (p.win r q.hist) (p.pile r i q.hist q.before) ⊥
    (p.A.onLabel r a (p.patch i q.hist q.token)) y

def marker (b : Fin n) : Window L :=
  p.slit (r.lab 0) (p.win r (.start g)) (p.baseline r 0 (.start g))
    (p.pad r 0 (Finset.Iio b)) (p.A.put r.lab ((p.rule 0).mark b)) (.first r.pos 0)

def sensor (i : Axis g) (q : Pos n k i) (a : Lab n i) : Sensor L Unit where
  Cell := Tail k i
  factor _ := ()
  slot y := (p.probe r i q a y).step
  wt y := faceCredit i q.hist y

def book : Book L g n k where
  central s x := (p.win s x).step
  info := p.intel
  probe := p.sensor
  marker s b := (p.marker s b).step

variable {r} {s : Frame g n k} {q : Pos n k i}

lemma probe_congr (e : r.Before s i.val) (same : ∀ t < q, r.extra i t = s.extra i t)
    (a y) : p.probe r i q a y = p.probe s i q a y := by
  have lab := e.withLab (rfl : a = a)
  unfold probe Atlas.onLabel
  rw [p.win_congr e, lab.1, lab.put, p.pile_congr e _ _ (fun t mem => same _ (Pos.mem_before.mp mem))]

lemma sensor_congr (e : r.Before s i.val) (same : ∀ t < q, r.extra i t = s.extra i t)
    (a) : p.sensor r i q a = p.sensor s i q a := by
  unfold sensor
  rw [funext (p.probe_congr e same a)]

lemma marker_congr (e : r.At s 0) (b) :
    p.marker r b = p.marker s b := by
  unfold marker
  rw [p.win_first, p.win_first,
    p.baseline_congr (i := 0) Frame.Before.zero e,
    e.lab, pad_congr rfl rfl e.pair_zero, e.pair_zero.put]

lemma book_local : p.book.Local where
  probe e same a := p.sensor_congr e same a
  marker e := funext fun b => congrArg Window.step (p.marker_congr e b)

variable (r)

lemma probe_apart (i q a) {y y'} (ne : y ≠ y') :
    (p.probe r i q a y).step.Apart (p.probe r i q a y').step :=
  p.slit_apart _ _ _ _ _ ne

lemma probe_base (i q a y) :
    p.pile r i q.hist q.before ≤ (p.probe r i q a y).base :=
  p.slit_base ..

/-- Extra probe below any pile including this token and previous ones of this node. -/
lemma probe_extra_roof (i : Axis g) (q : Pos n k i) (y) {ts} (sub : q.before ⊆ ts) (mem : q.token ∈ ts) :
    (p.probe r i q (r.extra i q) y).roof ≤ p.pile r i q.hist ts :=
  (p.slit_roof _ _ _ _ _ bot_le le_rfl y).trans
    (sup_le (p.pile_mono _ _ _ sub) (p.le_pile r i q.hist mem))

/-- Marker over its pad. -/
lemma marker_floor (b) :
    p.baseline r 0 (.start g) ⊔ (p.win r (.start g)).view (p.pad r 0 (Finset.Iio b))
      ≤ (p.marker r b).base :=
  p.slit_floor ..

lemma marker_roof (b) {s} (sub : Finset.Iio b ⊆ s) (mem : b ∈ s) :
    (p.marker r b).roof ≤
      p.baseline r 0 (.start g) ⊔ (p.win r (.start g)).view (p.pad r 0 s) :=
  p.slit_roof _ _ _ _ _ (p.pad_mono r 0 sub) (p.mark_pad r 0 mem) _

namespace Setup

variable {p r} (h : p.Setup r)
include h

lemma probe_yes (i : Axis g) (q : Pos n k i) (y) :
    p.Visit r i q.hist (p.patch i q.hist q.token) y r.lab (p.shield r i)
      (p.probe r i q (r.lab i) y) := by
  rw [probe, Atlas.onLabel_lab, Frame.withLab_lab]
  exact h.visit (r.agrees_lab _) (h.room i q.hist q.before)
    (h.patch_ok ..) ((h.patch_hub ..).trans (h.hub_shield ..))
    (h.atlas.bot _) bot_le (fun _ _ e => e) y

lemma probe_no (i : Axis g) (q : Pos n k i) (y) :
    p.Visit r i q.hist (p.patch i q.hist q.token) y (r.withLab i (r.extra i q))
      (p.token r i q.hist q.token) (p.probe r i q (r.extra i q) y) :=
  h.visit (r.agrees_with i (r.extra i q)) (h.room_token i q.hist q.not_before)
    (h.patch_ok ..) le_rfl (h.atlas.bot _) bot_le (fun _ _ e => e) y

lemma visit_marker (b) :
    p.Visit r 0 (.start g) ((p.rule 0).mark b) (.first r.pos 0) r.lab
      (p.shield r 0) (p.marker r b) := by
  have inc := (p.mark_pad r 0 (Finset.mem_univ b)).trans (h.pad_shield ..)
  exact h.visit (r.agrees_lab _) (h.room 0 (.start g) (r.keep 0))
    ((h.ready 0).mark_ok b) inc (h.pad_has r 0 (Finset.Iio b))
    (h.pad_shield ..) (fun _ => (h.ready 0).not_padding rfl b) _

end Setup
end Layout
end OAI.NumberTheory.BSD.RADCOM.Find.Search
