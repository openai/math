import OAI.Geometry.Skein.CouponArray.Juxtaposition

/-!
Rescaling the height of collared diagrams stacks them along a vertical partition.
-/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical
open TangleCategory

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X} {p : P.X} {x : BoxCoordinates}

namespace DiagramData

def AgreesAt (v w : DiagramData) (x : BoxCoordinates) : Prop :=
  v.wire x = w.wire x ∧ ∀ g : Slot, x ∈ g.block → (g ∈ v.slots ↔ g ∈ w.slots)

lemma agreesAt_vertical {v : DiagramData} {c : DiskConfig} :
    v.AgreesAt (WiredDiagram.verticalDiagramData c) x ↔
      v.wire x = straight c.frame x ∧ SlotFamily.Clear v.slots x :=
  and_congr Iff.rfl ⟨fun e g h t => (e g t).mp h,
    fun e g t => ⟨fun h => e g h t, fun h => h.elim⟩⟩

def delta (v : DiagramData) : WireFrame := v.wire - straight v.bot.frame

lemma formula (v : DiagramData) : v.wire = straight v.bot.frame + v.delta :=
  (add_sub_cancel ..).symm

lemma ext_delta {v w : DiagramData} (l : v.bot = w.bot) (r : v.top = w.top)
    (d : v.delta = w.delta) (g : v.slots = w.slots) : v = w :=
  ext l r (by rw [v.formula, w.formula, l, d]) g

lemma isRegularFamily_local (v : P.X → DiagramData)
    (bot : DiskConfig.IsFamily P s (fun p => (v p).bot))
    (top : DiskConfig.IsFamily P s (fun p => (v p).top))
    (g : SlotFamily P s (fun p => (v p).slots))
    (low : ∀ p ∈ s, ∀ x : BoxCoordinates, x.2 ≤ -1 →
      ∀ᶠ z in fiberNhds s (p, x), (v z.1).wire z.2 = straight (v z.1).bot.frame z.2)
    (high : ∀ p ∈ s, ∀ x : BoxCoordinates, 1 ≤ x.2 →
      ∀ᶠ z in fiberNhds s (p, x), (v z.1).wire z.2 = straight (v z.1).top.frame z.2)
    (e : ∀ p ∈ s, ∀ x, ∃ w, IsRegularFamily P s w ∧
      ∀ᶠ z in fiberNhds s (p, x), (v z.1).AgreesAt (w z.1) z.2) :
    IsRegularFamily P s v := by
  refine ⟨bot, top, g, ?_, ?_, low, high⟩
  · intro p hp x
    obtain ⟨w, h, E⟩ := e p hp x
    exact (h.regularAt _ hp x).copy hp (E.mono fun _ e => e.1) (E.mono fun _ e => e.2)
  · intro p hp x hx
    obtain ⟨w, h, E⟩ := e p hp x
    exact (E.and (h.side _ hp x hx)).mono fun _ t => t.1.1.trans t.2

end DiagramData

def heightPlacement (d : LittleDisk ℝ) : BoxPlacement := ⟨1, d⟩

namespace heightPlacement

lemma one : heightPlacement 1 = 1 := rfl

lemma mul (d e : LittleDisk ℝ) : heightPlacement (d*e) = heightPlacement d * heightPlacement e :=
  (congrArg (fun t => BoxPlacement.mk t (d*e)) (one_mul (1 : LittleDisk Plane))).symm

lemma join (b : LittleDisk Plane) (d : LittleDisk ℝ) :
    diskPlacement b * heightPlacement d = ⟨b, d⟩ :=
  congrArg₂ BoxPlacement.mk (mul_one b) (one_mul d)

lemma isSmoothFamily {d : P.X → LittleDisk ℝ} (m : Homothety.SmoothFamilyAt P
      (fun q => (d q).toHomothety) s p) :
    ProductScale.IsSmoothFamily P (fun q => (heightPlacement (d q)).productScale) s p :=
  ⟨Homothety.smoothFamilyAt_const _, m⟩

variable (d : LittleDisk ℝ)

lemma fst (x : BoxCoordinates) :
    ((heightPlacement d).productScale⁻¹.f x).1 = x.1 := by
  change (1 : Homothety Plane)⁻¹.f _ = _
  rw [inv_one, Homothety.one_f]

lemma push_straight (w : DiskFrame) :
    (heightPlacement d).productScale.push (straight w) = straight w := by
  rw [ProductScale.push_straight, show (heightPlacement d).productScale.horizontal = 1 from rfl,
      pushMark_one]

end heightPlacement

lemma Slot.height_put (g : Slot) (a : BoxPlacement) (hx : x ∈ (g.put a).block) :
    x.2 ∈ Ioo a.strip.lo a.strip.hi := by
  have m := g.box.safe_mem g.safe ((Slot.block_put ..).mp hx)
  exact ⟨not_le.mp ((a.strip.low _).not.mp m.1.not_ge),
         not_le.mp ((a.strip.high _).not.mp m.2.not_ge)⟩

namespace DiagramData

def rescaleHeight (d : LittleDisk ℝ) (w : DiagramData) : DiagramData :=
  ⟨w.bot, w.top, (heightPlacement d).productScale.push w.wire,
      Slot.put (heightPlacement d) '' w.slots⟩

lemma rescaleHeight_delta (d : LittleDisk ℝ) (w : DiagramData) :
    (rescaleHeight d w).delta = (heightPlacement d).productScale.push w.delta := by
  rw [delta, delta, map_sub, heightPlacement.push_straight]; rfl

lemma rescaleHeight_slot {d : LittleDisk ℝ} {w : DiagramData} {g : Slot}
    (hg : g ∈ (rescaleHeight d w).slots) (hx : x ∈ g.block) :
    x.2 ∈ Ioo d.lo d.hi := by
  obtain ⟨a, _, rfl⟩ := hg
  exact a.height_put _ hx

namespace IsRegularFamily

variable {d : P.X → LittleDisk ℝ} {w : P.X → DiagramData}
variable (h : IsRegularFamily P s w)
variable (m : ∀ p ∈ s, Homothety.SmoothFamilyAt P (fun q => (d q).toHomothety) s p)

include h m in
private lemma tip (hp : p ∈ s) (x : BoxCoordinates) (hx : x.2 ∉ Ioo (d p).lo (d p).hi)
    (c : P.X → DiskConfig)
    (a : ∀ᶠ z in fiberNhds s (p, (heightPlacement (d p)).productScale⁻¹.f x),
      (w z.1).wire z.2 = straight (c z.1).frame z.2) :
    ∀ᶠ z in fiberNhds s (p, x),
      (DiagramData.rescaleHeight (d z.1) (w z.1)).AgreesAt (WiredDiagram.verticalDiagramData
          (c z.1)) z.2 := by
  have par : SlotFamily P s (fun q => (DiagramData.rescaleHeight (d q) (w q)).slots) :=
    h.slotFamily.put _ (fun _ h => heightPlacement.isSmoothFamily (m _ h))
  filter_upwards [par.vanishesOutside hp (fun _ hg hx' => hx (rescaleHeight_slot hg hx')),

    (((heightPlacement.isSmoothFamily (m p hp)).inv hp).fiber hp x).tendsto_fiberNhds.eventually a]
  intro z e c
  refine agreesAt_vertical.mpr ⟨?_, e⟩
  rw [← heightPlacement.push_straight (d z.1)]
  exact (ProductScale.cancel _).mpr c

include h m

lemma rescaleHeight_low (hp : p ∈ s) (hx : x.2 ≤ (d p).lo) :
    ∀ᶠ z in fiberNhds s (p, x),
      (DiagramData.rescaleHeight (d z.1) (w z.1)).AgreesAt (WiredDiagram.verticalDiagramData
          (w z.1).bot) z.2 :=
  h.tip m hp x (fun a => hx.not_gt a.1) (fun z => (w z).bot)
    (h.low _ hp _ (((d p).low _).mpr hx))

lemma rescaleHeight_high (hp : p ∈ s) (hx : (d p).hi ≤ x.2) :
    ∀ᶠ z in fiberNhds s (p, x),
      (DiagramData.rescaleHeight (d z.1) (w z.1)).AgreesAt (WiredDiagram.verticalDiagramData
          (w z.1).top) z.2 :=
  h.tip m hp x (fun a => hx.not_gt a.2) (fun z => (w z).top)
    (h.high _ hp _ (((d p).high _).mpr hx))

lemma rescaleHeight : IsRegularFamily P s (fun q => DiagramData.rescaleHeight (d q) (w q)) := by
  refine ⟨h.bot, h.top, h.slotFamily.put _ (fun _ hp => heightPlacement.isSmoothFamily (m _ hp)),
    fun _ hp _ => RegularAt.put _ (heightPlacement.isSmoothFamily (m _ hp)) hp (h.regularAt _ hp _), ?_,
    fun p hp x hx => (h.rescaleHeight_low m hp (hx.trans (d p).neg_one_le_lo)).mono fun _ e => e.1,
    fun p hp x hx => (h.rescaleHeight_high m hp ((d p).hi_le_one.trans hx)).mono fun _ e => e.1⟩

  intro p hp x hx
  exact ((((heightPlacement.isSmoothFamily (m p hp)).inv hp).fiber hp
        x).tendsto_fiberNhds.eventually
    (h.side _ hp _ (by rwa [heightPlacement.fst]))).mono fun _ e => (ProductScale.push_eq_zero_iff _).mpr e

end IsRegularFamily
end DiagramData

structure Column (m : ℕ) where
  vertexLabel : Fin (m+1) → DiskConfig
  diagram : Fin m → WiredDiagram
  bot (i) : (diagram i).bot = vertexLabel i.castSucc
  top (i) : (diagram i).top = vertexLabel i.succ

structure PlacedColumn (m : ℕ) extends Column m where
  zone : Fin m → LittleDisk ℝ

variable {m : ℕ} {a b : Fin (m+1)}

namespace PlacedColumn

def rescaleCell (v : PlacedColumn m) (i : Fin m) : DiagramData :=
  DiagramData.rescaleHeight (v.zone i) (v.diagram i).toDiagramData

lemma rescaleCell_bot (v : PlacedColumn m) (i : Fin m) :
    (v.rescaleCell i).bot = v.vertexLabel i.castSucc := v.bot i

lemma rescaleCell_top (v : PlacedColumn m) (i : Fin m) :
    (v.rescaleCell i).top = v.vertexLabel i.succ := v.top i

def stack (v : PlacedColumn m) (a b : Fin (m+1)) : DiagramData where
  bot := v.vertexLabel a
  top := v.vertexLabel b
  wire := straight (v.vertexLabel a).frame + total (span a b) (fun i => (v.rescaleCell i).delta)
  slots := ⋃ i, ⋃ (_ : span a b i), (v.rescaleCell i).slots

lemma stack_slots (v : PlacedColumn m) (g : Slot) :
    g ∈ (v.stack a b).slots ↔ ∃ i, span a b i ∧ g ∈ (v.rescaleCell i).slots := by
  simp only [stack, mem_iUnion, exists_prop]

lemma stack_delta (v : PlacedColumn m) :
    (v.stack a b).delta = total (span a b) (fun i => (v.rescaleCell i).delta) :=
  add_sub_cancel_left ..

lemma stack_one (v : PlacedColumn m) (i : Fin m) :
    v.stack i.castSucc i.succ = v.rescaleCell i := by

  refine DiagramData.ext_delta (v.rescaleCell_bot _).symm (v.rescaleCell_top _).symm ?_ ?_
  · rw [stack_delta]
    exact total_single ((span.single i i).mpr rfl)
      (fun _ h ne => (ne ((span.single _ _).mp h)).elim)
  · ext g; simp [stack_slots, span.single]

lemma stack_none (v : PlacedColumn m) (a : Fin (m+1)) :
    v.stack a a = WiredDiagram.verticalDiagramData (v.vertexLabel a) := by
  refine DiagramData.ext_delta rfl rfl ?_ ?_
  · rw [stack_delta, total_zero (fun _ h => h.lt.false.elim)]; exact (sub_self _).symm
  · exact eq_empty_iff_forall_notMem.mpr (fun _ h =>
      let ⟨_, h, _⟩ := (stack_slots ..).mp h; h.lt.false)

variable {r t : Fin (m+1)}

lemma agreesAt_stack (v : PlacedColumn m) (ar : a ≤ r) (rt : r ≤ t) (tb : t ≤ b)
    (lo : ∀ i, span a r i →
      (v.rescaleCell i).AgreesAt (WiredDiagram.verticalDiagramData (v.rescaleCell i).top) x)
    (hi : ∀ i, span t b i →
      (v.rescaleCell i).AgreesAt (WiredDiagram.verticalDiagramData (v.rescaleCell i).bot) x) :
    (v.stack a b).AgreesAt (v.stack r t) x := by
  constructor
  · simp only [stack, Pi.add_apply, total_apply]
    let σ i := straight (v.vertexLabel i).frame x
    have fore (i) (h : span a r i) :
        (v.rescaleCell i).delta x = σ i.succ - σ i.castSucc := by
      rw [DiagramData.delta, Pi.sub_apply, (lo i h).1]
      simp only [σ, WiredDiagram.verticalDiagramData, rescaleCell_top, rescaleCell_bot]

    have aft (i) (h : span t b i) : (v.rescaleCell i).delta x = 0 :=
      sub_eq_zero.mpr (hi i h).1
    rw [span.partition ar (rt.trans tb), span.partition rt tb,
      total_congr fore, span.telescoping σ ar, total_zero aft]
    dsimp only [σ]
    abel
  · intro g hx
    rw [stack_slots, stack_slots]
    refine ⟨?_, fun ⟨i, h, g⟩ => ⟨i, h.mono ar tb, g⟩⟩
    rintro ⟨i, h, g⟩
    rcases (span.split ar (rt.trans tb)).mp h with l | l
    · exact (show False from ((lo i l).2 _ hx).mp g).elim
    rcases (span.split rt tb).mp l with h | h
    · exact ⟨_, h, g⟩
    · exact (show False from ((hi i h).2 _ hx).mp g).elim

structure IsFamily (P : OpenManifold k) (s : Set P.X) (v : P.X → PlacedColumn m) : Prop where
  vertexLabel (i) : DiskConfig.IsFamily P s (fun q => (v q).vertexLabel i)
  diagram (i) : DiagramData.IsRegularFamily P s (fun q => ((v q).diagram i).toDiagramData)
  zone (i) : ∀ p ∈ s, Homothety.SmoothFamilyAt P (fun q => ((v q).zone i).toHomothety) s p

lemma IsFamily.const (v : PlacedColumn m) : IsFamily P s (fun _ => v) :=
  ⟨fun _ => DiskConfig.isFamily_const _, fun i => (v.diagram i).isRegularFamily,
      fun _ _ _ => Homothety.smoothFamilyAt_const _⟩

end PlacedColumn

abbrev HeightIntervals (m : ℕ) := Fin m → LittleDisk ℝ

namespace HeightIntervals

def Ordered (d : HeightIntervals m) (a b : Fin (m+1)) : Prop :=
  ∀ ⦃i j⦄, span a b i → span a b j → i < j → (d i).hi ≤ (d j).lo

variable {d : HeightIntervals m}

lemma Ordered.sep (h : Ordered d a b) {i j} (u : span a b i) (v : span a b j)
    {y : ℝ} (l : y ∈ Ioo (d i).lo (d i).hi) (r : y ∈ Ioo (d j).lo (d j).hi) :
    i = j :=
  le_antisymm (not_lt.mp fun e => (l.1.trans r.2).not_ge (h v u e))
    (not_lt.mp fun e => (r.1.trans l.2).not_ge (h u v e))

/-- Interval of layers from r to t covers a height. -/
structure Window (d : HeightIntervals m) (a b r t : Fin (m+1)) (y : ℝ) : Prop where
  left_le_start : a ≤ r
  start_le_stop : r ≤ t
  stop_le_right : t ≤ b
  before : ∀ i, span a r i → (d i).hi ≤ y
  after : ∀ i, span t b i → y ≤ (d i).lo

lemma window_low (ab : a ≤ b) {y : ℝ} (h : y ≤ -1) :
    Window d a b a a y :=
  ⟨le_rfl, le_rfl, ab, fun _ h => h.lt.false.elim, fun _ _ => h.trans (LittleDisk.neg_one_le_lo _)⟩

lemma window_high (ab : a ≤ b) {y : ℝ} (h : 1 ≤ y) :
    Window d a b b b y :=
  ⟨ab, le_rfl, le_rfl, fun _ _ => (LittleDisk.hi_le_one _).trans h, fun _ h => h.lt.false.elim⟩

lemma Ordered.window (h : Ordered d a b) {i} (u : span a b i)
    {y : ℝ} (l : y ∈ Icc (d i).lo (d i).hi) :
    Window d a b i.castSucc i.succ y :=
  have g : i.castSucc ≤ i.succ := Nat.le_succ _
  ⟨u.1, g, u.2,
    fun _ v => (h (v.mono le_rfl (g.trans u.2)) u v.2).trans l.1,
    fun _ v => l.2.trans (h u (v.mono (u.1.trans g) le_rfl) v.1)⟩

lemma Ordered.locate (h : Ordered d a b) (ab : a ≤ b) (y : ℝ) :
    (∃ c, Window d a b c c y) ∨
    (∃ i, span a b i ∧ y ∈ Ioo (d i).lo (d i).hi) := by
  let s := {i | span a b i ∧ y < (d i).hi}
  by_cases empty : ¬ s.Nonempty
  · exact .inl ⟨b, ab, le_rfl, le_rfl,
      fun i v => not_lt.mp (fun e => empty ⟨i, v, e⟩),
      fun _ v => v.lt.false.elim⟩
  obtain ⟨i, ⟨u, l⟩, k⟩ := show ∃ i, IsLeast s i from
    let t := (Set.toFinite s).toFinset
    let h : t.Nonempty := (not_not.mp empty).imp fun _ h => Set.Finite.mem_toFinset _ |>.mpr h
    ⟨t.min' h, (Set.Finite.mem_toFinset _).mp (t.min'_mem h),
      fun _ h => t.min'_le _ ((Set.Finite.mem_toFinset _).mpr h)⟩
  rcases le_or_gt y (d i).lo with r|r
  · have ib : i.castSucc ≤ b := le_trans (Nat.le_succ _) u.2
    refine .inl ⟨i.castSucc, u.1, le_rfl, ib, fun j v =>
      not_lt.mp (fun e => (show j < i from v.2).not_ge (k ⟨v.mono le_rfl ib, e⟩)), ?_⟩

    intro j v
    rcases (show i ≤ j from v.1).eq_or_lt with rfl|e
    · exact r
    exact l.le.trans (h u (v.mono u.1 le_rfl) e)
  · exact .inr ⟨i, u, r, l⟩

end HeightIntervals

namespace PlacedColumn

variable {v : P.X → PlacedColumn m}

lemma IsFamily.rescaleCell (h : IsFamily P s v) (i) :
    DiagramData.IsRegularFamily P s (fun q => (v q).rescaleCell i) :=
  (h.diagram i).rescaleHeight (h.zone i)

lemma IsFamily.agreesAt (h : IsFamily P s v) (hp : p ∈ s)
    {r t} (w : HeightIntervals.Window (v p).zone a b r t x.2) :
    ∀ᶠ z in fiberNhds s (p, x), ((v z.1).stack a b).AgreesAt ((v z.1).stack r t) z.2 := by
  have l (i) (u : span a r i) :=
    (h.diagram i).rescaleHeight_high (h.zone i) (x := x) hp (w.before i u)
  have g (i) (u : span t b i) :=
    (h.diagram i).rescaleHeight_low (h.zone i) (x := x) hp (w.after i u)
  filter_upwards [
    eventually_all.mpr (fun i => eventually_all.mpr (l i)),
    eventually_all.mpr (fun i => eventually_all.mpr (g i))]
  exact fun _ l g => agreesAt_stack _ w.left_le_start w.start_le_stop w.stop_le_right l g

lemma IsFamily.gap (h : IsFamily P s v) (hp : p ∈ s)
    {c} (w : HeightIntervals.Window (v p).zone a b c c x.2) :
    ∀ᶠ z in fiberNhds s (p, x), ((v z.1).stack a b).AgreesAt (WiredDiagram.verticalDiagramData
        ((v z.1).vertexLabel c)) z.2 := by
  simpa only [stack_none] using h.agreesAt (x := x) hp w

lemma IsFamily.inside (h : IsFamily P s v) (hp : p ∈ s)
    (o : HeightIntervals.Ordered (v p).zone a b) {i} (u : span a b i)
    (hx : x.2 ∈ Icc ((v p).zone i).lo ((v p).zone i).hi) :
    ∀ᶠ z in fiberNhds s (p, x), ((v z.1).stack a b).AgreesAt ((v z.1).rescaleCell i) z.2 := by
  simpa only [stack_one] using h.agreesAt (x := x) hp (o.window u hx)

lemma IsFamily.isRegularFamily (h : IsFamily P s v) (ab : a ≤ b)
    (o : ∀ p ∈ s, HeightIntervals.Ordered (v p).zone a b) :
    DiagramData.IsRegularFamily P s (fun q => (v q).stack a b) := by
  refine DiagramData.isRegularFamily_local _ (h.vertexLabel a) (h.vertexLabel b) ?_ ?_ ?_ ?_
  · refine SlotFamily.batch (span a b) (fun i _ => (h.rescaleCell i).slotFamily) ?_
    intro p hp i j u v g b hg hb x hx kx
    exact (o p hp).sep u v (DiagramData.rescaleHeight_slot hg hx)
      (DiagramData.rescaleHeight_slot hb kx)
  · exact fun _ hp x hx => (h.gap hp (HeightIntervals.window_low ab hx)).mono fun _ e => e.1
  · exact fun _ hp x hx => (h.gap hp (HeightIntervals.window_high ab hx)).mono fun _ e => e.1
  · intro p hp x
    rcases (o p hp).locate ab x.2 with ⟨c,w⟩ | ⟨i,u,l⟩
    · exact ⟨_, WiredDiagram.vertical_isRegularFamily (h.vertexLabel c), h.gap hp w⟩
    exact ⟨_, h.rescaleCell i, h.inside hp (o _ hp) u ⟨l.1.le, l.2.le⟩⟩

lemma good (v : PlacedColumn m) (ab : a ≤ b) (o : HeightIntervals.Ordered v.zone a b) :
    (v.stack a b).Regular :=
  (IsFamily.const v).isRegularFamily ab (fun _ _ => o)

lemma inside (v : PlacedColumn m) (o : HeightIntervals.Ordered v.zone a b)
    {i} (u : span a b i)
    (hx : x.2 ∈ Icc (v.zone i).lo (v.zone i).hi) :
    (v.stack a b).AgreesAt (v.rescaleCell i) x :=
  ((IsFamily.const v).inside (P := R) (s := univ) (p := (0 : ℝ)) trivial o u hx).self_of_nhdsWithin
    trivial

end PlacedColumn

end

end OAI.Geometry.Skein.CouponArray.Diagram
