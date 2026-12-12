import OAI.Geometry.Skein.CollaredTangles

/-!
Adding constant end collars transports diagrams between boundary configurations.
-/

/-! Padding a picture at both ends, in its through collars. -/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Cylinder Skein

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

abbrev WiredDiagram.IsFamily (P : OpenManifold k) (s : Set P.X) (v : P.X → WiredDiagram) :=
  DiagramData.IsRegularFamily P s (fun p => (v p).toDiagramData)

lemma Slot.block_box (g : Slot) : g.block ⊆ CouponArray.Diagram.box :=
  fun _ h =>
    let e := g.box.safe_mem g.safe h
    (box_iff _).mpr ⟨g.box.disk.fits_closedBall h.1, e.1.le, e.2.le⟩

lemma Slot.block_lt (g : Slot) {x} (h : x ∈ g.block) : |x.2| < 1 :=
  abs_lt.mpr (g.box.safe_mem g.safe h)

/-- A through collar of positive width. -/
structure EndCollars (d : ℝ) (v : WiredDiagram) : Prop where
  low : ∀ x : BoxCoordinates, x.2 ≤ -d → v.wire x = straight v.bot.frame x
  high : ∀ x : BoxCoordinates, d ≤ x.2 → v.wire x = straight v.top.frame x
  clear : ∀ x : BoxCoordinates, d ≤ |x.2| → SlotFamily.Clear v.slots x

namespace EndCollars

lemma mono {d d' : ℝ} {v : WiredDiagram} (h : EndCollars d v) (e : d ≤ d') : EndCollars d' v :=
  ⟨fun _ hx => h.low _ (hx.trans (neg_le_neg e)),
    fun _ hx => h.high _ (e.trans hx), fun _ hx => h.clear _ (e.trans hx)⟩

lemma uniform (hs : IsCompact s) {v : P.X → WiredDiagram} (hv : WiredDiagram.IsFamily P s v) :
    ∃ d, d < 1 ∧ ∀ p ∈ s, EndCollars d (v p) := by
  obtain ⟨d, _, d1, k⟩ := WiredDiagram.strong_stops hv hs
  obtain ⟨e,_,e1,r⟩ := uniform_threshold_box hs (fun z => |z.2.2|)
    continuous_snd.snd.abs.continuousOn
    (fun z => SlotFamily.Clear (v z.1).slots z.2)
    (fun _ hp _ _ hx => hv.slotFamily.vanishesOutside hp (fun g _ t => (g.block_lt t).not_ge hx))
  exact ⟨_, max_lt d1 e1, fun p hp =>
    ⟨fun _ hx => (k p hp).1 _ (hx.trans (neg_le_neg (le_max_left ..))),
      fun _ hx => (k p hp).2 _ ((le_max_left ..).trans hx),
      fun x hx g hg m => r p hp x (g.block_box m) ((le_max_right ..).trans hx) g hg m⟩⟩

lemma uniform_pw {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {v : E → WiredDiagram} {s : Set E} (h : WiredDiagram.plot.Piecewise v s) :
    ∃ d, d < 1 ∧ ∀ p ∈ s, EndCollars d (v p) := by
  induction h with
  | one hs o => exact uniform hs.compact o
  | empty => exact ⟨0,zero_lt_one,fun _ h => h.elim⟩
  | union _ _ i j =>
    obtain ⟨d, l, k⟩ := i
    obtain ⟨e, t, m⟩ := j
    refine ⟨_, max_lt l t, ?_⟩
    rintro p (h|h)
    · exact (k p h).mono (le_max_left ..)
    · exact (m p h).mono (le_max_right ..)

lemma uniform_isPlot {Q : Topology.Prism} {v : Q → WiredDiagram} (h : WiredDiagram.plot.IsPlot v)
    {c : ℝ} (hc : c < 1) :
    ∃ d, c < d ∧ d < 1 ∧ ∀ p, EndCollars d (v p) := by
  obtain ⟨_, h, k⟩ := h
  obtain ⟨e, t, m⟩ := uniform_pw h
  obtain ⟨d, l, r⟩ := exists_between (max_lt hc t)
  exact ⟨d, (max_lt_iff.mp l).1, r, fun p => (k p) ▸ (m _ p.prop).mono (max_lt_iff.mp l).2.le⟩

end EndCollars

namespace WiredDiagram

def rescaleHeight (d : LittleDisk ℝ) (v : WiredDiagram) : WiredDiagram where
  toDiagramData := .rescaleHeight d v.toDiagramData
  regularData := v.isRegularFamily.rescaleHeight (d := fun _ => d) (fun _ _ => Homothety.smoothFamilyAt_const _)

lemma rescaleHeight_isFamily {v : P.X → WiredDiagram} (h : IsFamily P s v) (d : LittleDisk ℝ) :
    IsFamily P s (fun p => rescaleHeight d (v p)) :=
  h.rescaleHeight (d := fun _ => d) (fun _ _ => Homothety.smoothFamilyAt_const _)

lemma rescaleHeight_low {d : LittleDisk ℝ} (v : WiredDiagram) {x : BoxCoordinates}
    (hx : x.2 ≤ d.lo) :
    (rescaleHeight d v).wire x = straight v.bot.frame x := by
  rw [← heightPlacement.push_straight d]

  exact (ProductScale.cancel _).mpr (v.low ((d.low _).mpr hx))

lemma rescaleHeight_high {d : LittleDisk ℝ} (v : WiredDiagram) {x : BoxCoordinates}
    (hx : d.hi ≤ x.2) :
    (rescaleHeight d v).wire x = straight v.top.frame x := by
  rw [← heightPlacement.push_straight d]
  exact (ProductScale.cancel _).mpr (v.high ((d.high _).mpr hx))

lemma rescaleHeight_empty (d : LittleDisk ℝ) {v : WiredDiagram} (h : v.slots = ∅) :
    (rescaleHeight d v).slots = ∅ := by
  change _ '' v.slots = _
  rw [h, image_empty]

end WiredDiagram

structure EndPadding where
  collarRadius : ℝ
  pos : 0 < collarRadius
  ltOne : collarRadius < 1
  lower : LittleDisk ℝ
  lo : lower.hi < -collarRadius
  upper : LittleDisk ℝ
  hi : collarRadius < upper.lo

namespace EndPadding

lemma possible {d : ℝ} (a : 0 < d) (b : d < 1) :
    ∃ p : EndPadding, p.collarRadius = d := by
  obtain ⟨e, l, r⟩ := exists_between b
  exact ⟨⟨_, a, b,
    LittleDisk.interval le_rfl (by linarith) (neg_lt_neg r),
    (LittleDisk.hi_interval ..).trans_lt (neg_lt_neg l),
    LittleDisk.interval (by linarith) le_rfl r,
    l.trans_eq (LittleDisk.lo_interval ..).symm⟩, rfl⟩

variable (p : EndPadding)

structure Joined (w l r : WiredDiagram) : Prop where
  endCollars : EndCollars p.collarRadius w
  lower : l.top = w.bot
  upper : r.bot = w.top
  left : l.slots = ∅
  right : r.slots = ∅

def add (w l r : WiredDiagram) : DiagramData where
  bot := l.bot
  top := r.top
  wire x := if x.2 < -p.collarRadius then (l.rescaleHeight p.lower).wire x
         else if p.collarRadius < x.2 then (r.rescaleHeight p.upper).wire x
         else w.wire x
  slots := w.slots

namespace Joined

variable {p : EndPadding} {w l r : WiredDiagram} {x : BoxCoordinates}

lemma low (h : p.Joined w l r) (hx : x.2 < -p.collarRadius) :
    (p.add w l r).AgreesAt (l.rescaleHeight p.lower).toDiagramData x := by
  refine ⟨ite_eq_left hx, fun g m => ?_⟩
  rw [WiredDiagram.rescaleHeight_empty _ h.left]
  exact iff_of_false
    (fun e => h.endCollars.clear x ((show p.collarRadius ≤ -x.2 by linarith).trans (neg_le_abs _)) g e m) (by simp)

lemma high (h : p.Joined w l r) (hx : p.collarRadius < x.2) :
    (p.add w l r).AgreesAt (r.rescaleHeight p.upper).toDiagramData x := by
  have k : ¬ x.2 < -p.collarRadius := by linarith [p.pos]
  refine ⟨(ite_eq_right k).trans (ite_eq_left hx), fun g m => ?_⟩
  rw [WiredDiagram.rescaleHeight_empty _ h.right]
  exact iff_of_false (fun e => h.endCollars.clear x (hx.le.trans (le_abs_self _)) g e m) (by simp)

lemma middle (h : p.Joined w l r) (hx : p.lower.hi < x.2) (hy : x.2 < p.upper.lo) :
    (p.add w l r).AgreesAt w.toDiagramData x := by
  refine ⟨?_, fun _ _ => Iff.rfl⟩
  dsimp only [add]
  split
  · rename_i e
    rw [WiredDiagram.rescaleHeight_high _ hx.le, h.lower, h.endCollars.low x e.le]
  split

  · rename_i e
    rw [WiredDiagram.rescaleHeight_low _ hy.le, h.upper, h.endCollars.high x e.le]
  · rfl

end Joined

lemma add_isRegularFamily {w l r : P.X → WiredDiagram} (hw : WiredDiagram.IsFamily P s w)
    (hl : WiredDiagram.IsFamily P s l) (hr : WiredDiagram.IsFamily P s r)
    (h : ∀ q ∈ s, p.Joined (w q) (l q) (r q)) :
    DiagramData.IsRegularFamily P s (fun q => p.add (w q) (l q) (r q)) := by
  have L := WiredDiagram.rescaleHeight_isFamily hl p.lower
  have R := WiredDiagram.rescaleHeight_isFamily hr p.upper
  have left (q : P.X) (x : BoxCoordinates) (hx : x.2 < -p.collarRadius) :
      ∀ᶠ z in fiberNhds s (q, x),
        (p.add (w z.1) (l z.1) (r z.1)).AgreesAt ((l z.1).rescaleHeight p.lower).toDiagramData z.2 := by
    filter_upwards [self_mem_nhdsWithin, continuousWithinAt_snd.snd.tendsto (gt_mem_nhds hx)]
    exact fun _ hz e => (h _ hz).low e
  have right (q : P.X) (x : BoxCoordinates) (hx : p.collarRadius < x.2) :
      ∀ᶠ z in fiberNhds s (q, x),
        (p.add (w z.1) (l z.1) (r z.1)).AgreesAt ((r z.1).rescaleHeight p.upper).toDiagramData z.2 := by
    filter_upwards [self_mem_nhdsWithin, continuousWithinAt_snd.snd.tendsto (lt_mem_nhds hx)]
    exact fun _ hz e => (h _ hz).high e
  refine DiagramData.isRegularFamily_local _ hl.bot hr.top hw.slotFamily ?_ ?_ ?_
  · intro q hq x hx
    filter_upwards [left q x (hx.trans_lt (neg_lt_neg p.ltOne)), L.low q hq x hx]

    exact fun _ e k => e.1.trans k
  · intro q hq x hx
    filter_upwards [right q x (p.ltOne.trans_le hx), R.high q hq x hx]
    exact fun _ e k => e.1.trans k
  · intro q _ x
    rcases lt_or_ge x.2 (-p.collarRadius) with a|a
    · exact ⟨_, L, left q x a⟩
    rcases lt_or_ge p.collarRadius x.2 with b|b
    · exact ⟨_, R, right q x b⟩
    refine ⟨_, hw, ?_⟩
    filter_upwards [self_mem_nhdsWithin, continuousWithinAt_snd.snd.tendsto
      (Ioo_mem_nhds (p.lo.trans_le a) (b.trans_lt p.hi))]
    exact fun _ hz e => (h _ hz).middle e.1 e.2

variable {p : EndPadding} {w l r : WiredDiagram}

def make (h : p.Joined w l r) : WiredDiagram where
  toDiagramData := p.add w l r
  regularData := p.add_isRegularFamily w.isRegularFamily l.isRegularFamily r.isRegularFamily (fun _ _ => h)

lemma middle (h : p.Joined w l r) (x : BoxCoordinates) (hx : |x.2| ≤ p.collarRadius) :
    (make h).wire x = w.wire x :=
  (h.middle (p.lo.trans_le (abs_le.mp hx).1) ((abs_le.mp hx).2.trans_lt p.hi)).1

lemma still (h : p.Joined w l r) {a b : DiskConfig}
    (hl : l = WiredDiagram.vertical a) (hr : r = WiredDiagram.vertical b) :
    make h = w := by
  subst l r
  refine WiredDiagram.ext (DiagramData.ext h.lower h.upper (funext fun x => ?_) rfl)
  dsimp only [make, add]
  split
  · rename_i e
    rw [h.endCollars.low x e.le, ← h.lower]
    exact congrFun (heightPlacement.push_straight p.lower a.frame) x

  split
  · rename_i e
    rw [h.endCollars.high x e.le, ← h.upper]
    exact congrFun (heightPlacement.push_straight p.upper b.frame) x
  · rfl

lemma isPlot {Q : Topology.Prism} {w l r : Q → WiredDiagram} (hw : WiredDiagram.plot.IsPlot w)
    (hl : WiredDiagram.plot.IsPlot l) (hr : WiredDiagram.plot.IsPlot r)
    (h : ∀ q, p.Joined (w q) (l q) (r q)) :
    WiredDiagram.plot.IsPlot (fun q => make (h q)) := by
  rw [WiredDiagram.cover_iff Q.cell] at hw hl hr ⊢
  filter_upwards [hw, hl, hr]
  exact fun _ a b c => p.add_isRegularFamily a b c (fun _ _ => h _)

end EndPadding

end

end OAI.Geometry.Skein.CouponArray.Diagram

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Cylinder Skein

variable {P Q : Topology.Prism}

def HasConfigTransport : Prop :=
  ∀ {Q : Topology.Prism} (x : Q → DiskConfig), DiskConfig.plot.IsPlot x →
    ∃ w : Q.prod Q → WiredDiagram, WiredDiagram.plot.IsPlot w ∧
      (∀ a b, (w (Topology.Prism.pair a b)).bot = x a ∧
        (w (Topology.Prism.pair a b)).top = x b ∧ (w (Topology.Prism.pair a b)).slots = ∅) ∧
      ∀ a, w (Topology.Prism.pair a a) = WiredDiagram.vertical (x a)

lemma HasConfigTransport.adjust (rb : HasConfigTransport) (r s : P ⟶ Q)
    {x y : Q → DiskConfig} (hx : DiskConfig.plot.IsPlot x) (hy : DiskConfig.plot.IsPlot y)
    {w : P → WiredDiagram} (hw : WiredDiagram.plot.IsPlot w)
    (bot : ∀ p, (w p).bot = x (r p)) (top : ∀ p, (w p).top = y (r p)) :
    ∃ v : P → WiredDiagram, WiredDiagram.plot.IsPlot v ∧ ∀ p,

      (v p).bot = x (s p) ∧ (v p).top = y (s p) ∧
      (v p).slots = (w p).slots ∧
      (r p = s p → v p = w p) ∧
      ∀ z : BoxCoordinates, |z.2| ≤ 3/4 → (v p).wire z = (w p).wire z := by
  obtain ⟨l, hl, L, sl⟩ := rb x hx
  obtain ⟨h, hh, H, sh⟩ := rb y hy
  obtain ⟨d, c, k, a⟩ := EndCollars.uniform_isPlot hw (show (3 : ℝ)/4 < 1 by norm_num)
  obtain ⟨pad, rfl⟩ := EndPadding.possible (by linarith) k
  have J p :
      pad.Joined (w p) (l (Topology.Prism.pair (s p) (r p)))
        (h (Topology.Prism.pair (r p) (s p))) :=
    ⟨a p, (L _ _).2.1.trans (bot p).symm, (H _ _).1.trans (top p).symm,
      (L _ _).2.2, (H _ _).2.2⟩
  refine ⟨_, EndPadding.isPlot hw (hl.reindex (Topology.Prism.piecewiseLinear
          (Topology.Prism.liftProd s r)))
    (hh.reindex (Topology.Prism.piecewiseLinear (Topology.Prism.liftProd r s))) J, fun p =>
    ⟨(L _ _).1, (H _ _).2.1, rfl, fun e => EndPadding.still (J p) (a := x (s p)) (b := y (s p)) ?_ ?_,
      fun z hz => EndPadding.middle (J p) z (hz.trans c.le)⟩⟩
  · rw [e, sl]
  · rw [e, sh]

end

end OAI.Geometry.Skein.CouponArray.Diagram
