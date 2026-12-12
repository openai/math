import OAI.Geometry.Skein.CouponArray.DiskConfigurations

/-!
Vertical wires extend boundary configurations across a cylinder with labeled slots.
-/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical

open TangleCategory

abbrev BoundaryPair := DiskConfig × DiskConfig

structure Slot where
  boundaryPair : BoundaryPair
  box : BoxPlacement
  safe : box.Safe

namespace Slot
variable (g : Slot)

lemma ext {g h : Slot} (t : g.boundaryPair = h.boundaryPair) (b : g.box = h.box) : g = h := by
  cases g; cases h; cases t; cases b; rfl

abbrev block := g.box.body

def put (a : BoxPlacement) (g : Slot) : Slot :=
  ⟨g.boundaryPair, a*g.box, a.safe_mul _ g.safe⟩

lemma put_one : put 1 g = g := ext rfl (one_mul _)

lemma put_mul (a b : BoxPlacement) : put (a*b) g = put a (put b g) :=
  ext rfl (mul_assoc _ _ _)

lemma put_inj (a : BoxPlacement) : Injective (put a) :=
  fun g h e =>
    let t := congrArg boundaryPair e
    let b := congrArg box e
    ext t (mul_left_cancel (show a*g.box = a*h.box from b))

lemma block_put (a : BoxPlacement) (x : BoxCoordinates) :
    x ∈ (put a g).block ↔ a.productScale⁻¹.f x ∈ g.block := by
  change x ∈ (a*g.box).productScale.body ↔ _
  rw [BoxPlacement.productScale_mul]
  exact a.productScale.body_mul g.box.productScale x

lemma nest_put (a : BoxPlacement) : (put a g).block ⊆ a.body :=
  a.nest _

def verticalEnds (c : BoundaryPair) : WireFrame := fun x =>
  if x.2 ≤ -1 then straight c.1.frame x
  else if 1 ≤ x.2 then straight c.2.frame x
  else 0

def collarWires : WireFrame :=
  g.box.productScale.push (verticalEnds g.boundaryPair)

lemma collarWires_put (a : BoxPlacement) :
    (put a g).collarWires = a.productScale.push g.collarWires := by
  change (a*g.box).productScale.push (verticalEnds g.boundaryPair) = _
  rw [BoxPlacement.productScale_mul]
  exact a.productScale.push_mul g.box.productScale (verticalEnds g.boundaryPair)

lemma collarWires_low {x : BoxCoordinates} (hx : x.2 ≤ g.box.strip.lo) :
    g.collarWires x = straight (DiskConfig.place g.box.disk g.boundaryPair.1).frame x := by
  refine Eq.trans ?_ (congrFun (g.box.productScale.push_straight g.boundaryPair.1.frame) x)
  exact g.box.productScale.cancel.mpr (ite_eq_left ((g.box.strip.low _).mpr hx))

lemma collarWires_high {x : BoxCoordinates} (hx : g.box.strip.hi ≤ x.2) :
    g.collarWires x = straight (DiskConfig.place g.box.disk g.boundaryPair.2).frame x := by
  refine Eq.trans ?_ (congrFun (g.box.productScale.push_straight g.boundaryPair.2.frame) x)
  refine g.box.productScale.cancel.mpr ?_
  have h : 1 ≤ (g.box.productScale⁻¹.f x).2 := (g.box.strip.high _).mpr hx
  rw [verticalEnds, ite_eq_right (not_le.mpr ((by norm_num : (-1 : ℝ) < 1).trans_le h)),
      ite_eq_left h]

lemma collarWires_gap {x : BoxCoordinates} (lo : g.box.strip.lo < x.2) (hi : x.2 < g.box.strip.hi) :
    g.collarWires x = 0 := by
  refine g.box.productScale.push_eq_zero_iff.mpr ?_
  rw [verticalEnds, ite_eq_right, ite_eq_right]
  · exact (g.box.strip.high _).not.mpr (not_le.mpr hi)
  · exact (g.box.strip.low _).not.mpr (not_le.mpr lo)

end Slot

variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {p : P.X}

namespace Slot

def IsFamily (P : OpenManifold k) (s : Set P.X) (g : P.X → Slot) : Prop :=
  (∀ x ∈ s, ∀ y ∈ s, (g x).boundaryPair = (g y).boundaryPair) ∧
  ∀ x ∈ s, ProductScale.IsSmoothFamily P (fun q => (g q).box.productScale) s x

lemma isFamily_const (g : Slot) : IsFamily P s (fun _ => g) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => ProductScale.isSmoothFamily_const _⟩

lemma IsFamily.put {g : P.X → Slot} (h : IsFamily P s g) (a : P.X → BoxPlacement)
    (m : ∀ x ∈ s, ProductScale.IsSmoothFamily P (fun q => (a q).productScale) s x) :
    IsFamily P s (fun q => put (a q) (g q)) := by
  refine ⟨h.1, fun x hx => ?_⟩
  change ProductScale.IsSmoothFamily P (fun q => (a q * (g q).box).productScale) s x
  simp only [BoxPlacement.productScale_mul]
  exact (m x hx).mul (h.2 x hx)

lemma IsFamily.reparam {g : P.X → Slot} (h : IsFamily P s g)
    {t : Set Q.X} {j : Q.X → P.X}
    (hj : ∀ y ∈ t, SmoothGermWithin Q P j t y) (i : MapsTo j t s) :
    IsFamily Q t (g ∘ j) :=
  ⟨fun _ hx _ hy => h.1 _ (i hx) _ (i hy),
    fun y hy => (h.2 _ (i hy)).comp (hj y hy) hy (mem_of_superset self_mem_nhdsWithin i)⟩

end Slot

def SlotFamily (P : OpenManifold k) (s : Set P.X) (w : P.X → Set Slot) :=
  ∃ (I : Type) (g : I → P.X → Slot), Finite I ∧
    (∀ i, Slot.IsFamily P s (g i)) ∧
    (∀ p ∈ s, range (fun i => g i p) = w p) ∧
    ∀ p ∈ s, ∀ i j x, x ∈ (g i p).block → x ∈ (g j p).block → i = j

namespace SlotFamily

variable {w : P.X → Set Slot}

lemma congr (h : SlotFamily P s w) {u : P.X → Set Slot} (e : EqOn u w s) :
    SlotFamily P s u :=
  let ⟨_, _, f, r, b, k⟩ := h
  ⟨_, _, f, r, fun _ hx => (b _ hx).trans (e hx).symm, k⟩

lemma empty : SlotFamily P s (fun _ => ∅) :=
  ⟨Empty, Empty.elim, inferInstance,
    (fun i => i.elim), fun _ _ => range_eq_empty _, fun _ _ i => i.elim⟩

lemma reparam (h : SlotFamily P s w)
    {t : Set Q.X} {j : Q.X → P.X}
    (hj : ∀ y ∈ t, SmoothGermWithin Q P j t y) (i : MapsTo j t s) :
    SlotFamily Q t (w ∘ j) :=
  let ⟨_, _, f, r, b, k⟩ := h
  ⟨_, _, f, fun a => (r a).reparam hj i, fun _ hx => b _ (i hx), fun _ hx => k _ (i hx)⟩

lemma finite (h : SlotFamily P s w) (hp : p ∈ s) : (w p).Finite :=
  let ⟨_, _, _, _, b, _⟩ := h
  b p hp ▸ finite_range _

lemma sep (h : SlotFamily P s w) (hp : p ∈ s)
    {a b} (ha : a ∈ w p) (hb : b ∈ w p) {x : BoxCoordinates}
    (u : x ∈ a.block) (v : x ∈ b.block) :
    a = b := by
  obtain ⟨_, _, _, _, e, k⟩ := h
  rw [← e p hp] at ha hb
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  rw [k p hp i j x u v]

lemma put (h : SlotFamily P s w) (a : P.X → BoxPlacement)
    (m : ∀ p ∈ s, ProductScale.IsSmoothFamily P (fun q => (a q).productScale) s p) :
    SlotFamily P s (fun q => Slot.put (a q) '' w q) := by
  obtain ⟨_, _, f, r, b, k⟩ := h
  refine ⟨_, _, f, fun i => (r i).put a m, ?_, ?_⟩
  · intro p hp; dsimp only; rw [← b p hp, ← range_comp]; rfl
  · intro p hp i j x u v
    rw [Slot.block_put] at u v
    exact k p hp i j _ u v

lemma iUnion {I : Type} [Finite I] {w : I → P.X → Set Slot}
    (h : ∀ i, SlotFamily P s (w i))
    (sep : ∀ p ∈ s, ∀ i j a b, a ∈ w i p → b ∈ w j p →
      ∀ x, x ∈ a.block → x ∈ b.block → i = j) :
    SlotFamily P s (fun p => ⋃ i, w i p) := by
  choose K g H using h
  have : ∀ i, Finite (K i) := fun i => (H i).1
  refine ⟨Σi, K i, fun z => g z.1 z.2, inferInstance,
    fun z => (H z.1).2.1 z.2, ?_, ?_⟩
  · intro p hp
    simp only [← fun i => (H i).2.2.1 p hp]
    ext; simp
  · rintro p hp ⟨i, r⟩ ⟨j, t⟩ x u v
    have mem i r : g i r p ∈ w i p :=
      ((H i).2.2.1 p hp).subset ⟨r, rfl⟩
    obtain rfl := sep p hp i j _ _ (mem i r) (mem j t) x u v
    rw [(H i).2.2.2 p hp r t x u v]

def Clear (w : Set Slot) (x : BoxCoordinates) :=
  ∀ g ∈ w, x ∉ g.block

lemma vanishesOutside (h : SlotFamily P s w) (hp : p ∈ s) {x : BoxCoordinates}
    (hx : Clear (w p) x) :
    ∀ᶠ z in fiberNhds s (p, x), Clear (w z.1) z.2 := by
  obtain ⟨I, g, _, r, b, _⟩ := h
  have off (i) : ∀ᶠ z in fiberNhds s (p, x), z.2 ∉ (g i z.1).block :=
    ((r i).2 _ hp).vanishesOutside hp (hx _ ((b p hp).subset ⟨i, rfl⟩))
  filter_upwards [self_mem_nhdsWithin, eventually_all.mpr off] with z hz o a ha
  obtain ⟨i, rfl⟩ := (b z.1 hz).symm.subset ha
  exact o i

end SlotFamily

/-- Local admissibility, testing all ambient positions, away from the slot blocks and at them
(no hypothesis about outer ends). -/
structure RegularAt (P : OpenManifold k) (s : Set P.X)
    (t : P.X → WireFrame) (g : P.X → Set Slot) (p : P.X) (x : BoxCoordinates) : Prop where
  regular : SlotFamily.Clear (g p) x → RegularFamilyAt P smoothBox s t (p, x)
  collar : ∀ᶠ z in fiberNhds s (p, x, x), ∀ a ∈ g z.1,
    z.2.1 ∈ a.block → t z.1 z.2.2 = a.collarWires z.2.2

lemma tendsto_leftProjection {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X}
    {p : X} {x : Y} :
    Tendsto (fun z => (z.1, z.2.1)) (fiberNhds s (p, x, x)) (fiberNhds s (p, x)) :=
  (continuousWithinAt_fst.prodMk continuousWithinAt_snd.fst).tendsto_nhdsWithin (fun _ => id)

lemma tendsto_rightProjection {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X}
    {p : X} {x : Y} :
    Tendsto (fun z => (z.1, z.2.2)) (fiberNhds s (p, x, x)) (fiberNhds s (p, x)) :=
  (continuousWithinAt_fst.prodMk continuousWithinAt_snd.snd).tendsto_nhdsWithin (fun _ => id)

namespace RegularAt

variable {t t' : P.X → WireFrame} {g g' : P.X → Set Slot} {x : BoxCoordinates}

lemma copy (h : RegularAt P s t g p x) (hp : p ∈ s)
    (e : ∀ᶠ z in fiberNhds s (p, x), t' z.1 z.2 = t z.1 z.2)
    (sync : ∀ᶠ z in fiberNhds s (p, x), ∀ a : Slot, z.2 ∈ a.block → (a ∈ g' z.1 ↔ a ∈ g z.1)) :
    RegularAt P s t' g' p x := by
  constructor
  · intro c
    exact (h.regular fun a ha hx =>
      c a ((sync.self_of_nhdsWithin hp a hx).mpr ha) hx).congr (e.mono fun _ => Eq.symm)
  · filter_upwards [tendsto_leftProjection.eventually sync, tendsto_rightProjection.eventually e,
        h.collar]
    exact fun _ syn eq k a ha hz => eq.trans (k a ((syn a hz).mp ha) hz)

lemma empty (h : RegularFamilyAt P smoothBox s t (p, x)) :
    RegularAt P s t (fun _ => ∅) p x :=
  ⟨fun _ => h, Eventually.of_forall fun _ _ ha => ha.elim⟩

lemma clear (c : ∀ᶠ z in fiberNhds s (p, x), SlotFamily.Clear (g z.1) z.2)
    (h : RegularFamilyAt P smoothBox s t (p, x)) :
    RegularAt P s t g p x :=
  ⟨fun _ => h, (tendsto_leftProjection.eventually c).mono fun _ c a ha hx => (c a ha hx).elim⟩

lemma reparam (h : RegularAt P s t g p x)
    {r : Set Q.X} {j : Q.X → P.X} {q : Q.X} (eq : j q = p)
    (hq : q ∈ r) (hj : SmoothGermWithin Q P j r q)
    (i : MapsTo j r s) :
    RegularAt Q r (t ∘ j) (g ∘ j) q x := by
  subst p
  constructor
  · intro c
    exact (h.regular c).reparam hq hj (mem_of_superset self_mem_nhdsWithin i)
  · have ht : Tendsto (fun z => (j z.1, z.2)) (fiberNhds r (q, x, x)) (fiberNhds s (j q, x, x)) :=
      (((hj.continuous hq).comp continuousWithinAt_fst (fun _ => id)).prodMk
        continuousWithinAt_snd).tendsto_nhdsWithin (fun _ hz => i hz)
    exact ht.eventually h.collar

variable (a : P.X → BoxPlacement)

lemma productScale_dup_tendsto {b : P.X → ProductScale} (m : ProductScale.IsSmoothFamily P b s p)
    (hp : p ∈ s) :
    Tendsto (fun z => (z.1, (b z.1).f z.2.1, (b z.1).f z.2.2)) (fiberNhds s (p, x, x))
      (fiberNhds s (p, (b p).f x, (b p).f x)) :=
  let k := (m.fiber hp x).smoothGermWithin.continuous hp
  ContinuousWithinAt.tendsto_nhdsWithin
    (continuousWithinAt_fst.prodMk
      ((k.tendsto.comp tendsto_leftProjection).prodMk_nhds (k.tendsto.comp tendsto_rightProjection)))
    (fun _ => id)

lemma put (m : ProductScale.IsSmoothFamily P (fun q => (a q).productScale) s p)
    (hp : p ∈ s) (h : RegularAt P s t g p ((a p).productScale⁻¹.f x)) :
    RegularAt P s (fun q => (a q).productScale.push (t q))
      (fun q => Slot.put (a q) '' g q) p x := by
  constructor
  · exact fun c => m.regular hp (h.regular fun b hb hx =>
      c _ ⟨b, hb, rfl⟩ ((Slot.block_put ..).mpr hx))
  · filter_upwards [(productScale_dup_tendsto (m.inv hp) hp).eventually h.collar]
    rintro z k _ ⟨b, hb, rfl⟩ hx
    rw [Slot.collarWires_put]
    exact (ProductScale.cancel _).mpr (k b hb ((Slot.block_put ..).mp hx))

end RegularAt

structure DiagramData where
  bot : DiskConfig
  top : DiskConfig
  wire : WireFrame
  slots : Set Slot

namespace DiagramData

lemma ext {w v : DiagramData} (b : w.bot = v.bot) (u : w.top = v.top)
    (e : w.wire = v.wire) (g : w.slots = v.slots) : w = v := by
  cases w; cases v; cases b; cases u; cases e; cases g; rfl

def boundaryPair (w : DiagramData) : BoundaryPair := (w.bot, w.top)

structure IsRegularFamily (P : OpenManifold k) (s : Set P.X) (w : P.X → DiagramData) : Prop where
  bot : DiskConfig.IsFamily P s (fun p => (w p).bot)
  top : DiskConfig.IsFamily P s (fun p => (w p).top)
  slotFamily : SlotFamily P s (fun p => (w p).slots)
  regularAt : ∀ p ∈ s, ∀ x, RegularAt P s (fun p => (w p).wire) (fun p => (w p).slots) p x
  side : ∀ p ∈ s, ∀ x : BoxCoordinates, 1 ≤ ‖x.1‖ →
    ∀ᶠ z in fiberNhds s (p, x), (w z.1).wire z.2 = 0
  low : ∀ p ∈ s, ∀ x : BoxCoordinates, x.2 ≤ -1 →
    ∀ᶠ z in fiberNhds s (p, x), (w z.1).wire z.2 = straight (w z.1).bot.frame z.2
  high : ∀ p ∈ s, ∀ x : BoxCoordinates, 1 ≤ x.2 →
    ∀ᶠ z in fiberNhds s (p, x), (w z.1).wire z.2 = straight (w z.1).top.frame z.2

variable {w v : P.X → DiagramData}

lemma IsRegularFamily.congr (h : IsRegularFamily P s w) (e : EqOn v w s) : IsRegularFamily P s v :=
  have ez (p : P.X) (x : BoxCoordinates) : ∀ᶠ z in fiberNhds s (p, x), v z.1 = w z.1 :=
    eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hz => e hz)
  ⟨h.bot.congr (fun _ hp => congrArg _ (e hp)),
    h.top.congr (fun _ hp => congrArg _ (e hp)),
    h.slotFamily.congr (fun _ hp => congrArg _ (e hp)),
    fun _ hp x => (h.regularAt _ hp x).copy hp
      ((ez _ _).mono fun _ eq => by rw [eq])
      ((ez _ _).mono fun _ eq _ _ => by rw [eq]),
    fun _ hp x hx => ((ez _ _).and (h.side _ hp x hx)).mono fun _ k => k.1.symm ▸ k.2,
    fun _ hp x hx => ((ez _ _).and (h.low _ hp x hx)).mono fun _ k => k.1.symm ▸ k.2,
    fun _ hp x hx => ((ez _ _).and (h.high _ hp x hx)).mono fun _ k => k.1.symm ▸ k.2⟩

lemma IsRegularFamily.reparam (h : IsRegularFamily P s w) {r : Set Q.X} {j : Q.X → P.X}
    (hj : ∀ q ∈ r, SmoothGermWithin Q P j r q) (i : MapsTo j r s) :
    IsRegularFamily Q r (w ∘ j) :=
  have ht (q : Q.X) (hq : q ∈ r) (x : BoxCoordinates) :
      Tendsto (fun z => (j z.1, z.2)) (fiberNhds r (q, x)) (fiberNhds s (j q, x)) :=
    ((((hj _ hq).continuous hq).comp continuousWithinAt_fst (fun _ => id)).prodMk
      continuousWithinAt_snd).tendsto_nhdsWithin (fun _ hz => i hz)
  ⟨h.bot.reparam hj i, h.top.reparam hj i, h.slotFamily.reparam hj i,
    fun _ hq x => (h.regularAt _ (i hq) x).reparam rfl hq (hj _ hq) i,
    fun _ hq x hx => (ht _ hq x).eventually (h.side _ (i hq) x hx),
    fun _ hq x hx => (ht _ hq x).eventually (h.low _ (i hq) x hx),
    fun _ hq x hx => (ht _ hq x).eventually (h.high _ (i hq) x hx)⟩

def Regular (w : DiagramData) : Prop := IsRegularFamily R univ (fun _ => w)

lemma IsRegularFamily.good (h : IsRegularFamily P s w) (hp : p ∈ s) : (w p).Regular :=
  h.reparam (fun _ _ => (smoothAt_const p).smoothGermWithin) (fun _ _ => hp)

lemma Regular.isRegularFamily {w : DiagramData} (h : w.Regular) :
    IsRegularFamily P s (fun _ => w) :=
  h.reparam (fun _ _ => (smoothAt_const (B := R) (0 : ℝ)).smoothGermWithin) (fun _ _ => trivial)

end DiagramData

structure WiredDiagram extends DiagramData where
  regularData : toDiagramData.Regular

namespace WiredDiagram

lemma ext {w v : WiredDiagram} (e : w.toDiagramData = v.toDiagramData) : w = v := by
  cases w; cases v; cases e; rfl

lemma isRegularFamily (w : WiredDiagram) :
    DiagramData.IsRegularFamily P s (fun _ => w.toDiagramData) :=
  w.regularData.isRegularFamily

def plot : Topology.AffinePlot WiredDiagram where
  Admissible {E} _ _ _ {s} _ f := DiagramData.IsRegularFamily (vec E) s (fun q => (f q).toDiagramData)
  const _ w := w.isRegularFamily
  pull h a i e :=
    (h.reparam (fun x _ => (smoothAt_affine a x).smoothGermWithin) i).congr
      (fun _ hx => congrArg toDiagramData (e hx))

lemma bot_map : plot.Map DiskConfig.plot (fun w => w.bot) := fun h => h.bot

lemma top_map : plot.Map DiskConfig.plot (fun w => w.top) := fun h => h.top

end WiredDiagram

namespace WiredDiagram

def verticalDiagramData (c : DiskConfig) : DiagramData := ⟨c, c, straight c.frame,∅⟩

lemma vertical_isRegularFamily {c : P.X → DiskConfig} (h : DiskConfig.IsFamily P s c) :
    DiagramData.IsRegularFamily P s (fun q => verticalDiagramData (c q)) := by
  refine ⟨h, h, SlotFamily.empty, fun _ hp _ =>
    RegularAt.empty (regular_straight (h _ hp) hp), ?_, fun _ _ _ _ =>
    Eventually.of_forall fun _ => rfl, fun _ _ _ _ => Eventually.of_forall fun _ => rfl⟩
  intro p hp x hx
  have ht : Tendsto (fun z => (z.1, z.2.1)) (fiberNhds s (p, x)) (fiberNhds s (p, x.1)) :=
    (continuousWithinAt_fst.prodMk continuousWithinAt_snd.fst).tendsto_nhdsWithin (fun _ => id)
  exact (ht.eventually (h.side hp hx)).mono fun _ e => straight_eq_zero_iff.mpr e

def vertical (c : DiskConfig) : WiredDiagram :=
  ⟨verticalDiagramData c, vertical_isRegularFamily (DiskConfig.isFamily_const _)⟩

lemma vertical_map : DiskConfig.plot.Map plot vertical :=
  fun h => vertical_isRegularFamily h

def vac := vertical DiskConfig.vac

end WiredDiagram

end

end OAI.Geometry.Skein.CouponArray.Diagram
