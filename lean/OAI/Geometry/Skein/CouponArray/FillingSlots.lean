import OAI.Geometry.Skein.CouponArray.SlotFamilies

/-!
Removing and reinserting collar wires realizes separated placements of marked slots.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

structure SlotPlacements (P : Topology.Prism) (I : Type) where
  slot : I → P → Slot
  slotFamily (i) : GridResolution.SlotFamily (slot i)
  sep (p : P) (i j : I) (x : BoxCoordinates) : x ∈ (slot i p).block → x ∈ (slot j p).block → i = j

variable {P : Topology.Prism} {I : Type}

namespace SlotPlacements

variable (m : SlotPlacements P I)

abbrev slots (p : P) := range fun i => m.slot i p

def Outside (p : P) (x : BoxCoordinates) := ∀ i, x ∉ (m.slot i p).box.core

def AgreesNearSlots (a : I → P → WireFrame) (t : P → WireFrame) :=
  ∀ p i x, x ∈ (m.slot i p).block →
    ∀ᶠ z in 𝓝 (p, x), t z.1 z.2 = a i z.1 z.2

abbrev collarWires (i : I) (p : P) := (m.slot i p).collarWires

lemma agreesNearSlots_collarWires {v : P → DiagramData} (h : DiagramFamily v)
    (slots : ∀ p, (v p).slots = m.slots p) :
    m.AgreesNearSlots m.collarWires (DiagramData.wire ∘ v) :=
  fun _ i _ hx => h.germ (m.slotFamily i) (fun p => (slots p).symm.subset ⟨i, rfl⟩) hx

variable {m} {p : P} {x : BoxCoordinates}

lemma outside_of_outsideSlots (h : SlotFamily.Clear (m.slots p) x) :
    m.Outside p x :=
  fun i hx => h _ ⟨i, rfl⟩ (BoxPlacement.core_body _ hx)

variable (m)

lemma side (hx : 1 ≤ ‖x.1‖) : m.Outside p x :=
  fun _ h => hx.not_gt (BoxPlacement.core_boxInterior _ h).1

lemma end_outsideSlots (hx : x.2 ∉ Ioo (-1 : ℝ) 1) :
    SlotFamily.Clear (m.slots p) x := by
  rintro _ ⟨i, rfl⟩ h
  exact hx (BoxPlacement.safe_mem _ (m.slot i p).safe h)

def patch (t : P → WireFrame) (a : I → P → WireFrame) (p : P) : WireFrame :=
  fun x =>
    if h : ∃ i, x ∈ (m.slot i p).box.core then a h.choose p x else t p x

lemma patch_off (t : P → WireFrame) (a : I → P → WireFrame) (hx : m.Outside p x) :
    m.patch t a p x = t p x :=
  dite_eq_right (fun ⟨i, h⟩ => hx i h)

lemma patch_on (t : P → WireFrame) (a : I → P → WireFrame) {i : I}
    (hx : x ∈ (m.slot i p).box.core) :
    m.patch t a p x = a i p x := by
  have h : ∃ i, x ∈ (m.slot i p).box.core := ⟨i, hx⟩
  rw [patch, dite_eq_left h, m.sep p h.choose i x
    (BoxPlacement.core_body _ h.choose_spec) (BoxPlacement.core_body _ hx)]

variable [Finite I]

lemma slotSetFamily : SlotSetFamily m.slots :=
  SlotFamily.gather m.slotFamily m.sep

lemma avoid (h : SlotFamily.Clear (m.slots p) x) :
    ∀ᶠ z in 𝓝 (p, x), m.Outside z.1 z.2 :=
  (m.slotSetFamily.off h).mono fun _ => outside_of_outsideSlots

lemma alone {i : I} (hx : x ∈ (m.slot i p).block) :
    ∀ᶠ z in 𝓝 (p, x), z.2 ∉ (m.slot i z.1).box.core → m.Outside z.1 z.2 := by
  unfold Outside
  simp only [imp_forall_iff]
  refine eventually_all.mpr fun j => ?_
  by_cases e : i = j
  · subst j; exact .of_forall fun _ => id
  · exact ((m.slotFamily j).off (fun k => e (m.sep p i j x hx k))).mono
      fun _ h _ g => h (BoxPlacement.core_body _ g)

lemma agreesNearSlots_patch {a b : I → P → WireFrame} {t : P → WireFrame}
    (h : m.AgreesNearSlots a t)
    (e : ∀ i p x, x ∉ (m.slot i p).box.core → a i p x = b i p x) :
    m.AgreesNearSlots b (m.patch t b) := by
  intro p i x hx
  filter_upwards [h p i x hx, m.alone hx] with z s l
  by_cases k : z.2 ∈ (m.slot i z.1).box.core
  · exact m.patch_on t b k
  · rw [m.patch_off _ _ (l k), s]
    exact e _ _ _ k

def switch (v : P → DiagramData) (a : I → P → WireFrame) (s : P → Set Slot) (p : P) :
    DiagramData where
  bot := (v p).bot
  top := (v p).top
  wire := m.patch (DiagramData.wire ∘ v) a p
  slots := s p

variable {v : P → DiagramData}

lemma edge (h : DiagramFamily v) (a : I → P → WireFrame) (s : P → Set Slot) :
    DiagramFamily.BoundaryConditions (m.switch v a s) :=
  ⟨h.bot, h.top, fun p x hx => (m.patch_off _ _ (m.side hx)).trans (h.edge.side p x hx),
    fun _ _ hx => ((m.avoid (m.end_outsideSlots (fun k => hx.not_gt k.1))).and (h.low hx)).mono
      fun _ k => (m.patch_off _ _ k.1).trans k.2,
    fun _ _ hx => ((m.avoid (m.end_outsideSlots (fun k => hx.not_gt k.2))).and (h.high hx)).mono
      fun _ k => (m.patch_off _ _ k.1).trans k.2⟩

lemma collar {w : P → DiagramData} (s : m.AgreesNearSlots m.collarWires (DiagramData.wire ∘ w))
    (slots : ∀ p, (w p).slots = m.slots p) :
    DiagramFamily.SlotCollars w := by
  intro p x
  have k (i : I) :
      ∀ᶠ z in 𝓝 (p, x, x), z.2.1 ∈ (m.slot i z.1).block →
        (w z.1).wire z.2.2 = (m.slot i z.1).collarWires z.2.2 := by
    by_cases hx : x ∈ (m.slot i p).block
    · exact (((continuous_fst.prodMk continuous_snd.snd).tendsto (p, x, x)).eventually
        (s p i x hx)).mono fun _ e _ => e

    · exact (((continuous_fst.prodMk continuous_snd.fst).tendsto (p, x, x)).eventually
        ((m.slotFamily i).off hx)).mono fun _ e g => (e g).elim
  filter_upwards [eventually_all.mpr k] with z l a ha
  obtain ⟨i, rfl⟩ := (slots _).subset ha
  exact l i

def removeWires (u : P → DiagramData) :=
  m.switch u m.collarWires m.slots

lemma removeWires_diagramFamily (h : DiagramFamily v) (free : ∀ p, (v p).slots = ∅)
    {a : I → P → WireFrame}
    (s : m.AgreesNearSlots a (DiagramData.wire ∘ v))
    (e : ∀ i p x, x ∉ (m.slot i p).box.core → a i p x = m.collarWires i p x) :
    DiagramFamily (m.removeWires v) := by
  refine DiagramFamily.mk (m.edge h ..) m.slotSetFamily ?_
    (m.collar (m.agreesNearSlots_patch s e) (fun _ => rfl))
  filter_upwards [h.regular, DiskDensity.plotFilter_control] with q r b y hy x hx
  exact (r y hy x (by rw [free]; exact blank_outsideSlots _)).congr
    (((tendsto_prod_restriction b hy).eventually (m.avoid hx)).mono fun _ k => (m.patch_off (DiagramData.wire ∘ v) m.collarWires k).symm)

def fillSlots (u : P → DiagramData) (a : I → P → WireFrame) :=
  m.switch u a (fun _ => ∅)

lemma fillSlots_diagramFamily (h : DiagramFamily v) (slots : ∀ p, (v p).slots = m.slots p)
    {a : I → P → WireFrame}
    (e : ∀ i p x, x ∉ (m.slot i p).box.core → m.collarWires i p x = a i p x)
    (reg : ∀ i, ∀ᶠ q in Cylinder.plotFilter P.s, ∀ y ∈ q.s, ∀ x, RegularFamilyAt q.P smoothBox q.s
        (a i ∘ q.r) (y, x)) :
    DiagramFamily (m.fillSlots v a) := by
  have s := m.agreesNearSlots_patch (m.agreesNearSlots_collarWires h slots) e
  refine DiagramFamily.mk (m.edge h ..) SlotSetFamily.empty ?_
    (fun _ _ => .of_forall fun _ _ k => False.elim k)
  filter_upwards [h.regular, eventually_all.mpr reg, DiskDensity.plotFilter_control] with q r l b y
    hy x
  intro _
  by_cases hx : SlotFamily.Clear (m.slots (q.r y)) x
  · exact (r y hy x ((slots _).symm ▸ hx)).congr
      (((tendsto_prod_restriction b hy).eventually (m.avoid hx)).mono
        fun _ k => (m.patch_off (DiagramData.wire ∘ v) a k).symm)
  · unfold SlotFamily.Clear at hx
    push Not at hx
    obtain ⟨_, ⟨i, rfl⟩, k⟩ := hx
    exact (l i y hy x).congr
      (((tendsto_prod_restriction b hy).eventually (s _ i x k)).mono fun _ => Eq.symm)

end SlotPlacements

lemma stub_out (v : WiredDiagram) {x : BoxCoordinates} (hx : x ∉ boxInterior) :
    Slot.verticalEnds v.boundaryPair x = v.wire x := by
  unfold Slot.verticalEnds
  split
  · exact (v.low ‹_›).symm
  split
  · exact (v.high ‹_›).symm
  · exact (v.side (le_of_not_gt (fun k =>
      hx ⟨k,by rw [Real.norm_eq_abs,abs_lt]; constructor <;> exact not_le.mp ‹_›⟩))).symm

lemma collarWires_print (g : Slot) {c : Diagram.Boundary} (v : Diagram.Tangle c)
    (tone : g.boundaryPair = Boundary.boundaryPair c) (x : BoxCoordinates) (hx : x ∉ g.box.core) :
    g.collarWires x = g.box.productScale.push v.wire x := by
  rw [Slot.collarWires, tone,
    show Boundary.boundaryPair c = v.boundaryPair from (Prod.ext v.bot_eq v.top_eq).symm]
  exact (ProductScale.cancel _).mpr (stub_out _ hx)

lemma print_regular {a : P → Diagram.BoxPlacement} (r : BoxPlacement.plot.IsPlot a)
    {d : LabelPair P} (b : TangleFamily d) :
    ∀ᶠ q in Cylinder.plotFilter P.s, ∀ y ∈ q.s, ∀ x, RegularFamilyAt q.P smoothBox q.s
      ((fun p => (a p).productScale.push (b.get p).wire) ∘ q.r) (y, x) := by
  filter_upwards [BoxPlacement.valid_cover_iff.mp r, (DiagramFamily.valid.mp b.isPlot).regular]
    with q m k y hy x
  exact (m y hy).regular hy (k y hy _ (show SlotFamily.Clear (b.get (q.r y)).slots _ from by
    rw [Diagram.Tangle.empty]; exact blank_outsideSlots _))

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {P Q : Topology.Prism} {K : Type}

abbrev SlotColors (K : Type) := K → Diagram.BoundaryFamily Topology.Prism.unit

namespace SlotColors

variable (c : SlotColors K)

abbrev constantColors (P : Topology.Prism) :=
  fun i => (c i).pull (Topology.Prism.const P Topology.Prism.unit.point)

abbrev colors := fun i => (c i).color

abbrev pairAt (i : K) := boundary (c i).boundaries Topology.Prism.unit.point

abbrev boundaryPairs (i : K) := Boundary.boundaryPair (c.pairAt i)

def sample (i : K) : Diagram.Tangle (c.pairAt i) := ((c i).sample _).some

def referenceFamily (P : Topology.Prism) (i : K) : TangleFamily (c.constantColors P i).boundaries :=
  ⟨fun _ => c.sample i, Topology.AffinePlot.IsPlot.const _ P.cell _⟩

end SlotColors

variable {c : SlotColors K} {d : Diagram.BoundaryFamily P}

structure Realizes (w : LabeledDiagram c.boundaryPairs) (z : Substitution (c.constantColors P) d)
    (p : P) :
    Prop where
  labels {i g} : g ∈ w.slotsOfLabel i → ∃ h : i ∈ z.used, g.box = z.zone p h
  all {i} : i ∈ z.used → (w.slotsOfLabel i).Nonempty
  off (a x) : (∀ i (h : i ∈ z.used), x ∉ (z.zone p h).core) →
    w.wire x = (z.applyTangles p a).wire x

namespace Realizes
variable {w : LabeledDiagram c.boundaryPairs} {z : Substitution (c.constantColors P) d} {p : P}

lemma mem (l : Realizes w z p) (i) : i ∈ w.labels ↔ i ∈ z.used := by
  rw [LabeledDiagram.labels_mem]
  exact ⟨fun ⟨_, h⟩ => (l.labels h).choose, l.all⟩

lemma box (l : Realizes w z p) {i g} (h : i ∈ z.used) (t : g ∈ w.slotsOfLabel i) :
    g.box = z.zone p h :=
  (l.labels t).choose_spec

lemma labels_iff (l : Realizes w z p) (i g) :
    g ∈ w.slotsOfLabel i ↔
    g.boundaryPair = c.boundaryPairs i ∧ ∃ h : i ∈ z.used, g.box = z.zone p h := by
  refine ⟨fun t => ⟨w.slot_boundary t, l.labels t⟩, ?_⟩
  rintro ⟨a, h, e⟩
  obtain ⟨g', t⟩ := l.all h
  have eq : g = g' :=
    Slot.ext (a.trans (w.slot_boundary t).symm) (e.trans (l.box h t).symm)
  exact eq.symm ▸ t

lemma sub (l : Realizes w z p) (i) : (w.slotsOfLabel i).Subsingleton :=
  fun _ h _ k =>
    let ⟨u, e⟩ := l.labels h
    Slot.ext ((w.slot_boundary h).trans (w.slot_boundary k).symm)
      (e.trans (l.box u k).symm)

lemma fresh (l : Realizes w z p) : w.labels.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  exact fun i => (w.count i).trans_le ((ncard_le_one (w.finite_slotsOfLabel i)).mpr (l.sub i))

lemma left {v : LabeledDiagram c.boundaryPairs} (l : Realizes w z p) (k : Realizes v z p)
    (b : w.bot = v.bot) (t : w.top = v.top) :
    w = v := by
  have tab : w.slotsOfLabel = v.slotsOfLabel := funext fun i =>
    Set.ext fun g => (l.labels_iff i g).trans (k.labels_iff i g).symm
  have gates : w.slots = v.slots := Set.ext fun g => by
    rw [w.mem_slots_iff, v.mem_slots_iff, tab]
  refine LabeledDiagram.ext (WiredDiagram.ext (DiagramData.ext b t (funext fun x => ?_) gates)) tab
  by_cases h : ∀ i (u : i ∈ z.used), x ∉ (z.zone p u).core
  · rw [l.off c.sample x h, k.off c.sample x h]
  push Not at h
  obtain ⟨i, u, h⟩ := h
  obtain ⟨g, g'⟩ := l.all u
  rw [← l.box u g'] at h
  have m := w.sub i g'
  exact (w.collar m (BoxPlacement.core_body _ h)).self_of_nhds.trans
    (v.collar (gates.subset m) (BoxPlacement.core_body _ h)).self_of_nhds.symm

lemma pull {r : Q ⟶ P} {q} (l : Realizes w z (r q)) :
    Realizes w (z.pull r : Substitution (c.constantColors Q) (d.pull r)) q where
  labels t :=
    let ⟨h, e⟩ := l.labels t
    ⟨h, e.trans (z.zone_pull r q h).symm⟩
  all := l.all
  off a x h := l.off a x (fun i u => (z.zone_pull r q u) ▸ h i u)

lemma right {v : P → LabeledDiagram c.boundaryPairs} {y : Substitution (c.constantColors P) d}
    (l : ∀ p, Realizes (v p) z p) (k : ∀ p, Realizes (v p) y p) :
    z = y := by
  have e : z.used = y.used :=
    Set.ext fun i => ((l P.point).mem i).symm.trans ((k P.point).mem i)
  have f (p i) (h : i ∈ z.used) (a : i ∈ y.used) :
      z.zone p h = y.zone p a :=
    let ⟨_, t⟩ := (l p).all h
    ((l p).box h t).symm.trans ((k p).box a t)
  refine Substitution.ext e f (fun p => ⟨c.sample, ?_⟩)
  suffices (z.applyTangles p c.sample).wire = (y.applyTangles p c.sample).wire from Tangle.same
      (by rw [this])
  funext x
  by_cases hx : ∀ i (h : i ∈ z.used), x ∉ (z.zone p h).core
  · rw [← (l p).off _ x hx, ← (k p).off _ x]
    exact fun i a => f p i (e.symm.subset a) a ▸ hx i _

  · push Not at hx
    obtain ⟨i, h, hx⟩ := hx
    have eq := f p i h (e.subset h)
    rw [z.read p _ h x hx, eq, y.read p _ _ x (eq ▸ hx)]

end Realizes

lemma labels_constant {ν : K → BoundaryPair} {w : P → LabeledDiagram ν}
    (v : (LabeledDiagram.plot ν).IsPlot w)
    (p q : P) :
    (w p).labels = (w q).labels :=
  (v.map (Topology.AffinePlot.Map.piece LabeledDiagram.labels_map)).globally P.cell p q

lemma of_fresh {ν : K → BoundaryPair} {w : P → LabeledDiagram ν}
    (v : (LabeledDiagram.plot ν).IsPlot w)
    (fresh : ∀ p, (w p).labels.Nodup) :
    ∃ (u : Set K) (m : SlotPlacements P u), (∀ p, (w p).slots = m.slots p) ∧
      ∀ p i g, g ∈ (w p).slotsOfLabel i ↔ ∃ h, m.slot ⟨i, h⟩ p = g := by
  let u := {i | i ∈ (w P.point).labels}
  have mem (i p) : i ∈ u ↔ ((w p).slotsOfLabel i).Nonempty := by
    rw [← LabeledDiagram.labels_mem, labels_constant v p P.point]
    rfl
  have sub (p i) : ((w p).slotsOfLabel i).Subsingleton := by
    refine (ncard_le_one ((w p).finite_slotsOfLabel i)).mp ?_
    rw [← LabeledDiagram.count]
    exact Multiset.nodup_iff_count_le_one.mp (fresh p) i
  choose g hg using fun (i : u) p => (mem i p).mp i.property
  have s (i : u) (p) : g i p ∈ (w p).slots := (w p).sub i (hg i p)
  have vi (i : u) : GridResolution.SlotFamily (g i) := by
    apply slotSetFamily_single
    rw [show (fun p => ({g i p} : Set Slot)) = fun p => (w p).slotsOfLabel i from
      funext fun p => Set.ext fun _ =>
        ⟨fun e => (mem_singleton_iff.mp e).symm ▸ hg i p, fun a => sub p i a (hg i p)⟩]
    exact (tile_iff.mp v).2 i

  have t (p i r) : r ∈ (w p).slotsOfLabel i ↔ ∃ h, g ⟨i, h⟩ p = r :=
    ⟨fun k => have h := (mem i p).mpr ⟨_, k⟩; ⟨h, sub p i (hg ⟨i, h⟩ p) k⟩,
      fun ⟨h, e⟩ => e ▸ hg ⟨i, h⟩ p⟩
  refine ⟨u, ⟨g, vi, ?_⟩, ?_, t⟩
  · intro p i j x a b
    have e := (w p).sep (s i p) (s j p) a b
    exact Subtype.ext ((w p).label_unique (e ▸ hg i p) (hg j p))
  · intro p
    ext r
    rw [(w p).mem_slots_iff r]
    constructor
    · rintro ⟨i, k⟩
      obtain ⟨h, e⟩ := (t p i r).mp k
      exact ⟨_, e⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, hg i p⟩

theorem exists_realization [Finite K] {w : P → LabeledDiagram c.boundaryPairs}
    (v : (LabeledDiagram.plot c.boundaryPairs).IsPlot w)
    (fresh : ∀ p, (w p).labels.Nodup)
    (x : LabelPair P) (tone : ∀ p, (w p).boundaryPair = Boundary.boundaryPair (boundary x p)) :
    ∃ f : x.Feasible, ∃ z : Substitution (c.constantColors P) ⟨x, f⟩, ∀ p, Realizes (w p) z p := by
  obtain ⟨u, m, s, t⟩ := of_fresh v fresh
  let a (i : u) p := (m.slot i p).box.productScale.push (c.sample i).wire
  have hue (i : u) p : (m.slot i p).boundaryPair = c.boundaryPairs i :=
    (w p).slot_boundary ((t p i _).mpr ⟨i.prop, rfl⟩)
  let H := m.fillSlots_diagramFamily (a := a) (tile_iff.mp v).1 s
    (fun i p => collarWires_print _ (c.sample i) (hue i p))
    (fun i => print_regular (m.slotFamily i).box (c.referenceFamily P i))
  let b : TangleFamily x := {
    get p := ⟨H.diagram p, congrArg Prod.fst (tone p), congrArg Prod.snd (tone p), rfl⟩
    isPlot := H.isPlot
  }

  let st p := (w p).wire
  let bp : SubstitutionData (c.constantColors P) ⟨x, b.feasible⟩ := {
    used := u
    boxPlacement p {i} h := (m.slot ⟨i, h⟩ p).box
    isPlot {i} h := (m.slotFamily ⟨i, h⟩).box
    apart p {i j} h k ne := disjoint_left.mpr fun {y} l r =>
      ne (congrArg Subtype.val (m.sep p ⟨i, h⟩ ⟨j, k⟩ y
        (BoxPlacement.core_body _ l) (BoxPlacement.core_body _ r)))
    inputs := c.referenceFamily P
    output := b
    read p {i} h _ hx := m.patch_on st a (p := p) (i := ⟨i, h⟩) hx
  }
  refine ⟨_, bp.substitution, fun p => ?_⟩
  refine ⟨?_, fun {i} h => ⟨_, (t p i _).mpr ⟨h, rfl⟩⟩, ?_⟩
  · intro i g r
    obtain ⟨h, rfl⟩ := (t p i g).mp r
    exact ⟨h, (bp.zone _ h).symm⟩
  · intro aa y hy
    rw [bp.substitution.vanishesOutside p aa (fun i => (bp.inputs i).get p) hy, bp.hit]
    exact (m.patch_off st a (fun i => by
      have k := hy i i.prop
      rw [bp.zone] at k
      exact k)).symm

structure Separated {b : K → Diagram.BoundaryFamily P} (z : Substitution b d) : Prop where
  safe (p) {i} (h : i ∈ z.used) : (z.zone p h).Safe
  sep (p) {i j} (h : i ∈ z.used) (k : j ∈ z.used) (x : BoxCoordinates) :
    x ∈ (z.zone p h).body → x ∈ (z.zone p k).body → i = j

structure Collared {b : K → Diagram.BoundaryFamily P} (z : Substitution b d) :
    Prop extends Separated z where
  near (p) {i} (h : i ∈ z.used) (x : BoxCoordinates) (hx : x ∈ (z.zone p h).body) :
    ∀ᶠ y in 𝓝 (p, x), ∀ a,
      (z.applyTangles y.1 a).wire y.2 = (z.zone y.1 h).productScale.push (a i).wire y.2

variable {z : Substitution (c.constantColors P) d}

def Separated.slotPlacements (s : Separated z) : SlotPlacements P z.used where
  slot i p := ⟨c.boundaryPairs i, z.zone p i.prop, s.safe p i.prop⟩
  slotFamily i := SlotFamily.mk (fun _ _ => rfl) (z.zone_isPlot i.prop)
  sep p i j x a b := Subtype.ext (s.sep p i.prop j.prop x a b)

lemma Realizes.separated {w : P → LabeledDiagram c.boundaryPairs} (l : ∀ p, Realizes (w p) z p) :
    Separated z where
  safe p {_} h :=
    let ⟨g, a⟩ := (l p).all h
    (l p).box h a ▸ g.safe
  sep p {i j} h k x a b := by
    obtain ⟨g, t⟩ := (l p).all h
    obtain ⟨f, u⟩ := (l p).all k

    rw [← (l p).box h t] at a
    rw [← (l p).box k u] at b
    exact (w p).label_unique ((w p).sep ((w p).sub i t) ((w p).sub j u) a b ▸ t) u

lemma Realizes.collared [Finite K] {w : P → LabeledDiagram c.boundaryPairs}
    (v : (LabeledDiagram.plot c.boundaryPairs).IsPlot w)
    (l : ∀ p, Realizes (w p) z p) : GridResolution.Collared z where
  toSeparated := separated l
  near p {i} h x hx := by
    let m := (separated l).slotPlacements
    let j : z.used := ⟨i, h⟩
    have g (r) : m.slot j r ∈ (w r).slots :=
      (w r).sub i (((l r).labels_iff ..).mpr ⟨rfl, h, rfl⟩)
    filter_upwards [(tile_iff.mp v).1.germ (m.slotFamily j) g hx,
      m.alone (i := j) hx] with y e k a
    by_cases t : y.2 ∈ (z.zone y.1 h).core
    · exact z.read y.1 a h y.2 t
    rw [← (l y.1).off a y.2 (fun i u => k t ⟨i, u⟩)]
    exact e.trans (collarWires_print (m.slot j y.1) (a i) rfl y.2 t)

theorem Collared.realizes [Finite K] (s : GridResolution.Collared z) :
    ∃ w : P → LabeledDiagram c.boundaryPairs, (LabeledDiagram.plot c.boundaryPairs).IsPlot w ∧
      (∀ p, (w p).boundaryPair = Boundary.boundaryPair (boundary d.boundaries p)) ∧ ∀ p,
        Realizes (w p) z p := by
  let m := s.toSeparated.slotPlacements
  let b := z.applyFamily (c.referenceFamily P)
  let st p := (b.get p).wire
  let a (i : z.used) p := (m.slot i p).box.productScale.push (c.sample i).wire
  have style : m.AgreesNearSlots a st :=
    fun p i x hx => (s.near p i.prop x hx).mono fun _ r => r c.sample
  have H := m.removeWires_diagramFamily (DiagramFamily.valid.mp b.isPlot) (fun p => (b.get p).empty)
    style (fun i p x hx => (collarWires_print (m.slot i p) (c.sample i) rfl x hx).symm)
  let w (p) : LabeledDiagram c.boundaryPairs := {
    toWiredDiagram := H.diagram p
    slotsOfLabel i := {g | ∃ h, m.slot ⟨i,h⟩ p = g}
    mem_slots_iff _ := ⟨fun ⟨i, e⟩ => ⟨i, i.prop, e⟩, fun ⟨_, _, e⟩ => ⟨_, e⟩⟩
    slot_boundary := by rintro _ _ ⟨_,rfl⟩; rfl
    label_unique := by
      rintro _ i j ⟨h, rfl⟩ ⟨k, e⟩
      exact congrArg Subtype.val (m.sep p ⟨i, h⟩ ⟨j, k⟩ _ (BoxPlacement.center _)
        (by rw [e]; exact BoxPlacement.center _))
  }

  refine ⟨w, tile_iff.mpr ⟨H, ?_⟩,
    fun p => Prod.ext (b.get p).bot_eq (b.get p).top_eq, ?_⟩
  · intro i
    by_cases h : i ∈ z.used
    · rw [show (fun p => (w p).slotsOfLabel i) = fun p => {m.slot ⟨i, h⟩ p} from
        funext fun _ => Set.ext fun _ =>
          ⟨fun ⟨_, e⟩ => e.symm, fun e => ⟨h, (mem_singleton_iff.mp e).symm⟩⟩]
      exact (m.slotFamily _).singleton
    · rw [show (fun p => (w p).slotsOfLabel i) = fun _ => ∅ from
        funext fun _ => eq_empty_of_forall_notMem fun _ t => h t.choose]
      exact SlotSetFamily.empty
  · intro p
    refine ⟨?_, fun {_} h => ⟨_, h, rfl⟩, ?_⟩
    · rintro _ _ ⟨h, rfl⟩
      exact ⟨h, rfl⟩
    · intro aa x hx
      rw [z.vanishesOutside p aa c.sample hx]
      exact m.patch_off st m.collarWires (fun i => hx i i.prop)

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
