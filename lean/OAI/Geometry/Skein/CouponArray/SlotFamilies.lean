import OAI.Geometry.Skein.CouponArray.LabeledGrids
import OAI.Geometry.Skein.CouponArray.Substitution
import OAI.Geometry.Skein.DiskDensity.Layouts

/-!
Local lifts of placements describe the slots of a diagram throughout a parameter family.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter plotFilter_iff)

open Diagram

variable {P Q : Topology.Prism}

lemma tendsto_prod_restriction {q : Cylinder.TestPlot P} (h : ContinuousOn q.r q.s)
    {u : q.P.X} (hu : u ∈ q.s)
    {X : Type} [TopologicalSpace X] {x : X} :
    Tendsto (fun z => (q.r z.1, z.2)) (fiberNhds q.s (u, x)) (𝓝 (q.r u, x)) :=
  ((h _ hu).comp continuousWithinAt_fst (fun _ => id)).prodMk continuousWithinAt_snd

def SlotSetFamily (g : P → Set Slot) :=
  ∀ᶠ q in Cylinder.plotFilter P.s, Diagram.SlotFamily q.P q.s (g ∘ q.r)

def SlotFamily (g : P → Slot) :=
  ∀ᶠ q in Cylinder.plotFilter P.s, Slot.IsFamily q.P q.s (g ∘ q.r)

lemma SlotSetFamily.empty : SlotSetFamily (fun _ : P => ∅) :=
  .of_forall fun _ => SlotFamily.empty

lemma SlotSetFamily.off {g : P → Set Slot} (h : SlotSetFamily g)
    {p : P} {x : BoxCoordinates} (k : SlotFamily.Clear (g p) x) :
    ∀ᶠ z in 𝓝 (p, x), SlotFamily.Clear (g z.1) z.2 := by
  apply DiskDensity.plotFilter_near
  filter_upwards [h] with q a y hy e
  subst p
  exact a.vanishesOutside hy k

lemma SlotFamily.gather {I : Type} [Finite I] {g : I → P → Slot}
    (h : ∀ i, GridResolution.SlotFamily (g i))
    (sep : ∀ p i j x, x ∈ (g i p).block → x ∈ (g j p).block → i = j) :
    SlotSetFamily (fun p => range (fun i => g i p)) := by
  unfold GridResolution.SlotFamily at h
  filter_upwards [eventually_all.mpr h]
  exact fun _ k => ⟨_, _, inferInstance, k, fun _ _ => rfl, fun _ _ => sep _⟩

lemma SlotFamily.singleton {g : P → Slot} (h : GridResolution.SlotFamily g) :
    SlotSetFamily (fun p => {g p}) := by
  filter_upwards [h] with q k
  exact ⟨Unit, _, inferInstance, fun _ => k, fun _ _ => range_const,
    fun _ _ _ _ _ _ _ => Subsingleton.elim ..⟩

lemma SlotFamily.box {g : P → Slot} (h : GridResolution.SlotFamily g) :
    BoxPlacement.plot.IsPlot (Slot.box ∘ g) := by
  apply BoxPlacement.valid_cover_iff.mpr
  filter_upwards [h]
  exact fun _ k => k.2

lemma SlotFamily.mk {g : P → Slot} (tone : ∀ p q, (g p).boundaryPair = (g q).boundaryPair)
    (h : BoxPlacement.plot.IsPlot (Slot.box ∘ g)) :
    GridResolution.SlotFamily g := by
  filter_upwards [BoxPlacement.valid_cover_iff.mp h]
  exact fun _ k => ⟨fun _ _ _ _ => tone _ _, k⟩

lemma SlotFamily.off {g : P → Slot} (h : GridResolution.SlotFamily g)
    {p : P} {x : BoxCoordinates} (k : x ∉ (g p).block) :
    ∀ᶠ z in 𝓝 (p, x), z.2 ∉ (g z.1).block := by
  apply DiskDensity.plotFilter_near
  filter_upwards [h] with q a y hy e
  subst p
  exact (a.2 y hy).vanishesOutside hy k

lemma slotSetFamily_single {g : P → Slot} (h : SlotSetFamily (fun p => {g p})) :
    GridResolution.SlotFamily g := by
  filter_upwards [h] with q k
  by_cases a : q.s.Nonempty
  · obtain ⟨u, hu⟩ := a
    obtain ⟨f, r, s, _⟩ := k.find hu (g := g (q.r u)) rfl
    have e : EqOn f (g ∘ q.r) q.s := fun _ hy => s _ hy
    constructor
    · intro x hx y hy
      rw [← e hx, ← e hy]
      exact r.1 x hx y hy
    · intro x hx
      have near : f =ᶠ[𝓝[q.s] x] g ∘ q.r :=
        mem_of_superset self_mem_nhdsWithin e
      exact ⟨(r.2 x hx).1.congr (near.fun_comp (fun a => a.box.productScale.horizontal)),
        (r.2 x hx).2.congr (near.fun_comp (fun a => a.box.productScale.vertical))⟩
  · exact ⟨fun _ hx => (a ⟨_, hx⟩).elim, fun _ hx => (a ⟨_, hx⟩).elim⟩

def DiagramFamily (v : P → DiagramData) :=
  ∀ᶠ q in Cylinder.plotFilter P.s, DiagramData.IsRegularFamily q.P q.s (v ∘ q.r)

namespace DiagramFamily

lemma valid {w : P → WiredDiagram} :
    WiredDiagram.plot.IsPlot w ↔ DiagramFamily (WiredDiagram.toDiagramData ∘ w) :=
  WiredDiagram.cover_iff P.cell

variable {v : P → DiagramData}

lemma good (h : DiagramFamily v) (p : P) : (v p).Regular := by
  obtain ⟨a, _, k, c⟩ := DiskDensity.plotFilter_cover h
  obtain ⟨q, hq, hp⟩ := c p
  rw [← DiskDensity.tileCoords_eq hp]
  exact (k q hq).good hp

def diagram (h : DiagramFamily v) (p : P) : WiredDiagram :=
  ⟨_, h.good p⟩

lemma isPlot (h : DiagramFamily v) : WiredDiagram.plot.IsPlot h.diagram := valid.mpr h

lemma bot (h : DiagramFamily v) : DiskConfig.plot.IsPlot (DiagramData.bot ∘ v) :=
  h.isPlot.map (Topology.AffinePlot.Map.piece WiredDiagram.bot_map)

lemma top (h : DiagramFamily v) : DiskConfig.plot.IsPlot (DiagramData.top ∘ v) :=
  h.isPlot.map (Topology.AffinePlot.Map.piece WiredDiagram.top_map)

lemma slotMembership (h : DiagramFamily v) : SlotSetFamily (DiagramData.slots ∘ v) := by
  filter_upwards [h]
  exact fun _ r => r.slotFamily

lemma pull (h : DiagramFamily v) (f : Q ⟶ P) : DiagramFamily (v ∘ f) :=
  valid.mp (h.isPlot.reindex (Topology.Prism.piecewiseLinear f))

variable {p : P} {x : BoxCoordinates}

lemma off (h : DiagramFamily v) (e : (v p).wire x = 0) :
    ∀ᶠ z in 𝓝 (p, x), (v z.1).wire z.2 = 0 := by
  apply DiskDensity.plotFilter_near
  filter_upwards [h] with q k y hy ey
  subst p
  exact (k.regularAt y hy x).vanishesOutside hy k.slotFamily e

lemma side (h : DiagramFamily v) (hx : 1 ≤ ‖x.1‖) :
    ∀ᶠ z in 𝓝 (p, x), (v z.1).wire z.2 = 0 := by
  apply DiskDensity.plotFilter_near
  filter_upwards [h]
  exact fun _ k _ hy _ => k.side _ hy x hx

lemma low (h : DiagramFamily v) (hx : x.2 ≤ -1) :
    ∀ᶠ z in 𝓝 (p, x), (v z.1).wire z.2 = straight (v z.1).bot.frame z.2 := by
  apply DiskDensity.plotFilter_near
  filter_upwards [h]
  exact fun _ k _ hy _ => k.low _ hy x hx

lemma high (h : DiagramFamily v) (hx : 1 ≤ x.2) :
    ∀ᶠ z in 𝓝 (p, x), (v z.1).wire z.2 = straight (v z.1).top.frame z.2 := by
  apply DiskDensity.plotFilter_near
  filter_upwards [h]
  exact fun _ k _ hy _ => k.high _ hy x hx

lemma collar (h : DiagramFamily v) (p : P) (x : BoxCoordinates) :
    ∀ᶠ z in 𝓝 (p, x, x), ∀ a ∈ (v z.1).slots,
      z.2.1 ∈ a.block → (v z.1).wire z.2.2 = a.collarWires z.2.2 := by
  apply DiskDensity.plotFilter_near
  filter_upwards [h]
  exact fun _ k _ hy _ => (k.regularAt _ hy x).collar

lemma germ (h : DiagramFamily v) {g : P → Slot} (r : GridResolution.SlotFamily g)
    (hg : ∀ p, g p ∈ (v p).slots)
    (hx : x ∈ (g p).block) :
    ∀ᶠ z in 𝓝 (p, x), (v z.1).wire z.2 = (g z.1).collarWires z.2 := by
  apply DiskDensity.plotFilter_near
  filter_upwards [h, r] with q k m y hy e
  have a : x ∈ (g (q.r y)).block := e.symm ▸ hx
  exact RegularAt.germ (k.regularAt y hy x) hy (g := g ∘ q.r) m (fun z _ => hg (q.r z)) a

def Regular (v : P → DiagramData) :=
  ∀ᶠ q in Cylinder.plotFilter P.s, ∀ y ∈ q.s, ∀ x, SlotFamily.Clear (v (q.r y)).slots x →
    RegularFamilyAt q.P smoothBox q.s (fun a => (v (q.r a)).wire) (y, x)

lemma regular (h : DiagramFamily v) : DiagramFamily.Regular v := by
  filter_upwards [h]
  exact fun _ k _ hy x => (k.regularAt _ hy x).regular

def SlotCollars (v : P → DiagramData) :=
  ∀ p x, ∀ᶠ z in 𝓝 (p, x, x), ∀ a ∈ (v z.1).slots,
    z.2.1 ∈ a.block → (v z.1).wire z.2.2 = a.collarWires z.2.2

structure BoundaryConditions (v : P → DiagramData) : Prop where
  bot : DiskConfig.plot.IsPlot (DiagramData.bot ∘ v)
  top : DiskConfig.plot.IsPlot (DiagramData.top ∘ v)
  side (p : P) (x : BoxCoordinates) : 1 ≤ ‖x.1‖ → (v p).wire x = 0
  low (p : P) (x : BoxCoordinates) : x.2 ≤ -1 →
    ∀ᶠ z in 𝓝 (p, x), (v z.1).wire z.2 = straight (v z.1).bot.frame z.2
  high (p : P) (x : BoxCoordinates) : 1 ≤ x.2 →
    ∀ᶠ z in 𝓝 (p, x), (v z.1).wire z.2 = straight (v z.1).top.frame z.2

lemma edge (h : DiagramFamily v) : BoundaryConditions v :=
  ⟨h.bot, h.top, fun _ _ hx => (h.side hx).self_of_nhds,
    fun _ _ => h.low, fun _ _ => h.high⟩

lemma mk (e : BoundaryConditions v) (m : SlotSetFamily (DiagramData.slots ∘ v))
    (r : DiagramFamily.Regular v)
    (c : SlotCollars v) : DiagramFamily v := by
  filter_upwards [DiskDensity.plotFilter_control, (DiskConfig.cover_iff P.cell).mp e.bot,
    (DiskConfig.cover_iff P.cell).mp e.top, m, r] with q h l u g k
  have w (y) (hy : y ∈ q.s) (x) : Diagram.RegularAt q.P q.s (fun a => (v (q.r a)).wire)
      (fun a => (v (q.r a)).slots) y x :=
    ⟨k y hy x, (tendsto_prod_restriction h hy).eventually (c _ x)⟩
  exact ⟨l, u, g, w,
    fun _ hy x hx => (w _ hy x).vanishesOutside hy g (e.side _ x hx),
    fun _ hy x hx => (tendsto_prod_restriction h hy).eventually (e.low _ x hx),
    fun _ hy x hx => (tendsto_prod_restriction h hy).eventually (e.high _ x hx)⟩

end DiagramFamily

lemma blank_outsideSlots (x : BoxCoordinates) : SlotFamily.Clear ∅ x :=
  fun _ h => h.elim

variable {K : Type} {ν : K → BoundaryPair}

lemma tile_cover {w : P → LabeledDiagram ν} :
    (LabeledDiagram.plot ν).IsPlot w ↔
    ∀ᶠ q in Cylinder.plotFilter P.s, LabeledDiagram.IsFamily q.P q.s (w ∘ q.r) :=
  valid_cover P.cell _ LabeledDiagram.IsFamily
    (fun _ _ => Iff.rfl) (fun h k => h.reparam k.smooth k.maps)

lemma constant_of_locallyConstant {X : Type} {f : P → X}
    (h : ∀ᶠ q in Cylinder.plotFilter P.s, ∀ y ∈ q.s, ∀ z ∈ q.s, f (q.r y) = f (q.r z)) :
    ∀ p r, f p = f r := by
  apply Topology.AffinePlot.IsPlot.globally _ P.cell
  refine (valid_cover P.cell _
    (fun _ s g => ∀ y ∈ s, ∀ z ∈ s, g y = g z) ?_ ?_).mpr h
  · refine fun s g => ⟨fun ⟨_, e⟩ _ hy _ hz => (e hy).trans (e hz).symm, fun k => ?_⟩
    obtain ⟨x, hx⟩ := s.nonempty
    exact ⟨g x, fun _ hy => k _ hy x hx⟩
  · exact fun g s _ hy _ hz => g _ (s.maps hy) _ (s.maps hz)

lemma SlotSetFamily.card {g : P → Set Slot} (h : SlotSetFamily g) (p r : P) :
    (g p).ncard = (g r).ncard := by
  refine constant_of_locallyConstant (f := Set.ncard ∘ g) ?_ p r
  filter_upwards [h]
  exact fun _ k _ hy _ hz => k.card hy hz

lemma tile_iff {w : P → LabeledDiagram ν} :
    (LabeledDiagram.plot ν).IsPlot w ↔
      DiagramFamily (fun p => (w p).toDiagramData) ∧ ∀ k, SlotSetFamily
        (fun p => (w p).slotsOfLabel k) := by
  rw [tile_cover]
  refine ⟨fun h => ⟨h.mono fun _ g => g.isRegularFamily, fun k => h.mono fun _ g => g.slotsOfLabel
        k⟩, ?_⟩
  rintro ⟨h, m⟩
  let s := ((w P.point).labels.toFinset : Set K)

  have fin : s.Finite := Finset.finite_toSet _
  have ne (p : P) (k) (hk : k ∉ s) : (w p).slotsOfLabel k = ∅ := by
    rw [← ncard_eq_zero ((w p).finite_slotsOfLabel k), (m k).card p P.point,
      ncard_eq_zero ((w P.point).finite_slotsOfLabel k), ← not_nonempty_iff_eq_empty,
      ← LabeledDiagram.labels_mem]
    exact fun t => hk (Multiset.mem_toFinset.mpr t)
  unfold SlotSetFamily at m
  filter_upwards [h, (eventually_all_finite fin).mpr (fun k _ => m k)] with q h r
  refine ⟨h, fun k => ?_⟩
  by_cases l : k ∈ s
  · exact r k l
  · exact SlotFamily.empty.congr (fun _ _ => ne _ k l)

variable {E : Type} {S : Type} [TopologicalSpace S]

scoped instance scaleSpace [TopologicalSpace E] : TopologicalSpace (Homothety E) :=
  .induced (fun a => (a.c, a.r)) inferInstance

scoped instance littleDiskTopology [NormedAddCommGroup E] : TopologicalSpace (LittleDisk E) :=
  .induced LittleDisk.toHomothety inferInstance

scoped instance warpSpace : TopologicalSpace ProductScale :=
  .induced (fun a => (a.horizontal, a.vertical)) inferInstance

scoped instance rectSpace : TopologicalSpace Diagram.BoxPlacement :=
  .induced (fun a => (a.disk, a.strip)) inferInstance

namespace Continuity

variable [NormedAddCommGroup E]

lemma scale_ind : IsInducing (fun a : Homothety E => (a.c, a.r)) := ⟨rfl⟩

lemma isInducing_toHomothety : IsInducing (LittleDisk.toHomothety (E := E)) := ⟨rfl⟩

lemma warp_ind : IsInducing (fun a : ProductScale => (a.horizontal, a.vertical)) := ⟨rfl⟩

lemma rect_ind : IsInducing (fun a : Diagram.BoxPlacement => (a.disk, a.strip)) := ⟨rfl⟩

lemma c : Continuous (Homothety.c (E := E)) := scale_ind.continuous.fst

lemma r : Continuous (Homothety.r (E := E)) := scale_ind.continuous.snd

lemma foot : Continuous ProductScale.horizontal := warp_ind.continuous.fst

lemma vertical : Continuous ProductScale.vertical := warp_ind.continuous.snd

lemma disk : Continuous BoxPlacement.disk := rect_ind.continuous.fst

lemma strip : Continuous BoxPlacement.strip := rect_ind.continuous.snd

lemma asScale : Continuous (LittleDisk.toHomothety (E := E)) := isInducing_toHomothety.continuous

lemma warp : Continuous BoxPlacement.productScale :=
  warp_ind.continuous_iff.mpr ((asScale.comp Continuity.disk).prodMk (asScale.comp strip))

variable [NormedSpace ℝ E]

lemma f {a : S → Homothety E} (h : Continuous a) {x : S → E} (k : Continuous x) :
    Continuous (fun s => (a s).f (x s)) :=
  (c.comp h).add ((r.comp h).smul k)

lemma lo : Continuous Homothety.lo := f continuous_id continuous_const

lemma hi : Continuous Homothety.hi := f continuous_id continuous_const

lemma wf {a : S → ProductScale} (h : Continuous a) {x : S → BoxCoordinates} (k : Continuous x) :
    Continuous (fun s => (a s).f (x s)) :=
  (f (foot.comp h) k.fst).prodMk (f (vertical.comp h) k.snd)

lemma inv : Continuous (fun a : Homothety E => a⁻¹) :=
  have i : Continuous (fun a : Homothety E => a.r⁻¹) := r.inv₀ (fun a => a.pos.ne')
  scale_ind.continuous_iff.mpr ((i.smul c.neg).prodMk i)

lemma winv : Continuous (fun a : ProductScale => a⁻¹) :=
  warp_ind.continuous_iff.mpr ((inv.comp foot).prodMk (inv.comp vertical))

lemma core {a : S → Homothety E} (h : Continuous a) {x : S → E} (k : Continuous x) :
    IsOpen {s | x s ∈ (a s).openBall} :=
  isOpen_lt (f (inv.comp h) k).norm continuous_const

lemma body {a : S → Homothety E} (h : Continuous a) {x : S → E} (k : Continuous x) :
    IsClosed {s | x s ∈ (a s).closedBall} :=
  isClosed_le (f (inv.comp h) k).norm continuous_const

lemma isOpen_mem_boxCore {a : S → Diagram.BoxPlacement} (h : Continuous a) {x : S → BoxCoordinates}
    (k : Continuous x) :
    IsOpen {s | x s ∈ (a s).core} :=
  (core (foot.comp (warp.comp h)) k.fst).inter
    (core (vertical.comp (warp.comp h)) k.snd)

lemma wall {a : S → Diagram.BoxPlacement} (h : Continuous a) {x : S → BoxCoordinates}
    (k : Continuous x) :
    IsClosed {s | x s ∈ (a s).body} :=
  (body (foot.comp (warp.comp h)) k.fst).inter
    (body (vertical.comp (warp.comp h)) k.snd)

variable [FiniteDimensional ℝ E]

lemma isPlot_disk_iff {a : P → LittleDisk E} :
    (LittleDisk.plot E).IsPlot a ↔
    ∀ᶠ q in Cylinder.plotFilter P.s,
      ∀ x ∈ q.s, Homothety.SmoothFamilyAt q.P (LittleDisk.toHomothety ∘ a ∘ q.r) q.s x :=
  valid_cover P.cell _ (fun R s g => ∀ x ∈ s, Homothety.SmoothFamilyAt R (LittleDisk.toHomothety ∘
        g) s x)
    (fun _ _ => Iff.rfl) (fun h k _ hx => (h _ (k.maps hx)).comp (k.smooth _ hx) hx (k.near _))

lemma continuous_of_diskPlot {a : P → LittleDisk E} (h : (LittleDisk.plot E).IsPlot a) :
    Continuous a :=
  isInducing_toHomothety.continuous_iff.mpr (scale_ind.continuous_iff.mpr (DiskDensity.plotFilter_ct
    ((isPlot_disk_iff.mp h).mono fun _ m _ hx =>
      ((m _ hx).c.continuous hx).prodMk ((m _ hx).r.continuous hx))))

lemma rect {a : P → Diagram.BoxPlacement} (h : BoxPlacement.plot.IsPlot a) : Continuous a :=
  rect_ind.continuous_iff.mpr ((continuous_of_diskPlot (BoxPlacement.valid.mp h).1).prodMk
      (continuous_of_diskPlot (BoxPlacement.valid.mp h).2))

end Continuity

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter plotFilter_iff)

open Diagram

def ContainsIntersectingSlots (r : Diagram.BoxPlacement) (G : Set Slot) :=
  ∀ g ∈ G, ∀ x ∈ r.body, x ∈ g.block → g ∈ range (Slot.put r)

namespace ContainsIntersectingSlots

def center (g : Slot) : BoxCoordinates := (g.box.disk.c, g.box.strip.c)

lemma put_center (r : Diagram.BoxPlacement) (a : Slot) :
    center (Slot.put r a) ∈ r.core := by
  refine ⟨(r.disk.openBall_f _).mpr ?_, (r.strip.openBall_f _).mpr ?_⟩
  · exact lt_of_lt_of_le (lt_add_of_pos_right _ a.box.disk.pos) a.box.disk.bound
  · exact lt_of_lt_of_le (lt_add_of_pos_right _ a.box.strip.pos) a.box.strip.bound

variable {n : ℕ} {T : OpenManifold n} {s : Set T.X}

private lemma continuous {r : T.X → Diagram.BoxPlacement}
    (h : ∀ x ∈ s, ProductScale.IsSmoothFamily T (BoxPlacement.productScale ∘ r) s x) :
    Continuous (s.domRestrict r) := by
  refine Continuity.rect_ind.continuous_iff.mpr (Continuous.prodMk
    (Continuity.isInducing_toHomothety.continuous_iff.mpr (Continuity.scale_ind.continuous_iff.mpr ?_))
    (Continuity.isInducing_toHomothety.continuous_iff.mpr (Continuity.scale_ind.continuous_iff.mpr ?_)))

  · let f (x) := ((r x).disk.c, (r x).disk.r)
    have k : ContinuousOn f s := fun x hx =>
      ((h x hx).horizontal.c.continuous hx).prodMk ((h x hx).horizontal.r.continuous hx)
    exact k.domRestrict
  · let f (x) := ((r x).strip.c, (r x).strip.r)
    have k : ContinuousOn f s := fun x hx =>
      ((h x hx).vertical.c.continuous hx).prodMk ((h x hx).vertical.r.continuous hx)
    exact k.domRestrict

variable {r : T.X → Diagram.BoxPlacement} {G : T.X → Set Slot}

private lemma trapped
    (motion : ∀ x ∈ s, ProductScale.IsSmoothFamily T (BoxPlacement.productScale ∘ r) s x)
    (pc : IsPreconnected s)
    (wild : ∀ x ∈ s, ContainsIntersectingSlots (r x) (G x))
    {g : T.X → Slot} (run : Slot.IsFamily T s g)
    (mem : ∀ x ∈ s, g x ∈ G x)
    {p : T.X} (hp : p ∈ s) (hp' : g p ∈ range (Slot.put (r p))) :
    ∀ x ∈ s, g x ∈ range (Slot.put (r x)) := by
  let f (x : T.X) := center (g x)
  have cf : ContinuousOn f s := fun x hx =>
    ((run.2 x hx).horizontal.c.continuous hx).prodMk ((run.2 x hx).vertical.c.continuous hx)
  let A := {x : s | f x ∈ (r x).body}
  have m {x : s} (hx : x ∈ A) : g x ∈ range (Slot.put (r x)) :=
    wild x x.prop _ (mem x x.prop) _ hx (BoxPlacement.center _)
  have cl : IsClopen A := by
    have e : A = {x : s | f x ∈ (r x).core} := by
      apply Set.ext; intro x
      refine ⟨fun h => ?_, fun h => BoxPlacement.core_body (r x) h⟩
      obtain ⟨a, ha⟩ := m h
      change center (g x) ∈ (r x).core
      rw [← ha]
      exact put_center ..
    exact ⟨Continuity.wall (continuous motion) cf.domRestrict,
      e.symm ▸ Continuity.isOpen_mem_boxCore (continuous motion) cf.domRestrict⟩
  have ne : A.Nonempty := by
    refine ⟨⟨p, hp⟩, ?_⟩
    change center (g p) ∈ (r p).body
    obtain ⟨a, ha⟩ := hp'
    rw [← ha]
    exact BoxPlacement.core_body _ (put_center ..)
  have := isPreconnected_iff_preconnectedSpace.mp pc
  have all : A = univ := cl.eq_univ ne
  exact fun x hx => m (x := ⟨x, hx⟩) (by rw [all]; trivial)

private lemma lift_once
    (motion : ∀ x ∈ s, ProductScale.IsSmoothFamily T (BoxPlacement.productScale ∘ r) s x)
    {g : T.X → Slot} (run : Slot.IsFamily T s g)
    (h : ∀ x ∈ s, g x ∈ range (Slot.put (r x))) :
    ∃ a, Slot.IsFamily T s a ∧ ∀ x ∈ s, Slot.put (r x) (a x) = g x := by
  let a (x) := if hx : x ∈ s then (h x hx).choose else g x
  have e (x) (hx : x ∈ s) : Slot.put (r x) (a x) = g x := by
    unfold a; rw [dite_eq_left hx]; exact (h x hx).choose_spec
  have tone (x) (hx : x ∈ s) : (a x).boundaryPair = (g x).boundaryPair :=
    by rw [← e x hx]; rfl
  refine ⟨a, ⟨fun _ hx _ hy => (tone _ hx).trans
    ((run.1 _ hx _ hy).trans (tone _ hy).symm), ?_⟩, e⟩
  intro x hx
  have eq : (fun y => (r y).productScale⁻¹ * (g y).box.productScale) =ᶠ[𝓝[s] x]
      (fun y => (a y).box.productScale) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← e y hy]
    rw [show (Slot.put (r y) (a y)).box.productScale = (r y).productScale *
        (a y).box.productScale from rfl]
    exact inv_mul_cancel_left ..
  have k := ((motion _ hx).inv hx).mul (run.2 _ hx)
  exact ⟨k.horizontal.congr (eq.fun_comp ProductScale.horizontal), k.vertical.congr
      (eq.fun_comp ProductScale.vertical)⟩

lemma slotSetFamily
    (motion : ∀ x ∈ s, ProductScale.IsSmoothFamily T (BoxPlacement.productScale ∘ r) s x)
    (pc : IsPreconnected s)
    (wild : ∀ x ∈ s, ContainsIntersectingSlots (r x) (G x)) (par : Diagram.SlotFamily T s G) :
    Diagram.SlotFamily T s (fun x => Slot.put (r x) ⁻¹' G x) := by
  obtain ⟨I, g, fin, run, atG, sep⟩ := par
  have mem (i x) (hx : x ∈ s) : g i x ∈ G x :=
    (atG _ hx).subset ⟨i, rfl⟩
  let A := {i | ∀ x ∈ s, g i x ∈ range (Slot.put (r x))}
  choose a ra e using fun i : A => lift_once motion (run i) i.property
  refine ⟨A, a, inferInstance, ra, ?_, ?_⟩
  · intro x hx
    apply Set.ext; intro b
    constructor
    · rintro ⟨i, rfl⟩
      change Slot.put (r x) (a i x) ∈ G x
      exact (e i x hx).symm ▸ mem i x hx
    · intro hb
      obtain ⟨i, hi⟩ := (atG _ hx).symm.subset hb
      have ok : i ∈ A :=
        trapped motion pc wild (run i) (mem i) hx ⟨b, hi.symm⟩
      exact ⟨⟨i, ok⟩, Slot.put_inj _ ((e _ _ hx).trans hi)⟩
  · intro x hx i j y u v
    refine Subtype.ext (sep x hx i j ((r x).productScale.f y) ?_ ?_)
    · rw [← e i x hx, Slot.block_put, ProductScale.inv_cancel]
      exact u
    · rw [← e j x hx, Slot.block_put, ProductScale.inv_cancel]
      exact v

end ContainsIntersectingSlots

lemma SlotSetFamily.descend {P : Topology.Prism} {r : P → Diagram.BoxPlacement} {G : P → Set Slot}
    (h : SlotSetFamily G)
    (motion : BoxPlacement.plot.IsPlot r) (wild : ∀ p, ContainsIntersectingSlots (r p) (G p)) :
    SlotSetFamily (fun p => Slot.put (r p) ⁻¹' G p) := by
  apply plotFilter_iff.mpr
  filter_upwards [plotFilter_iff.mp h,
    plotFilter_iff.mp (BoxPlacement.valid_cover_iff.mp motion)] with q mh mm z test
  obtain ⟨ρ, hρ, b, hb, e⟩ := test.factor
  have k := Cylinder.plotFilter_std (q := q) hρ
  rw [e]
  exact (ContainsIntersectingSlots.slotSetFamily (mm _ k) q.cell.convex.isPreconnected
    (fun _ _ => wild _) (mh _ k)).reparam hb.smooth hb.maps

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
