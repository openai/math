import OAI.Geometry.Skein.CouponArray.CommonRefinements

/-!
Admissibility away from the marked cuts persists near regular heights.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (plotFilter)

open Diagram

variable {P Q : Topology.Prism} {m : ℕ}

abbrev OutsideSlots (s : DiagramData) := SlotFamily.Clear s.slots

abbrev TransverseAt (t : WireFrame) (x : BoxCoordinates) := TransverseSlice.Regular smoothPlane t x

abbrev FiniteSlicesAt (t : WireFrame) (x : BoxCoordinates) :=
  TransverseSlice.LocallyFiniteSlice smoothPlane t x

def RegularHeight (s : DiagramData) (z : ℝ) := ∀ y, TransverseAt s.wire (y, z)

def FiniteSlices (s : DiagramData) := ∀ x, FiniteSlicesAt s.wire x

lemma AvoidsSlots.outsideSlots {s : DiagramData} {x : BoxCoordinates} (f : AvoidsSlots s x.2) :
    OutsideSlots s x :=
  fun g hg m => f g hg m.2

lemma VerticalSlice.regularHeight {v : P → DiagramData} (hv : DiagramFamily v) {p : P} {z}
    (h : VerticalSlice v p z) (f : AvoidsSlots (v p) z) : RegularHeight (v p) z := by
  intro y
  obtain ⟨m, k⟩ := h y
  exact TransverseSlice.Regular.eq_productFrame
    ((hv.diagram p).regular (f.outsideSlots (x := (y, z)))) k.self_of_nhds

def SharedEndpoint (c : SlabPartition P m) (z : ℝ) :=
  (∃ r ∈ c.labels, ∀ p, (r.base.get p).hi = z) ∧
  (∃ r ∈ c.labels, ∀ p, (r.base.get p).lo = z)

lemma SharedEndpoint.gap {c : SlabPartition P m} {z} (t : SharedEndpoint c z) (p) : Gap c p z :=
  let ⟨_, hr, e⟩ := t.1
  e p ▸ gap_hi hr p

lemma SharedEndpoint.pull {c : SlabPartition P m} {z} (t : SharedEndpoint c z) (f : Q ⟶ P) :
    SharedEndpoint (SlabPartition.pull f c) z := by
  obtain ⟨⟨r, hr, e⟩, ⟨s, hs, k⟩⟩ := t
  unfold SharedEndpoint; rw [SlabPartition.pull_labels]
  exact ⟨⟨_, mem_image_of_mem _ hr, fun _ => e _⟩, ⟨_, mem_image_of_mem _ hs, fun _ => k _⟩⟩

def CutsAreEndpoints (s : MarkedSubdivision P m) := ∀ z ∈ s.cuts, SharedEndpoint s.slabPartition z

lemma CutsAreEndpoints.pull {s : MarkedSubdivision P m} (h : CutsAreEndpoints s) (f : Q ⟶ P) :
    CutsAreEndpoints (s.pull f) :=
  fun z hz => (h z hz).pull f

lemma cutsAreEndpoints_empty (c : SlabPartition P m) : CutsAreEndpoints ⟨c,∅⟩ := fun _ h => h.elim

lemma CutsAreEndpoints.finite {s : MarkedSubdivision P m} (h : CutsAreEndpoints s) :
    s.cuts.Finite :=
  (s.slabPartition.finite.image (fun r => (r.base.get P.point).hi)).subset fun z hz =>
    let ⟨_, hr, e⟩ := (h z hz).1
    ⟨_, hr, e _⟩

lemma Continuity.range_scale (a : Height P) :
    Continuous (fun p => (a.get p).toHomothety) :=
  Continuity.asScale.comp (Continuity.continuous_of_diskPlot a.pp)

lemma gap_closed (c : SlabPartition P m) :
    IsClosed {q : P × ℝ | Gap c q.1 q.2} := by
  unfold Gap
  rw [ofPred_forall]
  apply isClosed_iInter
  intro r
  rw [ofPred_forall]
  apply isClosed_iInter
  intro _
  exact (Continuity.core ((Continuity.range_scale _).comp continuous_fst)
      continuous_snd).isClosed_compl

lemma SharedEndpoint.near {c : SlabPartition P m} {z} (t : SharedEndpoint c z) (p : P) :
    ∀ᶠ q in 𝓝 (p, z), Gap c q.1 q.2 → q.2 = z := by
  obtain ⟨⟨r, hr, e⟩, ⟨s, hs, k⟩⟩ := t
  filter_upwards [
    (isOpen_lt (Continuity.lo.comp ((Continuity.range_scale r.base).comp continuous_fst))
      continuous_snd).mem_nhds (show (r.base.get p).lo < z from
        (r.base.get p).lo_lt_hi.trans_eq (e p)),
    (isOpen_lt continuous_snd (Continuity.hi.comp ((Continuity.range_scale s.base).comp continuous_fst))
      ).mem_nhds (show z < (s.base.get p).hi from
        (k p).symm.trans_lt (s.base.get p).lo_lt_hi)] with q l h g

  rcases lt_trichotomy q.2 z with lt|eq|gt
  · exact (g r hr (by rw [Homothety.openBall_real, e]; exact ⟨l, lt⟩)).elim
  · exact eq
  · exact (g s hs (by rw [Homothety.openBall_real, k]; exact ⟨gt, h⟩)).elim

lemma CutsAreEndpoints.closed {s : MarkedSubdivision P m} (h : CutsAreEndpoints s) :
    IsClosed {q : P × ℝ | Gap s.slabPartition q.1 q.2 ∧ q.2 ∉ s.cuts} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨p, z⟩ n
  by_cases g : Gap s.slabPartition p z
  · have pin : z ∈ s.cuts := by_contra fun k => n ⟨g, k⟩
    exact ((h _ pin).near p).mono fun _ e m => m.2 ((e m.1).symm ▸ pin)
  · exact mem_of_superset
      ((gap_closed s.slabPartition).isOpen_compl.mem_nhds g)
      (fun _ k m => k m.1)

def CollaredCriterion (atomic : Prop) : GridCriterion where
  base _ := True
  test i v s := CutsAreEndpoints s ∧ Admissible atomic v s.slabPartition i
  pull r _ _ _ _ k := ⟨k.1.pull r, k.2.pull r⟩

def FiniteCriterion (atomic : Prop) : GridCriterion :=
  { CollaredCriterion atomic with base := FiniteSlices }

structure AdmissibleOffCuts (atomic : Prop) (i : Fin m) (v : P → DiagramData)
    (s : MarkedSubdivision P m) :
    Prop where
  cutsAreEndpoints : CutsAreEndpoints s
  coversSlabs : CoversSlabs atomic v s.slabPartition i
  avoidsSlots (p z) : Gap s.slabPartition p z → AvoidsSlots (v p) z
  regularHeight (p z) : Gap s.slabPartition p z → RegularHeight (v p) z
  verticalSlice (p z) : Gap s.slabPartition p z → z ∉ s.cuts → VerticalSlice v p z

variable {atomic : Prop} {i : Fin m} {v : P → DiagramData} {s : MarkedSubdivision P m}

lemma AdmissibleOffCuts.pull (h : AdmissibleOffCuts atomic i v s) (r : Q ⟶ P) :
    AdmissibleOffCuts atomic i (v ∘ r) (s.pull r) where
  cutsAreEndpoints := h.cutsAreEndpoints.pull r
  coversSlabs := h.coversSlabs.pull r
  avoidsSlots _ _ g := h.avoidsSlots _ _ ((gap_pull ..).mp g)
  regularHeight _ _ g := h.regularHeight _ _ ((gap_pull ..).mp g)
  verticalSlice _ _ g n y := LocallyVertical.pull (t := DiagramData.wire ∘ v) (Continuity.prism r)
    (h.verticalSlice _ _ ((gap_pull ..).mp g) n y)

lemma admissibleOffCuts (scene : DiagramFamily v)
    (t : CutsAreEndpoints s) (h : Admissible atomic v s.slabPartition i) :
    AdmissibleOffCuts atomic i v s :=
  ⟨t, h.coversSlabs, h.avoidsSlots,
    fun p z g => VerticalSlice.regularHeight scene (h.verticalSlice _ _ g) (h.avoidsSlots p z g),
    fun _ _ g _ => h.verticalSlice _ _ g⟩

lemma AdmissibleOffCuts.admissible (h : AdmissibleOffCuts atomic i v s)
    (e : ∀ p, ∀ z ∈ s.cuts, VerticalSlice v p z) :
    Admissible atomic v s.slabPartition i :=
  ⟨h.coversSlabs, h.avoidsSlots, fun p z g => by
    by_cases m : z ∈ s.cuts
    · exact e p z m
    · exact h.verticalSlice p z g m⟩

def MarkedCriterion (atomic : Prop) : GridCriterion where
  base := FiniteSlices
  test := AdmissibleOffCuts atomic
  pull r _ _ _ _ k := k.pull r

lemma CollaredCriterion.resolves [Topology.PrismDescent.Descent] {K : Type} {ν : K → BoundaryPair}
    (w : (CollaredCriterion atomic).Resolves ν) :
    Resolves atomic ν :=
  GridCriterion.resolves w (fun _ => trivial) (fun h => h.2) (fun h => ⟨cutsAreEndpoints_empty _,
        h⟩)

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

/-! Local tracking of slots. -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (plotFilter)

open Diagram

variable {P Q : Topology.Prism} {G : P → Set Slot} {p : P}

structure LocalSlot (G : P → Set Slot) (p : P) (f : P → Slot) : Prop where
  member : ∀ᶠ q in 𝓝 p, f q ∈ G q
  locally_constant_boundary : ∀ᶠ q in 𝓝 p, (f q).boundaryPair = (f p).boundaryPair
  continuous : ContinuousAt (Slot.box ∘ f) p

lemma core_center (g : Slot) : ContainsIntersectingSlots.center g ∈ g.box.core :=
  ⟨by change g.box.disk.c ∈ _; rw [Homothety.mem_openBall,sub_self,norm_zero]; exact Homothety.pos _,
    by change g.box.strip.c ∈ _; rw [Homothety.mem_openBall,sub_self,norm_zero]; exact Homothety.pos _⟩

lemma eventually_mem_core {r : Diagram.BoxPlacement} {x : BoxCoordinates} (h : x ∈ r.core) :
    ∀ᶠ a in 𝓝 r, x ∈ a.core :=
  (Continuity.isOpen_mem_boxCore continuous_id continuous_const).mem_nhds h

lemma eventually_notMem_body {r : Diagram.BoxPlacement} {x : BoxCoordinates} (h : x ∉ r.body) :
    ∀ᶠ a in 𝓝 r, x ∉ a.body :=
  (Continuity.wall continuous_id continuous_const).isOpen_compl.mem_nhds h

lemma continuousOn_slotBox {n : ℕ} {A : OpenManifold n} {s : Set A.X} {g : A.X → Slot}
    (m : Slot.IsFamily A s g) :
    ContinuousOn (Slot.box ∘ g) s := by
  intro x hx
  refine Continuity.rect_ind.tendsto_nhds_iff.mpr (Tendsto.prodMk_nhds
    (Continuity.isInducing_toHomothety.tendsto_nhds_iff.mpr (Continuity.scale_ind.tendsto_nhds_iff.mpr ?_))
    (Continuity.isInducing_toHomothety.tendsto_nhds_iff.mpr (Continuity.scale_ind.tendsto_nhds_iff.mpr ?_)))
  · exact ((m.2 x hx).horizontal.c.continuous hx).prodMk ((m.2 x hx).horizontal.r.continuous hx)
  · exact ((m.2 x hx).vertical.c.continuous hx).prodMk ((m.2 x hx).vertical.r.continuous hx)

lemma panel_near {f : P → Prop}
    (h : ∀ᶠ r in Cylinder.plotFilter P.s, ∀ x ∈ r.s, r.r x = p →
      ∀ᶠ y in 𝓝[r.s] x, f (r.r y)) :
    ∀ᶠ q in 𝓝 p, f q := by
  have k : ∀ᶠ z in 𝓝 (p, ()), f z.1 := by
    apply DiskDensity.plotFilter_near
    filter_upwards [h] with r k x hx e
    have g : Tendsto Prod.fst (𝓝[Prod.fst ⁻¹' r.s] (x, ())) (𝓝[r.s] x) :=
      continuousWithinAt_fst.tendsto_nhdsWithin (fun _ => id)
    exact g.eventually (k x hx e)
  exact ((continuous_id.prodMk continuous_const).tendsto p).eventually k

namespace SlotSetFamily

lemma finite (h : SlotSetFamily G) (p) : (G p).Finite := by
  obtain ⟨_, _, m, k⟩ := DiskDensity.plotFilter_cover h
  obtain ⟨q, hq, hp⟩ := k p
  rw [← DiskDensity.tileCoords_eq hp]
  exact (m q hq).finite hp

lemma sep (h : SlotSetFamily G) {g a} (hg : g ∈ G p) (ha : a ∈ G p) {x}
    (i : x ∈ g.block) (j : x ∈ a.block) : g = a := by
  obtain ⟨_, _, m, k⟩ := DiskDensity.plotFilter_cover h
  obtain ⟨q, hq, hp⟩ := k p
  rw [← DiskDensity.tileCoords_eq hp] at hg ha
  exact (m q hq).sep hp hg ha i j

lemma lower (h : SlotSetFamily G) {g} (hg : g ∈ G p)
    {U} (n : U ∈ 𝓝 g.box) :
    ∀ᶠ q in 𝓝 p, ∃ a ∈ G q, ContainsIntersectingSlots.center g ∈ a.block ∧
      a.boundaryPair = g.boundaryPair ∧ a.box ∈ U := by
  apply panel_near
  filter_upwards [h] with r k x hx e
  subst p
  obtain ⟨a, m, i, rfl⟩ := k.find hx hg
  have c : Tendsto (Slot.box ∘ a) (𝓝[r.s] x) (𝓝 (a x).box) :=
    continuousOn_slotBox m x hx
  filter_upwards [self_mem_nhdsWithin, c n, c.eventually (eventually_mem_core (core_center (a x)))]
    with y hy k w
  exact ⟨a y, i y hy, BoxPlacement.core_body _ w, m.1 y hy x hx, k⟩

lemma localSlot (h : SlotSetFamily G) {g} (hg : g ∈ G p) :
    ∃ f, LocalSlot G p f ∧ f p = g := by
  have : Nonempty Slot := ⟨g⟩
  let f (q : P) := Classical.epsilon fun a =>
    a ∈ G q ∧ ContainsIntersectingSlots.center g ∈ a.block
  have e (q : P) {a} (ha : a ∈ G q) (k : ContainsIntersectingSlots.center g ∈ a.block) :
      f q = a := by
    have w : f q ∈ G q ∧ ContainsIntersectingSlots.center g ∈ (f q).block :=
      Classical.epsilon_spec (show ∃ a ∈ G q, ContainsIntersectingSlots.center g ∈ a.block from ⟨a, ha, k⟩)
    exact h.sep w.1 ha w.2 k
  have ep := e p hg g.box.center
  refine ⟨f, ⟨?_, ?_, ?_⟩, ep⟩
  · filter_upwards [h.lower hg univ_mem] with q ⟨_, ha, k, _⟩
    rwa [e q ha k]

  · filter_upwards [h.lower hg univ_mem] with q ⟨_, ha, k, m, _⟩
    rwa [e q ha k, ep]
  · change Tendsto _ _ (𝓝 (f p).box)
    rw [ep]
    intro U n
    change ∀ᶠ q in 𝓝 p, (f q).box ∈ U
    filter_upwards [h.lower hg n] with q ⟨_, ha, k, _, m⟩
    change (f q).box ∈ U
    rwa [e q ha k]

lemma pull (h : SlotSetFamily G) (r : Q ⟶ P) : SlotSetFamily (G ∘ r) := by
  unfold SlotSetFamily
  have k := (Cylinder.plotFilter_reindex (Topology.Prism.piecewiseLinear r)).eventually h
  exact k

lemma localSlot_isFamily (h : SlotSetFamily G) {x : BoxCoordinates} {f : P → Slot}
    (slot : ∀ q, f q ∈ G q)
    (w : ∀ q, x ∈ (f q).box.core)
    (t : ∀ q q', (f q).boundaryPair = (f q').boundaryPair) :
    GridResolution.SlotFamily f := by
  filter_upwards [h] with r m
  refine ⟨fun _ _ _ _ => t .., ?_⟩
  intro y hy
  obtain ⟨a, k, i, e⟩ := m.find hy (slot (r.r y))
  have p : x ∈ (a y).box.core := by rw [e]; exact w _
  have near : a =ᶠ[𝓝[r.s] y] f ∘ r.r := by
    filter_upwards [((continuousOn_slotBox k y hy).tendsto.eventually (eventually_mem_core p)),
      self_mem_nhdsWithin] with z p hz
    exact h.sep (i z hz) (slot _) (BoxPlacement.core_body _ p) (BoxPlacement.core_body _ (w _))
  exact ⟨(k.2 y hy).1.congr (near.fun_comp (fun g => g.box.productScale.horizontal)),
    (k.2 y hy).2.congr (near.fun_comp (fun g => g.box.productScale.vertical))⟩

end SlotSetFamily

namespace LocalSlot
variable {f g : P → Slot}

lemma mem (h : LocalSlot G p f) : f p ∈ G p := h.member.self_of_nhds

lemma center (h : LocalSlot G p f) :
    ∀ᶠ q in 𝓝 p, ContainsIntersectingSlots.center (f p) ∈ (f q).box.core :=
  h.continuous.eventually (eventually_mem_core (core_center _))

lemma cuts (h : LocalSlot G p f) (m : SlotSetFamily G) :
    ∀ᶠ r in nearCuts p, GridResolution.SlotFamily (f ∘ r.arrow) := by
  filter_upwards [nearCut h.member, nearCut h.center, nearCut h.locally_constant_boundary]
  exact fun _ i w e => (m.pull _).localSlot_isFamily i w (fun _ _ => (e _).trans (e _).symm)

lemma stable (h : LocalSlot G p f) (k : LocalSlot G p g) (m : SlotSetFamily G) :
    ∀ᶠ q in 𝓝 p, f q = g q ↔ f p = g p := by
  by_cases e : f p = g p
  · filter_upwards [h.member, k.member, h.center, k.center] with _ i j w v
    rw [e] at w
    exact ⟨fun _ => e, fun _ => m.sep i j (BoxPlacement.core_body _ w) (BoxPlacement.core_body _ v)⟩
  · have w : ContainsIntersectingSlots.center (f p) ∉ (g p).block :=
      fun x => e (m.sep h.mem k.mem (f p).box.center x)
    filter_upwards [h.center, k.continuous.eventually (eventually_notMem_body w)] with q i n
    exact ⟨fun eq => False.elim (n (by rw [comp_apply, ← eq]; exact BoxPlacement.core_body _ i)),
      fun eq => (e eq).elim⟩

end LocalSlot

lemma SlotSetFamily.cover (m : SlotSetFamily G) (f : G p → P → Slot)
    (h : ∀ i, LocalSlot G p (f i)) (k : ∀ i, f i p = i.val) :
    ∀ᶠ q in 𝓝 p, range (fun i => f i q) = G q := by
  have : Finite (G p) := m.finite p
  filter_upwards [eventually_all.mpr (fun i => (h i).member),
    eventually_all.mpr (fun i => eventually_all.mpr fun j => (h i).stable (h j) m)]
    with q r s
  refine eq_of_subset_of_ncard_le (by rintro _ ⟨i, rfl⟩; exact r i) ?_ (m.finite q)
  have inj : Injective (fun i => f i q) := by
    intro i j e
    apply Subtype.ext
    rw [← k, ← k]
    exact (s i j).mp e
  rw [m.card q p, ncard_range_of_injective inj]
  simp

lemma SlotSetFamily.eventually_forall_slots (m : SlotSetFamily G) {I : Type} {l : Filter I} {q : I → P}
    {s : I → Slot → Prop} (t : Tendsto q l (𝓝 p))
    (h : ∀ f, LocalSlot G p f → ∀ᶠ i in l, s i (f (q i))) :
    ∀ᶠ i in l, ∀ g ∈ G (q i), s i g := by
  choose f a b using fun g : G p => m.localSlot g.property
  have : Finite (G p) := m.finite p
  filter_upwards [t.eventually (m.cover f a b),
    eventually_all.mpr (fun g => h _ (a g))] with i e k
  rw [← e]
  rintro _ ⟨g, rfl⟩; exact k g

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (plotFilter)

open Diagram

section
variable {S : Type} [TopologicalSpace S] {K : Set S}

lemma confine (k : IsCompact K) {I : Type} {l : Filter I} {w : I → S → Prop}
    (h : ∀ x ∈ K, ∀ᶠ r in l ×ˢ 𝓝 x, w r.1 r.2) :
    ∀ᶠ i in l, ∀ x ∈ K, w i x := by
  have b (x : K) : ∃ V ∈ 𝓝 x.val, ∀ᶠ i in l, ∀ y ∈ V, w i y := by
    obtain ⟨_, hl, V, hv, e⟩ := mem_prod_iff.mp (h _ x.prop)
    exact ⟨V, hv, Eventually.mono hl fun i hi y hy => @e (i, y) ⟨hi, hy⟩⟩
  choose V hv e using b
  obtain ⟨t, r⟩ := k.elim_nhds_subcover' (fun x h => V ⟨x, h⟩) (fun x h => hv ⟨x, h⟩)
  filter_upwards [(eventually_all_finite t.finite_toSet).mpr (fun x _ => e x)]
    with i a x hx
  obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp (r hx)
  exact a y hy x h

end

def closedDisk : Set Plane := {y | ‖y‖ ≤ 1}

lemma compact_court : IsCompact closedDisk := by
  rw [show GridResolution.closedDisk = Metric.closedBall 0 1 by ext; simp [GridResolution.closedDisk]]
  exact isCompact_closedBall ..

variable {P : Topology.Prism} {x : BoxCoordinates}

lemma straight_transverseAt (c : DiskConfig) : TransverseAt (straight c.frame) x :=
  TransverseSlice.Regular.productFrame_of_regularFrame (c.regular _)

lemma straight_finiteSlices (c : DiskConfig) : FiniteSlicesAt (straight c.frame) x :=
  (straight_transverseAt c).finite (c.regular_vertical x)

lemma collarWires_z (g : Slot) (z : ℝ) :
    ∃ c : DiskConfig, ∀ y, g.collarWires (y, z) = straight c.frame (y, z) := by
  rcases le_or_gt z g.box.strip.lo with l|l
  · exact ⟨_, fun _ => g.collarWires_low l⟩
  rcases le_or_gt g.box.strip.hi z with k|k
  · exact ⟨_, fun _ => g.collarWires_high k⟩
  refine ⟨DiskConfig.vac, fun y => ?_⟩
  change _ = straight (0 : DiskFrame) _
  rw [map_zero]
  exact g.collarWires_gap l k

lemma collarWires_transverseAt (g : Slot) : TransverseAt g.collarWires x :=
  let ⟨c, e⟩ := collarWires_z g x.2
  (straight_transverseAt c).congr (e x.1).symm

lemma collarWires_finiteSlices (g : Slot) : FiniteSlicesAt g.collarWires x := by
  obtain ⟨c, e⟩ := collarWires_z g x.2
  filter_upwards [straight_finiteSlices (x := x) c] with ⟨y, z⟩ k n m
  refine ⟨?_, collarWires_transverseAt g⟩
  change z ≠ x.2
  rintro rfl
  exact (k n (show straight c.frame (y, x.2) ≠ 0 from (e y) ▸ m)).1 rfl

namespace DiagramFamily

variable {v : P → DiagramData} (h : DiagramFamily v) {p : P}
include h

lemma collarWires {f : P → Slot} (a : LocalSlot (DiagramData.slots ∘ v) p f) (b : x ∈ (f p).block) :
    ∀ᶠ r in 𝓝 (p, x), (v r.1).wire r.2 = (f r.1).collarWires r.2 := by
  let y := (f p).box.productScale⁻¹.f x
  have ct : ContinuousAt (fun g : Diagram.BoxPlacement => g.productScale.f y) (f p).box :=
    (Continuity.wf Continuity.warp continuous_const).continuousAt
  have k : Tendsto (fun r => ((f r).box.productScale.f y)) (𝓝 p) (𝓝 x) := by
    have u : Tendsto (fun g : Diagram.BoxPlacement => g.productScale.f y) (𝓝 (f p).box) (𝓝 x) :=
      (show (f p).box.productScale.f y = x from ProductScale.f_inv ..) ▸ ct
    exact u.comp a.continuous
  have t := continuous_fst.tendsto (p, x)
  filter_upwards [t.eventually a.member,
    (t.prodMk_nhds ((k.comp t).prodMk_nhds (continuous_snd.tendsto (p, x)))).eventually
      (h.collar p x)]
  exact fun r m e => e _ m ((mem_f_body ..).mpr ((mem_back_body ..).mp b))

lemma finiteSlices_of_occupied (n : ¬ OutsideSlots (v p) x) : FiniteSlicesAt (v p).wire x := by
  unfold OutsideSlots SlotFamily.Clear at n
  push Not at n
  obtain ⟨g, hg, b⟩ := n
  exact (collarWires_finiteSlices g).congr ((h.diagram p).collar hg b).symm

lemma near_balance (r : TransverseAt (v p).wire x) :
    ∀ᶠ z in 𝓝 (p, x), TransverseAt (v z.1).wire z.2 := by
  by_cases c : OutsideSlots (v p) x
  · apply DiskDensity.plotFilter_near
    filter_upwards [h.regular] with q k y hy e
    subst p
    exact r.near (k y hy x c) hy
  · unfold OutsideSlots SlotFamily.Clear at c
    push Not at c
    obtain ⟨g, hg, b⟩ := c
    obtain ⟨f, a, rfl⟩ := h.slotMembership.localSlot hg
    exact (h.collarWires a b).mono fun _ e => (collarWires_transverseAt _).congr e.symm

omit h in
lemma near_plane {z} {b : P → BoxCoordinates → Prop}
    (k : ∀ y, ∀ᶠ r in 𝓝 (p, y, z), b r.1 r.2)
    (side : ∀ q x, 1 < ‖x.1‖ → b q x) :
    ∀ᶠ r in 𝓝 (p, z), ∀ y, b r.1 (y, r.2) := by
  have e : ∀ᶠ r in 𝓝 (p, z), ∀ y ∈ GridResolution.closedDisk, b r.1 (y, r.2) := by
    apply confine (w := fun (r : P × ℝ) y => b r.1 (y, r.2)) compact_court
    intro y _
    rw [← nhds_prod_eq]
    exact ((continuous_fst.fst.prodMk
      (continuous_snd.prodMk continuous_fst.snd)).tendsto ((p, z), y)).eventually (k y)

  filter_upwards [e] with r g y
  exact (le_or_gt ‖y‖ 1).elim (fun l => g y l) (side r.1 (y, r.2))

lemma near_regularHeight {z} (e : RegularHeight (v p) z) :
    ∀ᶠ r in 𝓝 (p, z), RegularHeight (v r.1) r.2 :=
  near_plane (b := fun q y => TransverseAt (v q).wire y)
    (fun y => h.near_balance (e y))
    (fun _ y g => TransverseSlice.Regular.off (fun n => n ((h.diagram _).side (x := y) g.le)))

lemma near_verticalSlice {z} (e : VerticalSlice v p z) :
    ∀ᶠ r in 𝓝 (p, z), VerticalSlice v r.1 r.2 :=
  near_plane (fun y => (e y).eventually) (fun _ _ l => h.locallyVertical_side l.le)

lemma near_avoidsSlots {z} (e : AvoidsSlots (v p) z) :
    ∀ᶠ r in 𝓝 (p, z), AvoidsSlots (v r.1) r.2 := by
  filter_upwards [near_plane (b := fun q => OutsideSlots (v q)) (p := p) (z := z)
    (fun y => h.slotMembership.off (x := (y, z)) e.outsideSlots)
    (fun _ _ l g _ b => l.not_ge (g.box.disk.fits_closedBall b.1))] with r k g hg b
  exact k g.box.disk.c g hg ⟨Homothety.center _, b⟩

lemma critical (f : FiniteSlices (v p)) :
    {z | ¬ RegularHeight (v p) z}.Finite := by
  refine ((TransverseSlice.finite_critical (Y := smoothPlane) (w := (v p).wire) (compact_court.prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) (fun x _ => f x)).image Prod.snd).subset ?_
  intro z n
  change ¬ RegularHeight (v p) z at n
  have hz : z ∈ Ioo (-1 : ℝ) 1 := by
    by_contra l
    exact n (VerticalSlice.regularHeight h (h.verticalSlice_end p l) (avoidsSlots_end _ l))
  obtain ⟨y, r⟩ := not_forall.mp n
  exact ⟨(y, z), ⟨⟨le_of_not_ge fun l =>
    r (TransverseSlice.Regular.off fun k => k ((h.diagram p).side (x := (y, z)) l)),
    Ioo_subset_Icc_self hz⟩, r⟩, rfl⟩

lemma finite_support_slice (f : FiniteSlices (v p)) (z : ℝ) :
    {y | (v p).wire (y,z) ≠ 0}.Finite :=
  (TransverseSlice.finite_supp compact_court z (fun _ _ => f _)).subset fun y k =>
    ⟨le_of_not_ge fun l => k ((h.diagram p).side (x := (y, z)) l), k⟩

end DiagramFamily

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
