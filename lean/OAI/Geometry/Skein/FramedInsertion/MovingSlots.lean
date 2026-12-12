import OAI.Geometry.Skein.FramedInsertion.BoxWalls
import OAI.Geometry.Skein.WeightedTangle.PortGerms

/-!
Compatible boundary coordinates extend to moving insertion slots inside a cylinder.
-/

namespace OAI.Geometry.Skein.FramedInsertion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein TangleCategory FramedFamily PhasedTangle WeightedTangle

namespace DiskCylinders

variable {X I : Type} {M : Manifold.Collars.CollaredPiece 2} {k l : ℕ} {A : OpenManifold k}
  {s : Set A.X}

abbrev CylinderMap (X : Type) (M : Manifold.Collars.CollaredPiece 2) :=
  X → PortCoordinates → M.inside.X

abbrev fitted (f : CylinderMap X M) (p : X) := f p ∘ interiorCoords

structure EmbedsCylinder (A : OpenManifold k) (s : Set A.X) (f : CylinderMap A.X M) : Prop where
  fiber (p) : p ∈ s → ∀ z ∈ K, FiberwiseDiffeoAt A PortSpace (Inner M) (uncurry f) s (p, z)
  inj (p) : p ∈ s → InjOn (f p) K
  pos (p) : p ∈ s → Manifold.Orientation.PreservesOrientation Manifold.Collars.planeCylinder.inside.orientation M.inside.orientation (fitted f p)

abbrev block (f : CylinderMap X M) (p : X) := f p '' K

abbrev boxImage (s : Set X) (f : CylinderMap X M) :=
  «over» (uncurry f) '' (s ×ˢ K)

abbrev copy (f : CylinderMap X M) (w : X → FrameField M) (p : X) :=
  pullFrame PortSpace (f p) (w p)

/-- Match a slot placement on actual parameter range. -/
abbrev RealizesEmbedding (s : Set X) (f : CylinderMap X M)
    (d : X → Embedding Manifold.Collars.planeCylinder M) :=
  ∀ p ∈ s, (d p).f = fitted f p

section
variable {f : CylinderMap A.X M} {d : A.X → Embedding Manifold.Collars.planeCylinder M}
  {p : A.X} {w : A.X → FrameField M} {t : WeightedTangle.Boundary Manifold.Collars.planeCylinder}

def EmbedsCylinder.slot (h : EmbedsCylinder A s f) (hp : p ∈ s) :
    Embedding Manifold.Collars.planeCylinder M where
  f := fitted f p
  preservesOrientation := h.pos p hp
  inj := fun _ _ e => interiorCoords_inj (h.inj p hp (interiorCoords_mem _) (interiorCoords_mem _) e)

lemma EmbedsCylinder.realizesEmbedding (h : EmbedsCylinder A s f) (ns : s.Nonempty) :
    ∃ d, RealizesEmbedding s f d :=
  let ⟨ρ, r⟩ := exists_retract ns
  ⟨fun p => h.slot (ρ p).prop, fun _ hp => congrArg (fitted f) (r.fix hp)⟩

lemma EmbedsCylinder.core_fit (h : EmbedsCylinder A s f) (hp : p ∈ s) :
    core (copy f w p) = pullFrame Box (fitted f p) (w p) :=
  funext fun z => (interiorCoords_localDiffeoAt z).smoothAt.pullFrame_comp
    (h.fiber p hp _ (interiorCoords_mem z)).localDiffeoAt.smoothAt _

lemma EmbedsCylinder.core (h : EmbedsCylinder A s f) (a : RealizesEmbedding s f d) (hp : p ∈ s) :
    core (copy f w p) = pullFrame Box (d p).f (w p) := by
  rw [a p hp, h.core_fit hp]

lemma EmbedsCylinder.pullbackAgreesAtInfinity (h : EmbedsCylinder A s f)
    (a : RealizesEmbedding s f d)
    (hd : AgreesAtBoundary s (copy f w) t) : PullbackAgreesAtInfinity s t d w :=
  hd.agreesAtInfinity.congr (.of_forall fun z _ hp => (congrFun (h.core a hp) z).symm)

lemma EmbedsCylinder.smoothEmbeddingFamily (h : EmbedsCylinder A s f)
    (a : RealizesEmbedding s f d) :
    SmoothEmbeddingFamily A s d := by
  rintro ⟨p, x⟩ hp
  have k : FiberwiseDiffeoAt A Box PortSpace (interiorCoords ∘ Prod.snd) s (p, x) :=
    ((interiorCoords_localDiffeoAt x).smoothAt.comp smoothAt_snd).fiber (interiorCoords_localDiffeoAt x) hp
  refine ((k.comp (h.fiber p hp _ (interiorCoords_mem x))).congr ?_).smoothGermWithin
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (congrFun (a z.1 hz) z.2).symm

lemma EmbedsCylinder.continuousOn (h : EmbedsCylinder A s f) :
    ContinuousOn («over» (uncurry f)) (s ×ˢ K) :=
  fun z hz => (((h.fiber z.1 hz.1 z.2 hz.2).tendsto_fiberNhds).mono_left
      (nhdsWithin_mono _ (fun _ hy => hy.1))).mono_right nhdsWithin_le_nhds

lemma EmbedsCylinder.isCompact_boxImage (h : EmbedsCylinder A s f) (cs : IsCompact s) :
    IsCompact (boxImage s f) := (cs.prod compactK).image_of_continuousOn h.continuousOn

lemma EmbedsCylinder.away [T2Space A.X] (h : EmbedsCylinder A s f) (cs : IsCompact s)
    {x} (hx : x ∉ block f p) : ∀ᶠ y in fiberNhds s (p, x), y.2 ∉ block f y.1 := by
  have d : (p, x) ∉ DiskCylinders.boxImage s f := by
    rintro ⟨⟨q, z⟩, hq, e⟩
    obtain rfl : q = p := congrArg Prod.fst e
    exact hx ⟨z, hq.2, congrArg Prod.snd e⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((h.isCompact_boxImage cs).isClosed.isOpen_compl.mem_nhds d), self_mem_nhdsWithin] with y hy hs
  rintro ⟨z, hz, e⟩
  exact hy ⟨(y.1, z), ⟨hs, hz⟩, Prod.ext rfl e⟩

lemma EmbedsCylinder.faithful [T2Space A.X] (h : EmbedsCylinder A s f) (cs : IsCompact s)
    (hp : p ∈ s) {z} (hz : z ∈ K) :
    ∀ᶠ y in fiberNhds s (p, z), ∀ z' ∈ K, f y.1 z' = f y.1 y.2 → z' = y.2 := by
  have k := h.fiber p hp z hz
  obtain ⟨R, r, hi⟩ := k.inj
  obtain ⟨U, ou, n, sub⟩ := mem_nhdsWithin.mp r
  have c := ((cs.prod compactK).diff ou).image_of_continuousOn
    (h.continuousOn.mono sdiff_subset)

  have m : (p, f p z) ∉ «over» (uncurry f) '' ((s ×ˢ K) \ U) := by
    rintro ⟨⟨q, x⟩, ⟨hx, xu⟩, e⟩
    obtain rfl : q = p := congrArg Prod.fst e
    obtain rfl : x = z := h.inj _ hp hx.2 hz (congrArg Prod.snd e)
    exact xu n
  filter_upwards [(k.tendsto_fiberNhds.mono_right nhdsWithin_le_nhds)
    (c.isClosed.isOpen_compl.mem_nhds m), r, self_mem_nhdsWithin] with y away yr ys w hw e
  have i : «over» (uncurry f) (y.1, w) = «over» (uncurry f) y := Prod.ext rfl e
  have u : (y.1, w) ∈ U := by_contradiction fun nu =>
    away ⟨(y.1, w), ⟨⟨ys, hw⟩, nu⟩, i⟩
  exact congrArg Prod.snd (hi (sub ⟨u, ys⟩) yr i)

end

lemma strand_rule (t : WeightedTangle.Site M) (j : t.ports) :
    ∀ᶠ y in 𝓝 (0 : Plane), ∀ c,
      pullFrame Sheet (t.port j).chart (BoundaryFrame (t.fiber c)) y =
        boundaryAxis (t.port j).weight c y := by
  let P := Topology.Prism.seg 0 0 le_rfl
  have r : IsPortSection (fun _ : P => t) (fun _ => t.port j) :=
    ⟨fun _ => j, fun _ _ => rfl, fun _ => rfl⟩
  exact ((continuous_const.prodMk continuous_id).tendsto _).eventually (r.foot (.const _) P.point)

abbrev flipDepth (b : Bool) (x : ℝ) := if b then -x else x

def portToCollar (a : Port Manifold.Collars.planeCylinder) (z : PortCoordinates) : StripM.X :=
  (a.chart z.1, flipDepth a.out z.2)

def portInclusion (a : Port Manifold.Collars.planeCylinder) := shift ∘ portToCollar a

lemma chart_localDiffeoAt (a : Port Manifold.Collars.planeCylinder) :
    LocalDiffeoAt Sheet Faces a.chart (0 : Plane) :=
  a.pos.regular

lemma flipDepth_localDiffeoAt (b : Bool) (x) : LocalDiffeoAt LineM LineM (flipDepth b) x := by
  cases b
  · exact localDiffeoAt_id
  · exact line_neg _

lemma portToCollar_localDiffeoAt (a : Port Manifold.Collars.planeCylinder) :
    LocalDiffeoAt PortSpace StripM (portToCollar a) (0 : PortCoordinates) :=
  (chart_localDiffeoAt a).prod (flipDepth_localDiffeoAt a.out 0)

lemma portInclusion_localDiffeoAt (a : Port Manifold.Collars.planeCylinder) :
    LocalDiffeoAt PortSpace PortSpace (portInclusion a) (0 : PortCoordinates) :=
  (shift_localDiffeoAt _).comp (portToCollar_localDiffeoAt a)

lemma portToCollar_zero (a : Port Manifold.Collars.planeCylinder) :
    portToCollar a 0 = (a.center, (0 : ℝ)) :=
  Prod.ext rfl (by change flipDepth a.out 0 = 0; simp [flipDepth])

lemma portInclusion_zero (a : Port Manifold.Collars.planeCylinder) :
    portInclusion a 0 = face a.center :=
  congrArg shift (portToCollar_zero a)

lemma portInclusion_inc (a : Port Manifold.Collars.planeCylinder) (z : HalfCollar) :
    portInclusion a (inc a.out z) = interiorCoords (a.half z) := by
  have e : portToCollar a (inc a.out z) = inset (a.chart z.1, z.2) := by
    refine Prod.ext rfl ?_
    change flipDepth a.out (if a.out then -z.2.val else z.2.val) = z.2.val
    cases a.out <;> simp [flipDepth]
  exact (congrArg shift e).trans (congrFun interiorCoords_rise.symm _)

lemma portInclusion_outer {a : Port Manifold.Collars.planeCylinder} {z : PortCoordinates}
    (h : OppositeHalf a.out z) :
    portInclusion a z ∉ range interiorCoords := by
  refine shift_miss (z := portToCollar a z) ?_
  change flipDepth a.out z.2 ≤ 0
  unfold OppositeHalf at h
  unfold flipDepth
  split at h <;> simp_all

lemma AgreesAtBoundary.ribbon {t : WeightedTangle.Site Manifold.Collars.planeCylinder} {c}
    {W : X → Frame PortSpace} {s}
    (h : AgreesAtBoundary s W (t.fiber c)) (j : t.ports) :
    ∀ᶠ z in 𝓝 (0 : PortCoordinates), ∀ p ∈ s,
      pullFrame PortSpace (B := PortSpace) (portInclusion (t.port j)) (W p) z =
        weightedAxis (t.port j).weight c z := by
  let a := t.port j
  have m : Tendsto (fun z => (portToCollar a z).2) (𝓝 (0 : PortCoordinates)) (𝓝 (0 : ℝ)) :=
    (continuous_snd.tendsto (a.center, (0 : ℝ))).comp
      (show Tendsto _ _ _ from (portToCollar_zero a) ▸ (portToCollar_localDiffeoAt a).continuous.tendsto)
  have f : Tendsto Prod.fst (𝓝 (0 : PortCoordinates)) (𝓝 (0 : Plane)) := continuous_fst.tendsto _
  filter_upwards [m.eventually h.germ, f.eventually (strand_rule t j),
    (portToCollar_localDiffeoAt a).near, f.eventually (chart_localDiffeoAt a).near] with z i foot hz hc p hp

  rw [weightedAxis_eq]
  exact (hz.smoothAt.pullFrame_comp (shift_localDiffeoAt _).smoothAt _).symm.trans
    ((pullFrame_mono (i (portToCollar a z).1 p hp)).trans
      ((hz.smoothAt.pullFrame_comp smoothAt_fst _).trans
        ((smoothAt_fst.pullFrame_comp hc.smoothAt _).symm.trans (pullFrame_mono (foot c)))))

lemma AgreesAtBoundary.detect {t : WeightedTangle.Boundary Manifold.Collars.planeCylinder}
    {W : X → Frame PortSpace} {s}
    (h : AgreesAtBoundary s W t) {p} (hp : p ∈ s) {z}
    (hz : z ∈ K) (hi : z ∉ range interiorCoords) (hot : W p z ≠ 0) :
    ∃ x, face x = z ∧ BoundaryFrame t x ≠ 0 := by
  rcases pieces hz with k | sk | ⟨x,rfl⟩
  · contradiction
  · exact (hot ((h.vanishesNearSide.side z sk).self_of_nhds p hp)).elim
  · refine ⟨x, rfl, fun e => hot ?_⟩
    exact ((shift_localDiffeoAt (x, 0)).cancel (b' := 0)).mp
      ((h.germ.self_of_nhds x p hp).trans (blank_pullFrame e))

abbrev Boxes (I : Type) := fun _ : I => Manifold.Collars.planeCylinder

structure DisjointCylinders (A : OpenManifold k) (s : Set A.X) (f : I → CylinderMap A.X M) :
    Prop where
  slot (i) : EmbedsCylinder A s (f i)
  disjoint (p) : p ∈ s → Pairwise (fun i j => Disjoint (block (f i) p) (block (f j) p))

abbrev RealizesSlots (s : Set X) (f : I → CylinderMap X M) (e : X → Slots (Boxes I) M) :=
  ∀ i, RealizesEmbedding s (f i) (slotFamily e i)

abbrev exterior (f : I → CylinderMap X M) (p : X) :=
  (⋃ i, range (fitted (f i) p))ᶜ

variable {f : I → CylinderMap A.X M} {e : A.X → Slots (Boxes I) M}
  {w : A.X → Profile M} {p : A.X}

lemma DisjointCylinders.realizesSlots (h : DisjointCylinders A s f) (ns : s.Nonempty) :
    ∃ e, RealizesSlots s f e := by
  choose d hd using fun i => (h.slot i).realizesEmbedding ns
  exact ⟨fun p i => d i p, hd⟩

lemma RealizesSlots.eq (a : RealizesSlots s f e) (hp : p ∈ s) (i) :
    (e p i).f = fitted (f i) p := a i p hp

lemma RealizesSlots.inside (a : RealizesSlots s f e) (hp : p ∈ s) (i) :
    range (e p i).f ⊆ block (f i) p := by
  rw [a.eq hp]
  rintro _ ⟨x, rfl⟩
  exact ⟨interiorCoords x, interiorCoords_mem x, rfl⟩

lemma RealizesSlots.exterior (a : RealizesSlots s f e) (hp : p ∈ s) :
    Exterior (e p) = DiskCylinders.exterior f p :=
  congrArg compl (iUnion_congr (fun i => congrArg range (a.eq hp i)))

lemma DisjointCylinders.disjointFamily (h : DisjointCylinders A s f) (a : RealizesSlots s f e) :
    DisjointFamily A s e where
  smoothEmbeddingFamily i := (h.slot i).smoothEmbeddingFamily (a i)
  disjoint p hp _ _ hij :=
    (h.disjoint p hp hij).mono (a.inside hp _) (a.inside hp _)

lemma DisjointCylinders.extendibleFamily (h : DisjointCylinders A s f) (a : RealizesSlots s f e)
    {v : A.X → FrameField M} {t : I → WeightedTangle.Boundary Manifold.Collars.planeCylinder}
      {b : WeightedTangle.Boundary M}
    (tail : AgreesAtInfinity s b v)
    (dress : ∀ i, AgreesAtBoundary s (copy (f i) v) (t i))
    (mild : ∀ p ∈ s, ∀ x ∈ exterior f p, RegularFamilyAt A (Inner M) s v (p, x)) :
    ExtendibleFamily A s t b v e :=
  ⟨h.disjointFamily a, tail,
    fun p hp => by rw [a.exterior hp]; exact mild p hp,
    fun i => (h.slot i).pullbackAgreesAtInfinity (a i) (dress i)⟩

variable [Finite I]

lemma DisjointCylinders.compactlyContained (h : DisjointCylinders A s f) (a : RealizesSlots s f e)
    (cs : IsCompact s) {U : Set (A.X × M.inside.X)}
    (sub : ∀ p ∈ s, ∀ i, ∀ z ∈ K, (p, f i p z) ∈ U) :
    CompactlyContained s e U := by
  refine ⟨⋃ i, boxImage s (f i), isCompact_iUnion (fun i => (h.slot i).isCompact_boxImage cs),
    iUnion_subset (fun i => ?_), ?_, ?_⟩
  · rintro _ ⟨_, ⟨hy, hz⟩, rfl⟩
    exact sub _ hy i _ hz
  · intro x hx
    obtain ⟨i, y, ⟨hy, _⟩, rfl⟩ := mem_iUnion.mp hx
    exact hy
  · intro p hp i x
    rw [a.eq hp]
    exact mem_iUnion.mpr ⟨i, (p, interiorCoords x), ⟨hp, interiorCoords_mem x⟩, rfl⟩

variable [T2Space A.X]

lemma DisjointCylinders.high (h : DisjointCylinders A s f) (a : RealizesSlots s f e)
    (cs : IsCompact s) {x : M.inside.X} (hx : ∀ i, x ∉ block (f i) p) :
    LocallyExterior s e (p, x) := by
  have k : ∀ᶠ y in fiberNhds s (p, x), ∀ i, y.2 ∉ block (f i) y.1 :=
    eventually_all.mpr fun i => (h.slot i).away cs (hx i)
  filter_upwards [k, self_mem_nhdsWithin] with y away hy r
  obtain ⟨i, hi⟩ := mem_iUnion.mp r
  exact away i (a.inside hy i hi)

lemma DisjointCylinders.outer (h : DisjointCylinders A s f) (a : RealizesSlots s f e)
    (cs : IsCompact s) (hp : p ∈ s) (i) {z : PortCoordinates} (hz : z ∈ K) :
    ∀ᶠ y in fiberNhds s (p, z), y.2 ∉ range interiorCoords → f i y.1 y.2 ∈ Exterior (e y.1) := by
  have k : ∀ᶠ y in fiberNhds s (p, z), ∀ j, y.2 ∉ range interiorCoords →
      f i y.1 y.2 ∉ range (e y.1 j).f := by
    refine eventually_all.mpr ?_
    intro j
    by_cases hij : i = j
    · subst j
      filter_upwards [(h.slot i).faithful cs hp hz, self_mem_nhdsWithin] with y r hy hy'
      rw [a.eq (p := y.1) hy]
      rintro ⟨x, e⟩
      exact hy' ⟨x, r _ (interiorCoords_mem x) e⟩
    · have l := (h.slot j).away cs (p := p) (x := f i p z)
        (disjoint_left.mp (h.disjoint _ hp hij) ⟨z, hz, rfl⟩)
      filter_upwards [((h.slot i).fiber _ hp _ hz).tendsto_fiberNhds.eventually l,
          self_mem_nhdsWithin]
        with y away hy _ m using away (a.inside hy _ m)
  filter_upwards [k] with y hy u m
  obtain ⟨j, hj⟩ := mem_iUnion.mp m
  exact hy j u hj

abbrev portCoords (f : CylinderMap X M) (a : Port Manifold.Collars.planeCylinder)
    (z : X × PortCoordinates) :=
  f z.1 (portInclusion a z.2)

abbrev FiniteColors (s : Set X) (w : X → Profile M) := {c | ∃ p ∈ s, w p c ≠ 0}.Finite

abbrev agreesOnCylinders (s : Set X) (f : I → CylinderMap X M) (w : X → Profile M)
    (t : I → WeightedTangle.Site Manifold.Collars.planeCylinder) :=
  ∀ i c, AgreesAtBoundary s (copy (f i) (fun p => w p c)) ((t i).fiber c)

variable {t : I → WeightedTangle.Site Manifold.Collars.planeCylinder}

omit [Finite I] [T2Space A.X] in
private lemma tendsto_snd_fiberNhds :
    Tendsto Prod.snd (fiberNhds s (p, (0 : PortCoordinates))) (𝓝 (0 : PortCoordinates)) :=
  continuous_snd.continuousWithinAt

lemma DisjointCylinders.portChart (h : DisjointCylinders A s f) (a : RealizesSlots s f e)
    (cs : IsCompact s) (d : agreesOnCylinders s f w t) (fw : FiniteColors s w)
    (hp : p ∈ s) (i j) :
    PortChart A s e w p i ((t i).port j) (portCoords (f i) ((t i).port j)) := by
  let v := (t i).port j
  have hv : portInclusion v 0 ∈ K := by rw [portInclusion_zero]; exact face_mem _
  have g :
      FiberwiseDiffeoAt A PortSpace PortSpace (portInclusion v ∘ Prod.snd) s
        (p, (0 : PortCoordinates)) :=
    ((portInclusion_localDiffeoAt v).smoothAt.comp smoothAt_snd).fiber (portInclusion_localDiffeoAt v) hp
  have r := (h.slot i).fiber _ hp _ hv
  refine ⟨g.comp r, ?_, ?_, ?_⟩
  · filter_upwards [tendsto_fst self_mem_nhdsWithin] with y hy
    unfold portCoords
    rw [portInclusion_inc, a.eq (p := y.1) hy]
    rfl
  · filter_upwards [g.tendsto_fiberNhds.eventually (h.outer a cs hp i hv)]
      with y k o using k (portInclusion_outer o)
  · let seen := insert v.weight {c | ∃ p ∈ s, w p c ≠ 0}
    have k : ∀ᶠ y in fiberNhds s (p, (0 : PortCoordinates)), ∀ c ∈ seen,
        pullFrame PortSpace (B := Inner M) (fun z => portCoords (f i) v (y.1, z)) (w y.1 c) y.2 =
        weightedAxis v.weight c y.2 := by
      refine (fw.insert v.weight).eventually_all.mpr ?_
      intro c _
      filter_upwards [g.tendsto_fiberNhds.eventually r.near, g.near,
        tendsto_snd_fiberNhds.eventually ((d i c).ribbon j)] with y r' g' n
      exact (g'.localDiffeoAt.smoothAt.pullFrame_comp r'.localDiffeoAt.smoothAt _).symm.trans
        (n _ g'.mem)
    filter_upwards [k, self_mem_nhdsWithin] with y i hy c
    by_cases hc : c ∈ seen
    · exact i c hc
    · have ww : w y.1 c = 0 := by_contradiction fun l => hc (.inr ⟨_, hy, l⟩)
      have ne : v.weight ≠ c := fun eq => hc (.inl eq.symm)
      rw [ww, pullFrame_zero, weightedAxis, ite_eq_right ne]

lemma DisjointCylinders.portConditions (h : DisjointCylinders A s f) (a : RealizesSlots s f e)
    (cs : IsCompact s) (d : agreesOnCylinders s f w t) (fw : FiniteColors s w) :
    PortConditions A s t e w where
  hasPortChart _ hp i j := ⟨_, h.portChart a cs d fw hp i j⟩
  clear q hq c nz x hx hot := by
    by_cases off : ∀ i, x ∉ block (f i) q
    · exact .inl (h.high a cs off)
    right
    obtain ⟨i, hi⟩ := not_forall.mp off
    obtain ⟨z, hz, rfl⟩ := not_not.mp hi
    have nr : z ∉ range interiorCoords := by
      rintro ⟨y, rfl⟩
      exact hx (mem_iUnion.mpr ⟨i, y, congrFun (a.eq hq i) y⟩)
    obtain ⟨u, rfl, k⟩ := (d i c).detect hq hz nr
      (((h.slot i).fiber _ hq _ hz).localDiffeoAt.supp_iff.mpr hot)
    obtain ⟨j, _, rfl⟩ := (t i).covers c nz u k
    exact ⟨i, j, _, h.portChart a cs d fw hq i j, congrArg (f i q) (portInclusion_zero _)⟩

lemma DisjointCylinders.extendibleAtPorts (h : DisjointCylinders A s f) (a : RealizesSlots s f e)
    (cs : IsCompact s) (d : agreesOnCylinders s f w t) (fw : FiniteColors s w)
      {b : WeightedTangle.Site M}
    (tail : ∀ c, AgreesAtInfinity s (b.fiber c) (fun p => w p c))
    (mild : ∀ c, ∀ p ∈ s, ∀ x ∈ exterior f p, RegularFamilyAt A (Inner M) s (fun q => w q c)
        (p, x)) :
    ExtendibleAtPorts A s t b e w where
  portConditions := h.portConditions a cs d fw
  extension c := h.extendibleFamily a (tail c) (fun i => d i c) (mild c)
  compactlyContained := h.compactlyContained a cs (by simp)
  finiteColors := fw
  inside _ := nonempty

end DiskCylinders

end

end OAI.Geometry.Skein.FramedInsertion
