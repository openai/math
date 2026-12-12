import OAI.Geometry.ExoticSphere.Sweep.StationaryWindows

/-!
Isolate the critical points of a slice in disjoint spatial boxes. Compactness controls nearby slices
outside the boxes.
-/

/-!
## Regular times of a graph

Compact base Y.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
  Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

structure MarkedSurface (Y : Manifold.Collars.OrientedManifold 2) where
  tint : WeightedTangle.Boundary Y.cylinder
  act : DecoratedTangle tint
  markedSites : Set Y.X
  fin : markedSites.Finite
  footprints (x) : x ∈ TangleCategory.support (frame act) ↔ x.1 ∈ markedSites

variable {Y : Manifold.Collars.OrientedManifold 2} {k : ℕ} {A : OpenManifold k}
    {g : FramedInsertion.Graph Y.toOpenManifold} {t : OpenUnit} {D : GraphFamily A Y.toOpenManifold}

namespace MarkedSurface
variable (b : MarkedSurface Y)

abbrev cylinderSite : WeightedTangle.Site Y.cylinder :=
  Site.weightZero b.tint ⟨b.act⟩

abbrev wire : RegularTangle b.cylinderSite :=
  RegularTangle.weightZero b.act

def stack (v : FrameField Y.cylinder) : Profile Y.cylinder :=
  fun c => if c = 1 then v else b.wire.profile c

lemma stack_1 (v) : b.stack v 1 = v := ite_eq_left rfl

lemma stack_far (v) {c} (h : c ≠ 1) :
    b.stack v c = b.wire.profile c := ite_eq_right h

lemma stack_zero (v) : b.stack v 0 = frame b.act :=
  (b.stack_far v zero_ne_one).trans (RegularTangle.weightZero_w _)

lemma stack_off (v) {c} (h : c ≠ 1) (h' : c ≠ 0) :
    b.stack v c = 0 :=
  (b.stack_far v h).trans (RegularTangle.weightZero_weightZero _ _ h')

lemma stack_lone : b.stack 0 = b.wire.profile := by
  funext c
  rcases eq_or_ne c 1 with rfl | h
  · rw [stack_1]; exact (RegularTangle.weightZero_weightZero _ _ one_ne_zero).symm
  · exact b.stack_far _ h

lemma stack_sleep (v) {c x} (h : c ≠ 1) (hx : x.1 ∉ b.markedSites) :
    b.stack v c x = 0 := by
  rcases eq_or_ne c 0 with rfl | n
  · rw [b.stack_zero]
    exact by_contradiction fun m => hx ((b.footprints x).mp m)
  · rw [b.stack_off v h n]
    rfl

lemma stack_disjointColors {v : FrameField Y.cylinder} (k : ∀ x ∈ TangleCategory.support v, x.1 ∉ b.markedSites) :
    DisjointWeights (b.stack v) := by
  intro c d x i j
  rcases eq_or_ne c 1 with rfl | m
  · rw [stack_1] at i
    exact by_contradiction fun h => j (b.stack_sleep v (Ne.symm h) (k x i))
  rcases eq_or_ne d 1 with rfl | n
  · rw [stack_1] at j
    exact (i (b.stack_sleep v m (k x j))).elim
  rw [b.stack_far v m] at i
  rw [b.stack_far v n] at j
  exact b.wire.disjointWeights c d x i j

lemma stack_few {X : Type} (f : X → FrameField Y.cylinder) (s) :
    DiskCylinders.FiniteColors s (b.stack ∘ f) := by
  apply ((finite_singleton (0 : ℝ)).insert 1).subset
  rintro c ⟨p, _, i⟩
  by_contra n
  exact i (b.stack_off (f p) (fun e => n (.inl e)) (fun e => n (.inr e)))

abbrev frameWithBackground (g : FramedInsertion.Graph Y.toOpenManifold) (t : OpenUnit) :=
  b.stack (g.slice t)

end MarkedSurface

/-- Critical points of this level, in the base. -/
abbrev criticalLevel (g : FramedInsertion.Graph Y.toOpenManifold) (t : OpenUnit) :=
  {y | t = g.height y ∧ g.slope y = 0}

abbrev CriticalPoint (g : FramedInsertion.Graph Y.toOpenManifold) (t : OpenUnit)
    (x : Y.cylinder.inside.X) :=
  x.2 = g.depth ∧ x.1 ∈ criticalLevel g t

def RegularTime (g : FramedInsertion.Graph Y.toOpenManifold) (t : OpenUnit) :=
  ¬ (criticalLevel g t).Nonempty

variable {b : MarkedSurface Y}

structure AdmissibleGraph (b : MarkedSurface Y) (g : FramedInsertion.Graph Y.toOpenManifold) :
    Prop where
  finite t : (criticalLevel g t).Finite
  unmarked (y) : y ∈ b.markedSites → g.slope y ≠ 0

lemma AdmissibleGraph.misses (h : AdmissibleGraph b g) {y} (m : y ∈ criticalLevel g t) :
    y ∉ b.markedSites :=
  fun n => (h.unmarked y n) m.2

structure RegularSlice (b : MarkedSurface Y) (g : FramedInsertion.Graph Y.toOpenManifold)
    (t : OpenUnit) :
    Prop where
  regularTime : RegularTime g t
  miss y : y ∈ b.markedSites → t ≠ g.height y

lemma RegularSlice.disjointColors (h : RegularSlice b g t) :
    DisjointWeights (b.frameWithBackground g t) :=
  b.stack_disjointColors fun _ hx m => h.miss _ m ((g.slice_supp _ _).mp hx).1

lemma RegularTime.noncritical (h : RegularTime g t) (x) :
    ¬ CriticalPoint g t x :=
  fun n => h ⟨_, n.2⟩

lemma noncritical_of_regularWire {x} (n : RegularFrameAt (Inner Y.cylinder) (g.slice t) x) :
    ¬ CriticalPoint g t x := by
  intro h
  have hit : g.Hit (x, t) := ⟨h.2.1, h.1⟩
  exact (g.slice_regular hit).mp (n.surjective ((g.slice_supp _ _).mpr hit)) h.2.2

theorem dense_regularSlice (b : MarkedSurface Y) (g : FramedInsertion.Graph Y.toOpenManifold) :
    Dense {t | RegularSlice b g t} := by
  let : SecondCountableTopology (Spacetime Y.toOpenManifold).X :=
    inferInstanceAs (SecondCountableTopology ((Y.X × Band) × OpenUnit))
  let clock (z : (Spacetime Y.toOpenManifold).X) := z.2.val
  have j z v : MapsTangent (Spacetime Y.toOpenManifold) z v R clock v.2 :=
    (mapsTangent_id _ z v).snd.pos
  have k :=
    Manifold.TransverseHeight.dense_regularValues (n := 2) (Spacetime Y.toOpenManifold) g.frame
      clock
    (b.fin.image (fun y => (g.height y).val)).countable le_rfl
  apply (k.preimage (f := (Subtype.val : OpenUnit → ℝ))
    isOpen_Ioo.isOpenMap_subtype_val).mono
  rintro t ⟨m, h⟩
  refine ⟨?_, fun _ hy e => m ⟨_, hy, congrArg Subtype.val e.symm⟩⟩
  rintro ⟨y, e, hz⟩
  let z := g.point y
  have hit : g.Hit z := g.hit_point _
  obtain ⟨v, hv, q⟩ := h z ((g.mem_supp z).mpr hit) (congrArg Subtype.val e.symm)
    (g.regularAt z) (j z ((0, 0), 0)).smoothAt
  rw [(j z v).deriv_eq] at q
  rw [g.eval hit, show g.slope z.1.1 = 0 from hz, q, zero_apply, sub_zero, mul_one] at hv
  exact g.timeWeight_ne_zero (congrArg Prod.fst (pair.map_eq_zero_iff.mp hv))

namespace GraphFamily

abbrev clock (g : FramedInsertion.Graph Y.toOpenManifold) :
    GraphFamily openUnitInterval Y.toOpenManifold :=
  ⟨fun _ => g, id, g.smoothly_const, fun _ => smoothAt_id⟩

abbrev weightedFrame (D : GraphFamily A Y.toOpenManifold) (b : MarkedSurface Y) (p : A.X) :=
  b.frameWithBackground (D.g p) (D.time p)

abbrev criticalPoint (D : GraphFamily A Y.toOpenManifold) (p : A.X) :=
  CriticalPoint (D.g p) (D.time p)

abbrev critical (D : GraphFamily A Y.toOpenManifold) (p : A.X) :=
  criticalLevel (D.g p) (D.time p)

variable {p : A.X} {x : Y.cylinder.inside.X} {s : Set A.X}

lemma regular_of_noncritical (h : ¬D.criticalPoint p x) :
    RegularFamilyAt A (Inner Y.cylinder) s D.slice (p, x) := by
  let f := fun a : A.X × Y.cylinder.inside.X => (a.2, D.time a.1)
  let z := (p, x)
  have k := D.smooth.family (s := univ) («over» f z) trivial
  have n : RegularFamilyAt A (Inner Y.cylinder) univ D.slice (p, x) := by
    refine RegularFamilyAt.pull (P := A) (A := Inner Y.cylinder)
      (B := Spacetime Y.toOpenManifold) (F := f) (w := fun p => (D.g p).frame)
      (z := z) k trivial ?_ ?_
    · exact (smoothAt_snd.pair ((D.smooth_time p).comp smoothAt_fst)).smoothGermWithin
    · intro m
      have hit := ((D.g p).mem_supp _).mp m
      exact ((D.g p).slice_regular hit).mpr (fun e => h ⟨hit.2, hit.1, e⟩)
  exact n.mono univ_mem

lemma regularWire_weightedFrame (b : MarkedSurface Y) (h : ¬D.criticalPoint p x) (c) :
    RegularFamilyAt A (Inner Y.cylinder) s (fun q => D.weightedFrame b q c) (p, x) := by
  rcases eq_or_ne c 1 with rfl | m
  · rw [show (fun q => D.weightedFrame b q 1) = D.slice from funext fun _ => b.stack_1 _]
    exact regular_of_noncritical h
  · rw [show (fun q => D.weightedFrame b q c) = fun _ => b.wire.profile c from
      funext fun _ => b.stack_far _ m]
    exact ((b.wire.fiber c).compatible x).regularFrame.family

lemma noncritical_nhds (h : ¬D.criticalPoint p x) :
    ∀ᶠ z in 𝓝 (p, x), ¬D.criticalPoint z.1 z.2 :=
  (regular_of_noncritical (s := univ) h).near.mono fun _ n => noncritical_of_regularWire
    (n.slice trivial)

abbrev layer (D : GraphFamily A Y.toOpenManifold) (p : A.X) (y : Y.X) :=
  (y, (D.g p).depth)

lemma layer_continuous (D : GraphFamily A Y.toOpenManifold) :
    Continuous («over» (uncurry D.layer)) :=
  continuous_fst.prodMk (continuous_snd.prodMk
    ((continuous_iff_continuousAt.mpr fun p => (D.smooth.depth p).continuous).comp continuous_fst))

lemma unlit_nhds {y} (h : y ∉ D.critical p) :
    ∀ᶠ a in 𝓝 (p, y), a.2 ∉ D.critical a.1 :=
  (((D.layer_continuous.tendsto (p, y)).eventually
    (noncritical_nhds (x := D.layer p y) (fun hy => h hy.2)))).mono
    fun _ k m => k ⟨rfl, m⟩

variable [CompactSpace Y.X]

theorem upper (R : A.X × Y.cylinder.inside.X → Prop)
    (h : ∀ x, D.criticalPoint p x → ∀ᶠ z in 𝓝 (p, x), R z) :
    ∀ᶠ q in 𝓝 p, ∀ x, D.criticalPoint q x → R (q, x) := by
  have k : ∀ᶠ q in 𝓝 p, ∀ y ∈ (univ : Set Y.X),
      y ∈ D.critical q → R (q, D.layer q y) := by
    refine DiskCylinders.tube isCompact_univ
      (fun a => a.2 ∈ D.critical a.1 → R (a.1, D.layer a.1 a.2)) ?_
    intro y _
    by_cases m : y ∈ D.critical p
    · filter_upwards [(D.layer_continuous.tendsto (p, y)).eventually (h (D.layer p y) ⟨rfl, m⟩)]
        with a ha _ using ha
    · filter_upwards [unlit_nhds m] with a ha hz using (ha hz).elim
  filter_upwards [k] with q k'
  rintro ⟨y, t⟩ ⟨e, m⟩
  obtain rfl : t = _ := e
  exact k' y trivial m

lemma regularTime_nhds (h : RegularTime (D.g p) (D.time p)) :
    ∀ᶠ q in 𝓝 p, RegularTime (D.g q) (D.time q) := by
  filter_upwards [GraphFamily.upper (D := D) (fun _ => False)
      (fun x hx => (h.noncritical x hx).elim)]
    with q k
  rintro ⟨y, hy⟩
  exact k (D.layer q y) ⟨rfl, hy⟩

lemma regularSlice_nhds (h : RegularSlice b (D.g p) (D.time p)) :
    ∀ᶠ q in 𝓝 p, RegularSlice b (D.g q) (D.time q) := by
  have k : ∀ᶠ q in 𝓝 p, ∀ y ∈ b.markedSites, D.time q ≠ (D.g q).height y := by
    refine b.fin.eventually_all.mpr ?_
    intro y hy
    have c : ContinuousAt (fun q => (D.g q).height y) p :=
      (D.smooth.height (p, y)).continuous.comp
        (f := fun q => (q, y)) (continuousAt_id.prodMk continuousAt_const)
    exact ((D.smooth_time p).continuous.prodMk c) (isOpen_ne_fun
        continuous_fst continuous_snd |>.mem_nhds (h.miss y hy))
  filter_upwards [regularTime_nhds h.regularTime, k] with q a d using ⟨a, d⟩

lemma tail (D : GraphFamily A Y.toOpenManifold) (b : MarkedSurface Y) (cs : IsCompact s) (c) :
    AgreesAtInfinity s (b.cylinderSite.fiber c) (fun p => D.weightedFrame b p c) := by
  refine AgreesAtInfinity.mk (b.wire.fiber c) ?_
  rcases eq_or_ne c 1 with rfl | n
  · let L := (uncurry D.layer) '' (s ×ˢ univ)
    have k : IsCompact L := (cs.prod isCompact_univ).image D.layer_continuous.snd
    filter_upwards [k.compl_mem_cocompact] with x hx q hq
    change b.stack _ 1 _ = b.wire.profile 1 x
    rw [b.stack_1, show b.wire.profile 1 = 0 from RegularTangle.weightZero_weightZero _ _
        one_ne_zero]
    by_contra m
    exact hx ⟨(q, x.1), ⟨hq, trivial⟩, Prod.ext rfl (((D.g q).slice_supp _ _).mp m).2.symm⟩
  · exact .of_forall fun _ _ _ => congrFun (b.stack_far _ n) _

end GraphFamily

section
variable [CompactSpace Y.X]

lemma open_regularTime (g : FramedInsertion.Graph Y.toOpenManifold) :
    IsOpen {t | RegularTime g t} :=
  isOpen_iff_mem_nhds.mpr fun _ h => GraphFamily.regularTime_nhds (D := GraphFamily.clock g) h

end

namespace GraphFamily

variable {s : Set A.X} {p : A.X}

structure SeparatingBoxes (D : GraphFamily A Y.toOpenManifold) (b : MarkedSurface Y) (s : Set A.X)
    {I : Type} (f : I → CylinderMap A.X Y.cylinder) : Prop where
  nest i : ∃ v, MountedBox D s (f i) v
  mounts : DisjointCylinders A s f
  containsCritical : ∀ q ∈ s, ∀ x, D.criticalPoint q x → x ∉ exterior f q
  misses : ∀ q ∈ s, ∀ i, ∀ x ∈ block (f i) q, x.1 ∉ b.markedSites

private lemma exists_separatingBoxes {x : PortCoordinates} (hx : x ∈ K)
    {f : CylinderMap A.X Y.cylinder}
    (h : EmbedsCylinder A s f) (cs : IsCompact s)
    (m : ∀ q ∈ s, ∀ x ∈ block f q, x.1 ∉ b.markedSites) :
    ∀ᶠ z in 𝓝 x, ∀ q ∈ s, (f q z).1 ∉ b.markedSites := by
  refine DiskCylinders.tube (x := x) cs (fun a => a.2 ∈ s → (f a.2 a.1).1 ∉ b.markedSites)
    ?_ |>.mono
    (fun _ k _ hq => k _ hq hq)
  intro q hq
  have k := h.fiber q hq x hx
  have d := k.tendsto_fiberNhds.mono_right nhdsWithin_le_nhds |>.snd_nhds.fst_nhds
  have ne : ∀ᶠ y in fiberNhds s (q, x), (f y.1 y.2).1 ∉ b.markedSites :=
    d (b.fin.isClosed.isOpen_compl.mem_nhds (m q hq _ ⟨x, hx, rfl⟩))
  exact ((continuous_snd.prodMk continuous_fst).tendsto (x, q)).eventually
    (eventually_nhdsWithin_iff.mp ne)

lemma MountedBox.monolift {f : CylinderMap A.X Y.cylinder} {v}
    (h : MountedBox D s f v) (cs : IsCompact s)
    (m : ∀ q ∈ s, ∀ x ∈ block f q, x.1 ∉ b.markedSites)
    (hp : p ∈ s) (r : RegularTime (D.g p) (D.time p)) :
    ∃ τ : WeightedTangle.Site Manifold.Collars.planeCylinder, SingleWeight 1 τ ∧
      ∀ c, AgreesAtBoundary s (copy f (fun q => D.weightedFrame b q c)) (τ.fiber c) := by
  have n : ∀ z, RegularFrameAt DiskCylinders.Box (core (copy f D.slice p)) z := by
    rw [h.mounted.core_fit hp]
    intro z
    have j := place_here (h.mounted.slot hp) z
    have k := (regular_of_noncritical (r.noncritical ((h.mounted.slot hp).f z))).slice hp
    exact k.pull j.smoothAt (fun hx => (k.surjective hx).comp j.bij.2)
  obtain ⟨a, da⟩ := h.vanishesNearSide.exists_boundaryLabels hp n
  obtain ⟨x, _⟩ := da.act hp n
  obtain ⟨τ, _, ct, mono⟩ := mono_slot one_ne_zero ⟨x⟩
  refine ⟨τ, mono, ?_⟩
  intro c
  rw [ct]
  rcases eq_or_ne c 1 with rfl | cn
  · rw [show (fun q => D.weightedFrame b q 1) = D.slice from funext (fun _ => b.stack_1 _),
      boundarySlice, ite_eq_left rfl]
    exact da
  rw [boundarySlice, ite_eq_right cn]
  let W := copy f (fun q => D.weightedFrame b q c)
  have off {x} (hx : x ∈ K) : ∀ᶠ z in 𝓝 x, ∀ q ∈ s, W q z = 0 := by
    filter_upwards [exists_separatingBoxes hx h.mounted cs m] with z hz q hq
    exact blank_pullFrame (b.stack_sleep _ cn (hz q hq))
  have sh : VanishesNearSide s W :=
    ⟨fun _ sk => off (lateralBoundary_mem sk),
     fun _ he w => ⟨0, off ⟨mem_closedBall_zero_iff.mpr he.le, Wall.mem w⟩⟩⟩
  exact sh.agreesAtBoundary_sample hp (WeightedTangle.emptyTangle Manifold.Collars.planeCylinder)
    (.of_forall fun z => blank_pullFrame ((off (interiorCoords_mem z)).self_of_nhds p hp))

variable [CompactSpace Y.X]

lemma SeparatingBoxes.localBoxes {I : Type} {f : I → CylinderMap A.X Y.cylinder}
    (h : SeparatingBoxes D b s f) (cs : IsCompact s)
    (cool : ∃ p ∈ s, RegularTime (D.g p) (D.time p)) :
    LocalBoxes A s (D.weightedFrame b) b.cylinderSite f where
  mounts := h.mounts
  planarFrame i := by
    obtain ⟨v, k⟩ := h.nest i
    refine ⟨v, k.ne, ?_⟩
    rw [show (fun q => D.weightedFrame b q 1) = D.slice from funext fun _ => b.stack_1 _]
    exact k.planarNormal
  unitWeightLabels := by
    obtain ⟨_, hp, r⟩ := cool
    choose τ hτ hτ' using fun i => (h.nest i).choose_spec.monolift cs
      (fun _ hq => h.misses _ hq i) hp r
    exact ⟨τ, hτ, hτ'⟩
  otherWeightsVanish i q hq _ cn _ hx :=
    b.stack_sleep _ cn (h.misses q hq i _ hx)
  finiteWeights := b.stack_few _ _
  regularAtEnds := D.tail b cs
  regularOnExterior c q hq x hx :=
    regularWire_weightedFrame b (fun n => h.containsCritical q hq x n hx) c

omit [CompactSpace Y.X] in
lemma hits_near {f : CylinderMap A.X Y.cylinder}
    (h : EmbedsCylinder A s f) (sp : s ∈ 𝓝 p)
    {x} (hx : x ∈ range (fitted f p)) :
    ∀ᶠ z in 𝓝 (p, x), z.2 ∈ range (fitted f z.1) := by
  have hp : p ∈ s := mem_of_mem_nhds sp
  obtain ⟨d, a⟩ := h.realizesEmbedding ⟨_, hp⟩
  rw [← a _ hp] at hx
  have k := (h.smoothEmbeddingFamily a).in_open hp hx
  filter_upwards [eventually_nhdsWithin_iff.mp k,
    (continuous_fst.tendsto (p, x)) sp] with z hz hs
  rw [← a z.1 hs]
  exact hz hs

variable [T2Space A.X] [SecondCountableTopology A.X]

theorem separatingBoxesOfPoints
    (h : AdmissibleGraph b (D.g p))
    {U : Set (A.X × Y.cylinder.inside.X)}
    (hu : ∀ x, D.criticalPoint p x → U ∈ 𝓝 (p, x)) :
    ∃ f : ↥(D.critical p) → CylinderMap A.X Y.cylinder,
      ∃ s ∈ 𝓝 p,
        ∀ r ⊆ s, SeparatingBoxes D b r f ∧
          ∀ q ∈ r, ∀ i, ∀ z ∈ K, (q, f i q z) ∈ U := by
  let I := ↥(D.critical p)
  have fin := h.finite (D.time p)
  let : Finite I := fin
  obtain ⟨V, every, dis⟩ := fin.t2_separation
  let goal (q : A.X) (i : I) (x : Y.cylinder.inside.X) :=
    x.1 ∈ V i.val ∧ x.1 ∉ b.markedSites ∧ (q, x) ∈ U
  let rule (i : I) (f : CylinderMap A.X Y.cylinder) (v : ℝ) (s : Set A.X) :=
    D.layer p i.val ∈ range (fitted f p) ∧
    (∀ q ∈ s, ∀ z ∈ K, goal q i (f q z)) ∧
    ∀ r ⊆ s, MountedBox D r f v
  have mk (i : I) : ∃ f v s, s ∈ 𝓝 p ∧ rule i f v s := by
    let x := D.layer p i.val
    have n : ∀ᶠ z in 𝓝 (p, x), goal z.1 i z.2 :=
      let e : Tendsto (fun z => z.2.1) (𝓝 (p, x)) (𝓝 i.val) :=
        (continuous_fst.comp continuous_snd).continuousAt
      inter_mem (e ((every i.val).2.mem_nhds (every i.val).1))
        (inter_mem (e (b.fin.isClosed.isOpen_compl.mem_nhds (h.misses i.prop)))
          (hu x ⟨rfl, i.prop⟩))
    obtain ⟨s, sp, v, vx, k⟩ := mem_nhds_prod_iff.mp n
    obtain ⟨f, l, c, m, t, tp, nest⟩ := D.exists_mountedBox_in_nhds p fin i.val vx
    exact ⟨f, l, _, inter_mem (inter_mem sp tp) m, ⟨zeroPoint, c⟩,
      fun q hq z hz => @k (q, f q z) ⟨hq.1.1, hq.2 hz⟩,
      fun _ hr => nest _ (fun _ hq => (hr hq).1.2)⟩
  choose f v s sp mk using mk
  have catches : ∀ᶠ q in 𝓝 p, ∀ x, D.criticalPoint q x → x ∉ exterior f q := by
    refine GraphFamily.upper (fun z => z.2 ∉ exterior f z.1) ?_
    intro x hx
    let i : I := ⟨x.1, hx.2⟩
    rw [show x = D.layer p i.val from Prod.ext rfl hx.1]
    exact (hits_near ((mk i).2.2 _ Subset.rfl).mounted (sp i) (mk i).1).mono
      fun _ hz miss => miss (mem_iUnion.mpr ⟨i, hz⟩)
  have near : ∀ᶠ q in 𝓝 p, ∀ i, q ∈ s i := eventually_all.mpr sp
  refine ⟨f, _, near.and catches, ?_⟩
  intro r sub
  have atI (i) := (mk i).2.2 r (fun _ hq => (sub hq).1 i)
  have g q (hq : q ∈ r) i := (mk i).2.1 q ((sub hq).1 i)
  refine ⟨⟨fun i => ⟨_, atI i⟩, ⟨fun i => (atI i).mounted, ?_⟩,
    fun _ hq => (sub hq).2, ?_⟩,
    fun _ hq i _ hz => (g _ hq i _ hz).2.2⟩
  · intro q hq i j ij
    apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    apply disjoint_left.mp (dis i.prop j.prop (Subtype.coe_injective.ne ij))
      (g q hq i z hz).1
    rw [← e]
    exact (g q hq j w hw).1
  · rintro q hq i _ ⟨z, hz, rfl⟩; exact (g q hq i z hz).2.1

theorem exists_stationaryWindow
    (h : AdmissibleGraph b (D.g p)) (hot : ¬ RegularTime (D.g p) (D.time p))
    {U : Set (A.X × Y.cylinder.inside.X)}
    (hu : ∀ x, D.criticalPoint p x → U ∈ 𝓝 (p, x)) :
    ∃ s ∈ 𝓝 p, ∀ r ⊆ s, IsCompact r →
      (∃ q ∈ r, RegularTime (D.g q) (D.time q)) →
      ∃ (N : Manifold.Collars.CollaredPiece 2) (t : UnitWeightSite N) (d : A.X →
          Embedding N Y.cylinder),
        StationaryWindow A r (D.weightedFrame b) t b.cylinderSite d ∧ CompactlyContained r
          (sole ∘ d) U := by
  obtain ⟨f, s, sp, k⟩ := separatingBoxesOfPoints h hu
  have : Finite ↥(D.critical p) := h.finite _
  have : Nonempty ↥(D.critical p) :=
    Set.nonempty_coe_sort.mpr (not_not.mp hot)
  refine ⟨s, sp, ?_⟩
  intro r sub cr c
  obtain ⟨a, v⟩ := k r sub
  exact (a.localBoxes cr c).stationaryWindow cr ⟨_, c.choose_spec.1⟩ v

end GraphFamily
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
