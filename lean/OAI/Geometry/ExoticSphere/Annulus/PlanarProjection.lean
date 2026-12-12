import OAI.Geometry.ExoticSphere.Annulus.LocalPairings
import OAI.Geometry.Skein.SignedDisk.Generators.WordRealization
import OAI.Geometry.Skein.SignedDisk.TangleCategory.BraidDiagram

/-!
Read the ordered boundary and its matching from a planar projection of the framed tangle.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open Function Set Filter Skein.Projection
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory PageCuts Skein.SignedDisk
open Skein.SignedDisk.TangleCategory Skein.SignedDisk.Generators Skein.SignedDisk.MovieMap
open scoped Classical

def clamp (t : ℝ) (z : Space) : Space :=
  (min (max (-t) z.1) t, z.2)

variable {p q : OrderedConfig} (a : DiskTangle p q)

lemma clamp_pull :
    ∀ᶠ t : Band in atTop, ∀ s, t.val ≤ s → ∀ z,
      (tangleEquiv a).field (clamp s z) = (tangleEquiv a).field z := by
  obtain ⟨d, h, l, r⟩ := (tangleEquiv a).tangleFamily.productEnds
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt h zero_lt_one)
  obtain ⟨hd, ht⟩ := max_lt_iff.mp ht
  apply (eventually_ge_atTop (α := Band) ⟨t, by exact ⟨by linarith, ht'⟩⟩).mono
  rintro u (hu : t ≤ u.val) s hs ⟨x, y⟩
  change (tangleEquiv a).field (min (max (-s) x) s, y) = _
  specialize l 0
  specialize r 0
  dsimp only at l r
  rcases le_total x (-s) with hx|hx
  · rw [max_eq_left hx, min_eq_left (by linarith), l (-s) (by linarith) y, l x (by linarith) y]
  rw [max_eq_right hx]
  rcases le_total x s with k|k
  · rw [min_eq_left k]
  rw [min_eq_right k, r s (by linarith) y, r x (by linarith) y]

lemma mark_view (z) :
    boxChart.map z ∈ MovieMap.support (tangleEquiv a).field ↔ z ∈ TangleCategory.support a.w := by
  rw [← strand_crop a, boxChart.crop_mark]

lemma clamp_image {s} (pull : ∀ z, (tangleEquiv a).field (clamp s z) = (tangleEquiv a).field z)
    (hs : -1 < s) (k : s < 1) :
    MapsTo (clamp s) (MovieMap.support (tangleEquiv a).field)
      (boxChart.map '' TangleCategory.support a.w) := by
  rintro ⟨x, y⟩ hx
  obtain ⟨y, rfl⟩ := plateCoords_range.symm ▸ (tangleEquiv a).inDisk hx
  let u := clamp s (x, plateCoords y)
  have h : u.1 ∈ Ioo (-1) 1 :=
    ⟨lt_min (lt_of_lt_of_le (show -1 < -s by linarith) (le_max_left _ _)) hs,
      (min_le_right _ s).trans_lt k⟩
  refine ⟨(y, ⟨u.1, h⟩), (mark_view a _).mp ?_, rfl⟩
  change (tangleEquiv a).field (clamp s (x, plateCoords y)) ≠ 0
  rw [pull]
  exact hx

lemma clamp_retractOnSupport :
    ∀ᶠ t : Band in atTop,
      RetractOnSupport (TangleCategory.support a.w) boxChart.map
        (TangleSupport (tangleEquiv a).toTangle) clamp t.val := by
  filter_upwards [clamp_pull a] with t h
  constructor
  · exact ((show IsOpen Band from isOpen_Ioo).isOpenEmbedding_subtypeVal.prodMap
        plateCoords_open).comp
      (Homeomorph.prodComm ..).isOpenEmbedding
  · exact fun z hz => ⟨(mark_view a _).mpr hz, Ioo_subset_Icc_self z.2.prop⟩
  · rintro z ⟨_, l, r⟩
    rw [clamp, max_eq_right l, min_eq_left r]
    rfl
  · exact fun s hs k z hz => clamp_image a (h s hs) (t.prop.1.trans_le hs) k hz.1
  · intro s; unfold clamp; fun_prop
  · intro z; unfold clamp; fun_prop
  · exact t.prop.2

lemma strand_normal (z) :
    (tangleEquiv a).field (boxChart.map z) (0, 0, 1) = TangleCategory.planeEquiv (a.w z zaxis) := by
  have k := strand_frame a z.1 z.2 tangentZ 0
  rw [show TangleCategory.planeEquiv tangentZ =
      (0, 1) from Manifold.SupportedIsotopy.axes.apply_symm_apply _] at k
  exact k

abbrev cord (a : DiskTangle p q) := (tangleEquiv a).toTangle

lemma planarProjection_iff :
    PlanarProjection a.w ↔ InjectiveProjection (cord a) ∧ Generators.Blackboard (cord a) := by
  constructor
  · intro g
    obtain ⟨t, h⟩ := (clamp_pull a).exists
    specialize h _ le_rfl
    have reach := clamp_image a h t.prop.1 t.prop.2
    have lap : Generators.Blackboard (cord a) := by
      intro z hz
      obtain ⟨y, hy, e⟩ := reach hz
      erw [←h z, ←e, strand_normal]
      exact g.frameNormal y hy
    refine ⟨⟨?_, fun z hz e => (lap z hz).1.ne' (congrArg Prod.fst e)⟩, lap⟩
    rintro x hx y hy e
    obtain ⟨ex, ey⟩ := Prod.mk.inj e
    obtain ⟨u, hu, eu⟩ := reach hx
    obtain ⟨v, hv, ev⟩ := reach hy
    have : u = v := g.clear hu hv (by
      change ((boxChart.map u).1, (boxChart.map u).2.1) =
        ((boxChart.map v).1, (boxChart.map v).2.1)
      rw [eu, ev, clamp, clamp, ex]
      exact Prod.ext rfl ey)
    subst v
    have k := congrArg Prod.snd (eu.symm.trans ev)
    exact Prod.ext ex k
  rintro ⟨⟨j, _⟩, k⟩
  refine ⟨fun x hx y hy e => boxChart.inj
    (j ((mark_view a _).mpr hx) ((mark_view a _).mpr hy) e), ?_⟩
  intro x hx
  have := k _ ((mark_view a _).mpr hx)
  erw [strand_normal] at this
  exact this

lemma flat_level (g : PlanarFramed (cord a)) : PlanarProjection a.w ∧ ZeroLevel a.w :=
  ⟨(planarProjection_iff a).mpr ⟨g.injectiveProjection, g.2⟩, fun _ h => g.1 _
      ((mark_view a _).mpr h)⟩

lemma foot_points (p : OrderedConfig) (X : Ends p.orderedDiagram.boundary)
    (h : X.field = p.orderedDiagram.ends.field) :
    X.pts = plateCoords ∘ p.ord.atIndex :=
  X.identify p.ord.inc fun i => h.symm ▸ (extendEnds_index p).symm.subset (mem_range_self i)

abbrev PlanarCords (p q : OrderedConfig) :=
  BoundaryWeb p.orderedDiagram.boundary q.orderedDiagram.boundary

variable {L : EndpointPairings}

structure BoundaryOrder (S : Set L.All) (z : L.All → Manifold.Collars.planeDisk.X)
    (east : Bool → Bool)
    (p q : OrderedConfig) (w e : List L.All) : Prop where
  list (i) : i ∈ w++e ↔ i ∈ S
  west : ∀ i ∈ w, east i.1 = false
  east_side : ∀ i ∈ e, east i.1 = true
  left : w.map z = List.ofFn p.ord.atIndex
  right : e.map z = List.ofFn q.ord.atIndex

variable {S : Set L.All} {z : L.All → Manifold.Collars.planeDisk.X} {east : Bool → Bool}
variable {w e : List L.All}

lemma sample_webSampling (spec : BoundaryOrder S z east p q w e) (x : PlanarCords p q)
    (h : RepresentsColorings (cord a) x) :
    ∀ᶠ t in atTop, Nonempty (WebSampling (TangleCategory.support a.w) S (tip z east t) w e x) := by
  let spot (i : L.All) : Space := (if east i.1 then 1 else -1, plateCoords (z i))
  suffices Nonempty (WebSampling (TangleSupport (cord a)) S spot w e x) by
    filter_upwards [clamp_retractOnSupport a, eventually_ge_atTop (0 : Band)] with t r ht
    refine ⟨r.pull this.some ?_⟩
    intro i _
    refine Prod.ext ?_ rfl
    change (tip z east t i).2.val = min (max (-t.val) (if east i.1 then 1 else -1)) t.val
    change 0 ≤ t.val at ht
    simp only [tip]; split
    · exact (min_eq_right (t.prop.2.le.trans (le_max_right ..))).symm
    rw [max_eq_left (neg_le_neg t.prop.2.le), min_eq_left (by linarith)]
  have west : w.map spot = List.ofFn (Subtype.val ∘ leftEndpoint (cord a)) := by
    have e' : w.map spot = (w.map z).map (fun v => (-1, plateCoords v)) := by
      rw [List.map_map, List.map_inj_left]
      intro i hi
      simp [spot, spec.west i hi]
    rw [e', spec.left, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact Prod.ext rfl (congrFun (foot_points p (cord a).source (tangleEquiv a).lhs).symm i)
  have east_side : e.map spot = List.ofFn (Subtype.val ∘ rightEndpoint (cord a)) := by
    have e' : e.map spot = (e.map z).map (fun v => (1, plateCoords v)) := by
      rw [List.map_map, List.map_inj_left]
      intro i hi
      simp [spot, spec.east_side i hi]
    rw [e', spec.right, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact Prod.ext rfl (congrFun (foot_points q (cord a).target (tangleEquiv a).rhs).symm i)
  obtain ⟨g, read⟩ := h
  let color (s : x.BinaryColoring) (v : Space) :=
    if k : v ∈ TangleSupport (cord a) then g s ⟨v, k⟩ else false
  have here (s v) : g s v = color s v.val := by simp [color,v.prop]
  refine ⟨⟨?_, spec.list, color, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    have mem := List.mem_map_of_mem (f := spot) ((spec.list i).mpr hi)
    rw [List.map_append, west, east_side, List.mem_append, List.mem_ofFn, List.mem_ofFn] at mem
    rcases mem with ⟨j,k⟩|⟨j,k⟩ <;> rw [←k] <;> exact Subtype.prop _
  · intro s
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (g s).continuous.congr (here s)
  · exact fun {s t} k => g.injective (ContinuousMap.ext fun v => by rw [here, here, k v.prop])
  · intro c hc
    obtain ⟨s, k⟩ := g.surjective ⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩
    refine ⟨s, fun v hv => (here s ⟨v, hv⟩).symm.trans ?_⟩
    rw [k]; rfl
  · intro s
    constructor
    · rw [←List.map_map, west, List.map_ofFn, (read s).1]
      exact congrArg List.ofFn (funext fun _ => here ..)
    · rw [←List.map_map, east_side, List.map_ofFn, (read s).2]
      exact congrArg List.ofFn (funext fun _ => here ..)

lemma BoundaryOrder.thin_iff (spec : BoundaryOrder S z east p q w e) (x : PlanarCords p q)
    (h : RepresentsColorings (cord a) x) :
    WebSector.CircleFree x ↔ SamplesNearEnds a.w S z east := by
  refine ⟨fun t => (sample_webSampling a spec x h).mono (fun _ k => k.some.sample_iff.mpr t),
      fun t => ?_⟩
  obtain ⟨_, ⟨k⟩, g⟩ := ((sample_webSampling a spec x h).and t).exists
  exact k.sample_iff.mp g

lemma BoundaryOrder.realizesMatching_iff (spec : BoundaryOrder S z east p q w e)
    (x : PlanarCords p q)
    (h : RepresentsColorings (cord a) x) (m) :
    RealizesMatching m w e x ↔ MatchesNearEnds a.w S z east m := by
  refine ⟨fun t => (sample_webSampling a spec x h).mono (fun _ k => k.some.matches_iff.mpr t),
      fun t => ?_⟩
  obtain ⟨_, ⟨k⟩, g⟩ := ((sample_webSampling a spec x h).and t).exists
  exact k.matches_iff.mp g

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines

open Function Set Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory PageCuts Skein.SignedDisk
open Skein.SignedDisk.TangleCategory Skein.SignedDisk.Generators Skein.SignedDisk.MovieMap
  Skein.SignedDisk.ResolutionCube Skein.SignedDisk.WebSector
open Manifold.SupportedIsotopy (axes)
open scoped Classical

variable {L : EndpointPairings}

structure OrderedFeet (S : Set L.All) (y : L.All → ℝ)
    (f : Bool → Configuration Manifold.Collars.planeDisk)
    (z : L.All → Manifold.Collars.planeDisk.X) where
  pins : Pins S y f z
  list : Bool → List L.All
  orderedList (ν) : OrderedList S y ν (list ν)
  ord (ν) : Ordered (f ν)
  points (ν) : (list ν).map z = List.ofFn (ord ν).atIndex

variable {S : Set L.All} {y : L.All → ℝ} {f : Bool → Configuration Manifold.Collars.planeDisk}
    {z : L.All → Manifold.Collars.planeDisk.X}

lemma Pins.site (h : Pins S y f z) (ν) :
    ((f ν).sites : Set _) = z '' {x ∈ S | x.1 = ν} :=
  (FramedFamily.spot_support _).symm.trans (h.sites ν)

lemma Pins.atIndex (h : Pins S y f z) (ν) :
    ∃ (u : List L.All) (o : Ordered (f ν)), OrderedList S y ν u ∧
      u.map z = List.ofFn o.atIndex := by
  let P := {x ∈ S | x.1 = ν}
  let b := yc ∘ z
  have inj : InjOn b P :=
    fun _ hx _ hy e => h.inj ν hx hy
      (Subtype.ext (axes.injective
        (Prod.ext e ((h.level _ hx.1).trans (h.level _ hy.1).symm))))
  have finite := P.toFinite.image b
  let A := finite.toFinset.orderEmbOfFin rfl
  have r : range A = b '' P :=
    (Finset.range_orderEmbOfFin ..).trans finite.coe_toFinset
  choose v hv e using fun i => r.subset (mem_range_self i)
  have inc : StrictMono (b ∘ v) := (funext e : b ∘ v = A) ▸ A.strictMono
  have range_v : range v = P := by
    apply Subset.antisymm (range_subset_iff.mpr hv)
    intro x hx
    obtain ⟨i, g⟩ := r.symm.subset (mem_image_of_mem b hx)
    exact ⟨i, inj (hv i) hx ((e i).trans g)⟩
  have rak : OrderedList S y ν (List.ofFn v) :=
    ⟨fun x => List.mem_ofFn.trans (Set.ext_iff.mp range_v x),
     List.pairwise_ofFn.mpr fun _ _ k => h.order _ (hv _).1 _ (hv _).1 (inc k)⟩
  refine ⟨List.ofFn v, ⟨_, z ∘ v, ?_, inc, ?_⟩, rak, List.map_ofFn⟩
  · intro x
    rw [range_comp, range_v, show z '' P = _ from (h.site ν).symm]
    rfl
  · intro x hx
    obtain ⟨i, ⟨hi, k⟩, rfl⟩ := (h.site ν).subset hx
    have bb := (h.blackboardFramed i hi).1
    rw [k, show tangentZ = vertical from axes.symm_apply_eq.mpr planeEquiv_vertical.symm,
        FramedPoints.w, dite_eq_left hx] at bb
    exact bb

def Pins.orderedFeet (h : Pins S y f z) : OrderedFeet S y f z :=
  ⟨h, fun ν => (h.atIndex ν).choose,
   fun ν => (h.atIndex ν).choose_spec.choose_spec.1,
   fun ν => (h.atIndex ν).choose_spec.choose,
   fun ν => (h.atIndex ν).choose_spec.choose_spec.2⟩

lemma blackboardFramed_bit (p : Configuration Manifold.Collars.planeDisk) (s) (hs : s ∈ p.sites) (b)
    (h : PlanarLines.BlackboardFramed b (p.w s tangentY) (p.w s tangentZ)) : positiveAt p s =
      b := by
  have lap : MovieMap.Blackboard (extendEnds p (plateCoords s)) := by
    rw [MovieMap.Blackboard, extendEnds_plateCoords, ← show planeEquiv tangentZ =
        (0, 1) from axes.apply_symm_apply _,
      transportConormal_eq]
    exact h.1
  have hue : compatibleSign b (extendEnds p (plateCoords s)) := by
    rw [compatibleSign, extendEnds_plateCoords, ← show planeEquiv tangentY =
        (1, 0) from axes.apply_symm_apply _,
      transportConormal_eq]
    exact h.2
  rw [Bool.eq_iff_iff, extendEnds_sign p s hs]
  have k := lap.compatibleSign_iff.mp hue
  split at k
  · exact iff_of_true k ‹_›
  exact iff_of_false (lt_asymm k) ‹_›

/-- Row gauge. -/
abbrev boundaryGauge (p : OrderedConfig) : BoundaryDegree :=
  ResolutionCube.rowModel.degree p.orderedDiagram.boundary

lemma boundaryGauge_n (p : OrderedConfig) : (boundaryGauge p).size = p.ord.n := by
  unfold boundaryGauge; rw [rowModel_orientedModel]; rfl

namespace OrderedFeet
variable (D : OrderedFeet S y f z)

def key (ν : Bool) : OrderedConfig := ⟨f ν, D.ord ν⟩

lemma level (ν) : PlanarFeet (D.key ν).orderedDiagram := by
  intro v hv
  obtain ⟨u, rfl⟩ := plateCoords_range.symm.subset (extendEnds_inDisk _ hv)
  obtain ⟨x, hx, rfl⟩ := (D.pins.site ν).subset ((extendEnds_mark _ u).mp hv)
  exact D.pins.level _ hx.1

lemma length (ν) : (D.list ν).length = (boundaryGauge (D.key ν)).size := by
  rw [boundaryGauge_n, ← List.length_map (f := z), D.points, List.length_ofFn]
  rfl

lemma count_eq (ν) : (boundaryGauge (D.key ν)).size = num S ν :=
  (D.length ν).symm.trans (D.orderedList ν).length

lemma signs (ν) :
    ResolutionCube.direction (D.key ν).orderedDiagram.boundary = (D.list ν).map sign := by
  change List.ofFn (positiveAt (f ν) ∘ (D.ord ν).atIndex) = _
  rw [← List.map_ofFn, ← D.points, List.map_map, List.map_inj_left]
  intro x hx
  have g := ((D.orderedList ν).mem _).mp hx
  have hu := D.pins.blackboardFramed _ g.1
  rw [g.2] at hu
  exact blackboardFramed_bit _ _ ((D.pins.site ν).symm.subset ⟨_, g, rfl⟩) _ hu

lemma boundaryOrder :
    PlanarLines.BoundaryOrder S z id (D.key false) (D.key true) (D.list false) (D.list true) where
  list := (D.orderedList false).append_mem (D.orderedList true)
  west _ h := (((D.orderedList false).mem _).mp h).2
  east_side _ h := (((D.orderedList true).mem _).mp h).2
  left := D.points _
  right := D.points _

lemma west (ν) :
    PlanarLines.BoundaryOrder {x ∈ S | x.1 = ν} z (fun _ => true) .nil (D.key ν) [] (D.list ν) where
  list := (D.orderedList ν).mem
  west _ h := by cases h
  east_side _ _ := rfl
  left := rfl
  right := D.points _

lemma east (ν) :
    PlanarLines.BoundaryOrder {x ∈ S | x.1 = ν} z (fun _ => false) (D.key ν) .nil (D.list ν) [] where
  list x := by rw [List.append_nil,(D.orderedList ν).mem]; rfl
  west _ _ := rfl
  east_side _ h := by cases h
  left := D.points _
  right := rfl

end OrderedFeet

lemma rise_pure (b : Bool) (h : ℤ) (n : ℕ) :
    totalDirection h (List.replicate n b) = n % 2 * WebSector.direction (changeShade h b) := by
  induction n generalizing h with
  | zero => simp [totalDirection_nil]
  | succ n ih =>
    rw [List.replicate_succ, totalDirection_cons, ih]
    rw [show h+1 = 1+h by omega, changeShade_add, changeShade_one, comp_apply]
    cases changeShade h b <;> simp [WebSector.direction] <;> omega

variable {F : PortSurface} {p : EndpointRows L F} {a : SinglePortEmbedding F} {R : ChartCover F}

abbrev GlobalOrder (p : EndpointRows L F) (a : SinglePortEmbedding F) :=
  OrderedFeet univ (ordinate p a) (placedConfig p a) (placedPoint p a)

def orderOfEmbedding (h : p.Compatible) (a : SinglePortEmbedding F) : GlobalOrder p a :=
  (fence_pins p a h).orderedFeet

abbrev LocalOrders (p : EndpointRows L F) (R : ChartCover F) :=
  ∀ i, OrderedFeet (block p i) (localY p) (fun ν => R.pick (p.endpoints ν) i) (R.pin p i)

def localOrders (h : p.Compatible) (k : R.CoversFeet p) : LocalOrders p R :=
  fun i => (R.chartCover_pins p h k i).orderedFeet

variable (D : LocalOrders p R) (chk : Checkered (ordinate p a)) (bal : Balanced p)

abbrev OrderedFeet.line (D : OrderedFeet S y f z) := PlanarCords (D.key false) (D.key true)

abbrev OrderedFeet.way (D : OrderedFeet S y f z) := DiskTangle (D.key false) (D.key true)

lemma localOrders_balanced (h : ∀ i, Nonempty (D i).line) : Balanced p := by
  intro i
  obtain ⟨x⟩ := h i
  have parity (ν) := (boundaryGauge ((D i).key ν)).parity
  suffices ((num (block p i) false:ℤ) % 2) = (num (block p i) true:ℤ) % 2 by omega
  rw [←(D i).count_eq, ←(D i).count_eq, parity, parity]
  exact congrArg (fun x : ℤ => x % 2) x.balanced

include chk bal

lemma localOrder_color (i ν) :
    orientedBoundaryColors ((D i).key ν).orderedDiagram.boundary =
      List.replicate (boundaryGauge ((D i).key ν)).size (phase p a i) := by
  apply List.ext_getElem?
  intro j
  rw [orientedColoring_getElem?, (D i).signs, List.getElem?_map, List.getElem?_replicate,
      ←(D i).length]
  split
  · rename_i h
    rw [List.getElem?_eq_getElem h, Option.map_some, alternating p a chk bal ((D i).orderedList ν)]
    unfold changeShade Lee.Diagram.checkerboardColor isEven
    simp only [Nat.even_iff, show ((j : ℤ) % 2 = 0) = (j % 2 = 0) by exact propext (by omega)]
    by_cases k : j % 2 = 0 <;> simp [k]
  · rename_i h
    rw [List.getElem?_eq_none (by omega)]
    rfl

lemma localOrder_height (i) :
    (boundaryGauge ((D i).key false)).charge = (boundaryGauge ((D i).key true)).charge := by
  have k (ν) : (boundaryGauge ((D i).key ν)).charge =
      (num (block p i) ν : ℤ) % 2 * WebSector.direction (changeShade 0 (phase p a i)) := by
    unfold boundaryGauge
    rw [rowModel_orientedModel]; change (degreeOfBoundary _).charge = _
    rw [←totalDirection_degreeOfBoundary, ←orientedBoundaryColors, localOrder_color D chk bal, rise_pure,
        (D i).count_eq]
  rw [k, k]
  congr 1
  have := bal i
  omega

lemma localOrder_draw (P : GeneratorData) (i) (x : (D i).line) (h : CircleFree x) :
    ∃ u : (D i).way, RepresentsColorings (cord u) x ∧
      PlanarProjection u.w ∧ ZeroLevel u.w ∧ SamplesNearEnds u.w (block p i) (R.pin p i) id := by
  have fit : AdmitsOrientation _ _ x := by
    obtain ⟨C, _, s, _⟩ := exists_universalColoring x.diagram
    refine ⟨s.recolor (const C (phase p a i)), ?_, ?_⟩
    · rw [leftBoundary_colorMap, List.map_const, leftBoundary_length, localOrder_color D chk bal]
    · rw [rightBoundary_colorMap, List.map_const, rightBoundary_length, localOrder_color D chk bal]
  obtain ⟨X, hX, k⟩ := P.draw _ _ ((D i).level false) ((D i).level true) x h fit
  obtain ⟨u, rfl⟩ := tangleEquiv.surjective X
  obtain ⟨g, l⟩ := flat_level u hX
  exact ⟨u, k, g, l, ((D i).boundaryOrder.thin_iff u x k).mp h⟩

omit bal

lemma localOrder_planarMatching (P : GeneratorData) {w e}
    (l : OrderedList univ (ordinate p a) false w)
    (r : OrderedList univ (ordinate p a) true e)
    (m : PlanarLines.PlanarMatching p w e) (i) :
    ∃ u : (D i).way, PlanarProjection u.w ∧ ZeroLevel u.w ∧ MatchesNearEnds u.w (block p i)
      (R.pin p i) id m.val := by
  have print := block_print p a m.property.1 m.property.2 l r
    ((D i).orderedList false) ((D i).orderedList true)
  have bal := balanced_of_fixed p m.property.2
  obtain ⟨x, hx⟩ := print.realizesMatching (by
    erw [Set.ext (D i).boundaryOrder.list]
    exact stable_of_fixed p m.property.2 i)
    ((D i).length _) ((D i).length _) (localOrder_height D chk bal i)
  obtain ⟨u, h, g, k, _⟩ := localOrder_draw D chk bal P i x hx.thin
  exact ⟨u, g, k, ((D i).boundaryOrder.realizesMatching_iff u x h m.val).mp hx⟩

omit chk

variable (K : GlobalOrder p a)

lemma land_planarMatching (P : GeneratorData) (ok : p.Compatible) (holds : R.CoversFeet p)
    (t : F.Port → Drawing Manifold.Collars.planeDisk)
    (g : ∀ i, PlanarProjection (t i))
    (lev : ∀ i, ZeroLevel (t i))
    (tint : ∀ i, SamplesNearEnds (t i) (block p i) (R.pin p i) id)
    {v} (dep : AssemblesFrame R t v) (u : K.way) (j : TransportsFrame v a.plateMap u.w) :
    PlanarProjection u.w ∧
    ∃ m : PlanarLines.PlanarMatching p (K.list false) (K.list true), MatchesNearEnds u.w univ
      (placedPoint p a) id m.val := by
  have h := dep.planarProjection j g lev
  obtain ⟨x, k, _⟩ := (P.planar _ ((planarProjection_iff u).mp h).1).1
  have thin :=
    (K.boundaryOrder.thin_iff u x k).mpr (dep.samplesNearEnds_of_components p j ok holds tint)
  have r := (K.orderedList false).completeOrder (K.orderedList true)
  obtain ⟨m, print, hx⟩ := present r.nodup r.all (K.length false) (K.length true) thin
  have tag := (K.boundaryOrder.realizesMatching_iff u x k m).mp hx
  exact ⟨h, ⟨m, print, dep.fixes p j ok holds tag⟩, tag⟩

variable {P Q : Manifold.Collars.OrientedManifold 2}

def productFrame (p : Configuration P) : Drawing P :=
  pullFrame (cylinder P) Prod.fst p.w

lemma TransportsFrame.productFrame_send {p : Configuration P}
    {j : Manifold.Collars.OrientedEmbedding P Q} {v : Drawing Q}
    (h : TransportsFrame (productFrame p) j v) : v = productFrame (Cylinder.pushConfig j p) := by
  funext y
  by_cases e : y ∈ range j.onCylinder.f
  · obtain ⟨x, rfl⟩ := e
    apply (placeHere j.onCylinder x).cancel.mp
    rw [h.read]
    unfold productFrame
    erw [(placeHere j.onCylinder x).smoothAt.pullFrame_comp FramedFamily.smoothAt_fst,
        show Prod.fst ∘ j.onCylinder.f = j.f ∘ Prod.fst from rfl,
        ←FramedFamily.smoothAt_fst.pullFrame_comp (placeHere j _).smoothAt, Cylinder.pushConfig_read]
  have n : y.1 ∉ range j.f := by
    rintro ⟨x, hx⟩
    exact e ⟨(x, y.2), Prod.ext hx rfl⟩
  have b : v y = 0 := by_contra fun b => e (h.reach b)
  erw [b, productFrame, FramedFamily.pullFrame_fst, Cylinder.pushConfig_off n]; rfl

def identityBand (p : Configuration P) : Cylinder.ExtendedDecoration (.bare p p) :=
  Cylinder.ExtendedDecoration.through (PhasedTangle.unphasedBoundary p)

lemma identityBand_productFrame (p : Configuration P) :
    (identityBand p).act.tangle.w = productFrame p :=
  congrArg PhasedTangle.Field.frame (Cylinder.ExtendedDecoration.act_through
      (PhasedTangle.unphasedBoundary p))

lemma productFrame_rod {p : OrderedConfig} (b : DiskTangle p p) (h : b.w = productFrame p.config) :
    tangleEquiv b = p.orderedDiagram.strand := by
  apply tangleEquiv_ext
  rw [h]
  funext v; apply DFunLike.ext; intro u
  apply planeEquiv.injective
  erw [boxChart.crop_planeEquiv, productFrame, FramedFamily.pullFrame_fst]
  exact orderedDiagram_frame p v.1 u.1

lemma productFrame_planarProjection {p : OrderedConfig} (b : DiskTangle p p)
    (h : b.w = productFrame p.config)
    (level : PlanarFeet p.orderedDiagram) : PlanarProjection b.w := by
  refine (flat_level b ?_).1
  unfold cord
  rw [productFrame_rod b h]
  exact ⟨fun v hv => level _ ((productRegion_holds _ v.1).mem.mp hv),
    fun v hv => p.orderedDiagram.hasBlackboardEnds _ ((productRegion_holds _ v.1).mem.mp hv)⟩

lemma productFrame_settles {p : OrderedConfig} (b : DiskTangle p p)
    (h : b.w = productFrame p.config) :
    RepresentsColorings (cord b) (through _) := by
  unfold cord; rw [productFrame_rod b h]
  exact representsColorings_via p.orderedDiagram.ends.edge.via

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
