import OAI.Geometry.Skein.CouponArray.DiskConfigurations
import OAI.Geometry.Skein.CouponArray.VertexLabels

/-!
Pairs of planar disk configurations give the vertex labels of a box. Bars transport those labels
naturally in the prism.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Function _root_.Topology
open Manifold.Gluing Skein
open LittleDisks FramedFamily CouponArray PhasedTangle TangleCategory
open scoped Classical

namespace Diagram

abbrev diskOpen : TopologicalSpace.Opens Plane :=
  ⟨disk 2, Metric.isOpen_ball⟩

abbrev diskVal : surface.X → smoothPlane.X := Subtype.val

lemma isLocalDiffeomorph_diskVal (x : surface.X) :
    LocalDiffeoAt surface smoothPlane diskVal x :=
  localDiffeoAt_val (A := smoothPlane) diskOpen x

lemma d_diskVal (x : surface.X) :
    derivAt surface smoothPlane diskVal x = ContinuousLinearMap.id ℝ Plane :=
  mfderiv_extChartAt_self (I := surface.atlas.I) (x := x)

lemma back_diskVal (w : DiskFrame) :
    pullFrame surface diskVal (show Frame smoothPlane from w) = w ∘ diskVal := by
  funext x
  change (w (diskVal x)).comp (derivAt surface smoothPlane diskVal x) = _
  rw [d_diskVal]
  rfl

variable {k l : ℕ} {P : OpenManifold k} {A : OpenManifold l} {s : Set P.X} {p : P.X}

lemma fiber_diskVal (hp : p ∈ s) (x : surface.X) :
    FiberwiseDiffeoAt P surface smoothPlane (diskVal ∘ Prod.snd) s (p, x) :=
  ⟨hp, ((isLocalDiffeomorph_diskVal x).smoothAt.comp smoothAt_snd).smoothGermWithin,
      isLocalDiffeomorph_diskVal x⟩

lemma regularAt_diskVal (hp : p ∈ s) (x : surface.X) (w : P.X → DiskFrame) :
    RegularFamilyAt P smoothPlane s w (p, diskVal x) ↔
      RegularFamilyAt P surface s (fun q => w q ∘ diskVal) (p, x) := by
  rw [show (fun q => w q ∘ diskVal) = pullFamily surface smoothPlane (diskVal ∘ Prod.snd) w from
    funext fun _ => (back_diskVal _).symm]
  exact ⟨(fiber_diskVal hp x).pull, (fiber_diskVal hp x).regularFamily_of_pullback⟩

lemma in_disk (x : Diagram.Plane) : x ∈ disk 2 ↔ ‖x‖ < 1 := by
  change dist x 0 < 1 ↔ _
  rw [dist_zero_right]

def extendFrame (a : Configuration Manifold.Collars.planeDisk) : DiskFrame :=
  fun x => if h : x ∈ disk 2 then a.w ⟨x, h⟩ else 0

lemma extendFrame_val (a : Configuration Manifold.Collars.planeDisk) :
    Diagram.extendFrame a ∘ diskVal = a.w :=
  funext fun x => dite_eq_left x.prop

lemma family_extendFrame {a : P.X → Configuration Manifold.Collars.planeDisk}
    (ha : SpotPlot P surface s a) :
    RegularFamily P smoothPlane s (Diagram.extendFrame ∘ a) := by
  rintro ⟨q, x⟩ hq
  by_cases hx : x ∈ disk 2
  · apply (regularAt_diskVal hq ⟨x, hx⟩ _).mpr
    rw [show (fun p => (Diagram.extendFrame ∘ a) p ∘ diskVal) = (fun p => (a p).w) from
      funext fun _ => extendFrame_val _]
    exact ha.1 _ hq
  · obtain ⟨_, K, hK, e⟩ := ha
    have : T2Space smoothPlane.X := inferInstanceAs (T2Space Diagram.Plane)
    have off : (diskVal '' K)ᶜ ∈ 𝓝 x :=
      (hK.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
        (fun ⟨y, _, h⟩ => hx (h ▸ y.prop))
    apply regularFamilyAt_zero.congr
    filter_upwards [self_mem_nhdsWithin, continuousWithinAt_snd.tendsto off]
      with z hz n
    simp only [comp_apply, Diagram.extendFrame]
    symm
    split
    · exact not_not.mp fun k => n ⟨_, e _ hz k, rfl⟩
    · rfl

def diskConfig (a : Configuration Manifold.Collars.planeDisk) : DiskConfig where
  frame := Diagram.extendFrame a
  regular x :=
    (family_extendFrame (constant_spot (P := R) (s := univ) a)
      ((0 : ℝ), x) trivial).slice trivial
  inside _ hx := (in_disk _).mp (by_contradiction fun n => hx (dite_eq_right n))

lemma diskConfig_inj : Injective diskConfig :=
  fun _ _ e => spot_ext ((extendFrame_val _).symm.trans
    ((congrArg (fun i => i.frame ∘ diskVal) e).trans (extendFrame_val _)))

lemma compact_span (hs : IsCompact s) {X : Type} [TopologicalSpace X] {R : P.X → Set X}
    {K : Set X} (k : IsCompact K) (e : ∀ p ∈ s, R p ⊆ K)
    (h : ∀ p ∈ s, ∀ x ∉ R p, ∀ᶠ z in fiberNhds s (p, x), z.2 ∉ R z.1) :
    IsCompact (⋃ p ∈ s, R p) := by
  let T := {z : P.X × X | z.1 ∈ s ∧ z.2 ∈ R z.1}
  have sub : T ⊆ s ×ˢ K := fun _ hz => ⟨hz.1, e _ hz.1 hz.2⟩
  have mono : closure T ∩ (s ×ˢ K) ⊆ T := by
    rintro ⟨p, x⟩ ⟨hc, hp, hx⟩
    refine ⟨hp, by_contradiction fun n => ?_⟩
    obtain ⟨_, hz, t⟩ := mem_closure_iff_nhds.mp hc _
      (eventually_nhdsWithin_iff.mp (h p hp x n))
    exact hz t.1 t.2
  have eq : T = closure T ∩ (s ×ˢ K) :=
    (subset_inter subset_closure sub).antisymm mono
  have eq₂ : Prod.snd '' T = ⋃ p ∈ s, R p := by
    ext x
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨⟨p, y⟩, ⟨hp, hx⟩, rfl⟩; exact ⟨p, hp, hx⟩
    · rintro ⟨p, hp, hx⟩; exact ⟨⟨p, x⟩, ⟨hp, hx⟩, rfl⟩
  rw [← eq₂, eq]
  exact ((hs.prod k).inter_left isClosed_closure).image continuous_snd

lemma back_diskConfig (hs : IsCompact s) {a : P.X → DiskConfig}
    (ha : DiskConfig.IsFamily P s a) :
    CompactFamily P surface s (fun p => (a p).frame ∘ diskVal) := by
  obtain ⟨_, _, k, e⟩ := ha.compact
  have t := compact_span hs k e (fun p hp x => (ha (p, x) hp).off hp)
  have sub : (⋃ p ∈ s, support (a p).frame) ⊆ range diskVal := by
    intro x hx
    obtain ⟨p, _, hx⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨x, (in_disk x).mpr ((a p).inside _ hx)⟩, rfl⟩
  have iv : IsInducing diskVal := .subtypeVal
  exact ⟨fun _ hp => (regularAt_diskVal hp _ _).mp (ha _ hp),
    _, (iv.isCompact_preimage_iff sub).mpr t,
    fun p hp _ hx => mem_iUnion₂.mpr ⟨p, hp, hx⟩⟩

lemma diskConfig_surj : Surjective diskConfig := by
  intro i
  let p : R.X := (0 : ℝ)
  obtain ⟨n, _, k, e⟩ := back_diskConfig (P := R) (s := {p})
    isCompact_singleton (DiskConfig.isFamily_const i)
  have m := fun x => (n (p, x) rfl).slice rfl
  obtain ⟨a, h⟩ := mk_spot m
    (k.of_isClosed_subset (closed_of_regularFrameAt m) (e p rfl))
  refine ⟨a, DiskConfig.ext (funext fun x => ?_)⟩
  change Diagram.extendFrame a x = _
  unfold Diagram.extendFrame
  split
  · exact congrFun h _
  · exact (not_not.mp (mt (fun t => (in_disk x).mpr (i.inside x t)) ‹_›)).symm

def asDiskConfig : Configuration Manifold.Collars.planeDisk ≃ DiskConfig :=
  Equiv.ofBijective diskConfig ⟨diskConfig_inj, diskConfig_surj⟩

lemma read_diskConfig (i : DiskConfig) :
    (asDiskConfig.symm i).w = i.frame ∘ diskVal := by
  obtain ⟨a, rfl⟩ := asDiskConfig.surjective i
  rw [Equiv.symm_apply_apply]
  exact (extendFrame_val _).symm

lemma IsFamily_back (hs : IsCompact s) {i : P.X → DiskConfig} (h : DiskConfig.IsFamily P s i) :
    SpotPlot P surface s (asDiskConfig.symm ∘ i) :=
  (back_diskConfig hs h).congr (fun _ _ => (read_diskConfig _).symm)

lemma extendFrame_map :
    (Boundary.plotStructure .bare surface).plot.Map DiskConfig.plot
      (fun c => asDiskConfig c.points) :=
  fun h => family_extendFrame (BoundaryFamilyOn.of_family h |>.spots)

lemma read_map :
    DiskConfig.plot.Map (Boundary.plotStructure .bare surface).plot
      (fun i => unphasedBoundary (asDiskConfig.symm i)) := by
  intro E _ _ _ s hs f h
  exact (BoundaryFamilyOn.of_unphased (P := vec E) (s := s) (d := fun p => unphasedBoundary
        (asDiskConfig.symm (f p)))
    (IsFamily_back (P := vec E) hs.compact h)).family

end Diagram

open Diagram

namespace VertexLabel

variable {P : Topology.Prism}

abbrev diskConfigAt (x : VertexLabel P) (p : P) := asDiskConfig (x.conf p)

lemma valid (x : VertexLabel P) :
    DiskConfig.plot.IsPlot x.diskConfigAt :=
  ((Boundary.valid P.cell).mpr x.pp).map extendFrame_map.piece

def ofDiskConfig (i : P → DiskConfig) (hi : DiskConfig.plot.IsPlot i) : VertexLabel P where
  conf p := asDiskConfig.symm (i p)
  pp := (Boundary.valid P.cell).mp (hi.map read_map.piece)

lemma round (i : P → DiskConfig) (hi : DiskConfig.plot.IsPlot i) (p : P) :
    (ofDiskConfig i hi).diskConfigAt p = i p :=
  asDiskConfig.apply_symm_apply _

lemma ext_diskConfigAt {x y : VertexLabel P} (e : ∀ p, x.diskConfigAt p = y.diskConfigAt p) :
    x = y :=
  ext (fun p => asDiskConfig.injective (e p))

end VertexLabel

end

end OAI.Geometry.Skein.CouponArray

namespace OAI

noncomputable section

open Set Function OAI.Geometry.LittleDisks _root_.CategoryTheory
open scoped Classical

namespace Topology.AffinePlot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set E} {X Y : Type} {f : s → X}

lemma isPlot_topInf {I : Type} [Finite I] (hs : Cell s) (Q : I → AffinePlot X) :
    (iInf Q).IsPlot f ↔ ∀ i, (Q i).IsPlot f := by
  constructor
  · rintro ⟨g, h, e⟩ i
    exact ⟨g, (piecewise_iInf _ hs).mp h i, e⟩
  · intro h
    obtain ⟨ρ, hρ⟩ := Geometry.Skein.PhasedTangle.exists_retract hs.nonempty
    have e : ∀ x : s, f (ρ x) = f x := fun x => congrArg _ (hρ x)
    exact ⟨f ∘ ρ, (piecewise_iInf _ hs).mpr (fun i => (h i).piecewise e), e⟩

lemma isPlot_induced_plot (hs : Cell s) (Q : AffinePlot Y) (g : X → Y) :
    (Q.induced g).IsPlot f ↔ Q.IsPlot (g ∘ f) :=
  ⟨fun h => h.map (q := g) (Map.piece fun a => a), IsPlot.induce hs⟩

lemma isPlot_and_plot (Q Q' : AffinePlot X) :
    (Q.and Q').IsPlot f ↔ Q.IsPlot f ∧ Q'.IsPlot f :=
  ⟨fun ⟨g, h, e⟩ => ⟨⟨g, ((piecewise_and ..).mp h).1, e⟩, ⟨g, ((piecewise_and ..).mp h).2, e⟩⟩,
    fun h => h.1.and h.2⟩

def batch (I : Type) (Q : AffinePlot X) : AffinePlot (I → X) :=
  iInf (fun i => Q.induced (· i))

lemma isPlot_batch_plot {I : Type} [Finite I] (hs : Cell s) (Q : AffinePlot X) {f : s → I → X} :
    (Q.batch I).IsPlot f ↔ ∀ i, Q.IsPlot (fun x => f x i) := by
  rw [batch, isPlot_topInf hs]
  exact forall_congr' fun _ => isPlot_induced_plot hs _ _

lemma IsPlot.globally {f : s → X} (h : (discrete X).IsPlot f)
    (hs : Cell s) (x y : s) :
    f x = f y := by
  obtain ⟨_, h, e⟩ := h
  rw [← e x, ← e y]
  exact h.eq_of_discrete hs.convex.isPreconnected x.prop y.prop

end Topology.AffinePlot

open OAI.Geometry.Skein.CouponArray.Diagram

namespace Geometry.Skein.CouponArray

variable {P Q : Topology.Prism} {m n k : ℕ} {a b c : ArrayIdx}

namespace Incidence

variable {M : Type} [One M]

/-- Placement by incoming index (identity if unused). -/
def zone (f : Incidence M m n) (i : Fin m) : M :=
  if h : ∃ j, f.hit i j then f.put h.choose_spec else 1

lemma reset (f : Incidence M m n) (i : Fin m) (h : ¬∃ j, f.hit i j) :
    f.zone i = 1 := dite_eq_right h

lemma mapAlgebra {f : Incidence M m n} {i j} (h : f.hit i j) :
    f.zone i = f.put h := by
  have t : ∃ j, f.hit i j := ⟨_, h⟩
  obtain rfl := f.right_unique h t.choose_spec
  exact dite_eq_left t

def plot (Q : Topology.AffinePlot M) (m n : ℕ) : Topology.AffinePlot (Incidence M m n) :=
  ((Topology.AffinePlot.discrete _).induced hit).and ((Q.batch _).induced zone)

lemma valid {F : P → Incidence M m n} (Q : Topology.AffinePlot M) :
    (plot Q m n).IsPlot F ↔
      (∀ x y, (F x).hit = (F y).hit) ∧ (∀ i, Q.IsPlot (fun x => (F x).zone i)) := by
  rw [plot, Topology.AffinePlot.isPlot_and_plot, Topology.AffinePlot.isPlot_induced_plot P.cell,
    Topology.AffinePlot.isPlot_induced_plot P.cell, Topology.AffinePlot.isPlot_batch_plot P.cell]
  refine and_congr ?_ Iff.rfl
  refine ⟨fun h => h.globally P.cell, fun e => ?_⟩
  rw [show hit ∘ F = (fun _ => (F P.point).hit) from funext fun _ => e _ _]
  exact .const _ P.cell _

end Incidence

namespace Incidence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Separation (LittleDisk E)]

lemma eval_zone (F : Incidence (PlacementFamily E P) m n) (p : P) (i) :
    (F.placementHom (PlacementFamily.eval p)).zone i = (F.zone i).get p := by
  by_cases h : ∃ j, F.hit i j
  · obtain ⟨j, t⟩ := h
    rw [mapAlgebra (show (F.placementHom (PlacementFamily.eval p)).hit i j from t), mapAlgebra t]
    rfl
  rw [reset _ _ h, reset (F.placementHom _) _ h]; rfl

lemma valid_eval (F : Incidence (PlacementFamily E P) m n) :
    (plot (LittleDisk.plot E) m n).IsPlot (fun p => F.placementHom (PlacementFamily.eval p)) := by
  refine (valid _).mpr ⟨fun _ _ => rfl, fun i => ?_⟩
  rw [show (fun x => (F.placementHom (PlacementFamily.eval x)).zone i) = (F.zone i).get from
    funext fun p => eval_zone F p i]
  exact (F.zone i).pp

end Incidence

namespace HorizontalBar

abbrev Pointwise := HorizontalBar (LittleDisk CouponArray.Plane)

def plot (m n : ℕ) : Topology.AffinePlot (Pointwise m n) :=
  (Incidence.plot (LittleDisk.plot CouponArray.Plane) m n).induced toIncidence

lemma valid_eval (F : HorizontalBar (Disk P) m n) :
    (plot m n).IsPlot F.eval :=
  Topology.AffinePlot.IsPlot.induce P.cell F.toIncidence.valid_eval

end HorizontalBar

namespace VerticalBar

abbrev Pointwise := VerticalBar (LittleDisk ℝ)

def plot (m n : ℕ) : Topology.AffinePlot (Pointwise m n) :=
  ((Incidence.plot (LittleDisk.plot ℝ) m n).induced toIncidence).and
    ((Topology.AffinePlot.discrete _).induced vertex)

lemma valid_eval (F : VerticalBar (Height P) m n) :
    (plot m n).IsPlot F.eval := by
  rw [plot, Topology.AffinePlot.isPlot_and_plot, Topology.AffinePlot.isPlot_induced_plot P.cell,
    Topology.AffinePlot.isPlot_induced_plot P.cell]
  exact ⟨F.toIncidence.valid_eval, .const _ P.cell F.vertex⟩

end VerticalBar

namespace Bar

def plot (a b : ArrayIdx) : Topology.AffinePlot (PointwiseBar a b) :=
  ((HorizontalBar.plot _ _).induced horizontal).and ((VerticalBar.plot _ _).induced vertical)

lemma valid_eval (F : BarFamily P a b) :
    (plot a b).IsPlot F.eval := by
  rw [plot, Topology.AffinePlot.isPlot_and_plot, Topology.AffinePlot.isPlot_induced_plot P.cell,
    Topology.AffinePlot.isPlot_induced_plot P.cell]
  exact ⟨F.horizontal.valid_eval, F.vertical.valid_eval⟩

end Bar

namespace HorizontalBar

private lemma sep_hor {f : Pointwise m n} {i k j}
    (u : f.hit i j) (v : f.hit k j) :
    ∀ {y}, y ∈ (f.zone i).closedBall → y ∈ (f.zone k).closedBall → i = k := by
  rw [Incidence.mapAlgebra u, Incidence.mapAlgebra v]
  intro _ h e
  exact by_contradiction fun ne => Set.disjoint_left.mp (f.separated u v ne) h e

/-- Horizontal action via the constructor used for pictures. -/
def hor (f : Pointwise m n) : HorizontalPlacement (Fin m) (Fin n) where
  uses := f.hit
  uniq := f.right_unique
  zone := f.zone
  reset := f.reset
  sep u v := sep_hor (f := f) u v

lemma hor_seq (f : Pointwise m n) (g : Pointwise n k) :
    (f.seq g).hor = f.hor.seq g.hor := by
  refine HorizontalPlacement.ext (PartialPlacement.ext (fun _ _ => Iff.rfl) ?_)
  rintro i l ⟨j, (u : f.hit i j), (v : g.hit j l)⟩
  rw [HorizontalPlacement.zone_seq (show f.hor.uses i j from u) (show g.hor.uses j l from v)]
  change (f.toIncidence.seq g.toIncidence).zone i = g.zone j * f.zone i
  rw [Incidence.mapAlgebra u, Incidence.mapAlgebra v, Incidence.mapAlgebra
      (show (f.toIncidence.seq g.toIncidence).hit i l from ⟨j, u, v⟩)]
  exact Incidence.put_comp u v

lemma hor_pick (e : Fin n ↪ Fin m) :
    (pick (LittleDisk CouponArray.Plane) e).hor = HorizontalPlacement.pick e :=
  HorizontalPlacement.ext (PartialPlacement.ext (fun _ _ => Iff.rfl) (fun i j h =>
    Incidence.mapAlgebra (show (pick (LittleDisk CouponArray.Plane) e).hit i j from h)))

lemma hor_id : (id (LittleDisk CouponArray.Plane) m).hor = HorizontalPlacement.one :=
  hor_pick (.refl (Fin m))

lemma hor_map :
    (plot m n).Map (HorizontalPlacement.plot _ _) hor := fun h => h

lemma mark_map (j : Fin n) :
    ((plot m n).prod (DiskConfig.plot.batch (Fin m))).Map DiskConfig.plot
      (fun a => a.1.hor.mark a.2 j) :=
  fun h => HorizontalPlacement.mark_ok (hor_map h.1) h.2 j

def cast (f : HorizontalBar (Disk P) m n) (x : Fin m → VertexLabel P) (j : Fin n) : VertexLabel P :=
  VertexLabel.ofDiskConfig _ ((f.valid_eval.prod ((Topology.AffinePlot.isPlot_batch_plot P.cell _
    (f := fun p i => (x i).diskConfigAt p)).mpr (fun i => (x i).valid))).map (Topology.AffinePlot.Map.piece (mark_map j)))

lemma diskConfigAt_cast (f : HorizontalBar (Disk P) m n) (x : Fin m → VertexLabel P) (j : Fin n) (p : P) :
    (f.cast x j).diskConfigAt p =
      (f.eval p).hor.mark (fun i => (x i).diskConfigAt p) j :=
  VertexLabel.round ..

lemma cast_pick (e : Fin n ↪ Fin m) (x : Fin m → VertexLabel P) :
    (pick _ e).cast x = x ∘ e := by
  funext j
  apply VertexLabel.ext_diskConfigAt; intro p
  rw [diskConfigAt_cast, show (pick _ e).eval p = pick (LittleDisk CouponArray.Plane) e from rfl,
    hor_pick, HorizontalPlacement.mark_pick]
  rfl

lemma cast_id (x : Fin m → VertexLabel P) : (id _ m).cast x = x :=
  cast_pick (.refl _) x

lemma cast_seq (f : HorizontalBar (Disk P) m n) (g : HorizontalBar (Disk P) n k)
    (x : Fin m → VertexLabel P) :
    (f.seq g).cast x = g.cast (f.cast x) := by
  funext j
  apply VertexLabel.ext_diskConfigAt; intro p
  rw [diskConfigAt_cast, diskConfigAt_cast, show (f.seq g).eval p = (f.eval p).seq (g.eval p) from rfl,
    hor_seq, HorizontalPlacement.mark_seq]
  simp only [diskConfigAt_cast]

end HorizontalBar

namespace Bar

/-- Action on labels, natural in the prism. -/
def cast (f : BarFamily P a b) (x : Labels P a) : Labels P b :=
  fun j k => f.horizontal.cast (fun i => x i (f.vertical.vertex k)) j

lemma cast_id (x : Labels P a) :
    (id _ _ a).cast x = x := by
  funext j k
  exact congrFun (HorizontalBar.cast_id _) _

lemma cast_seq (f : BarFamily P a b) (g : BarFamily P b c)
    (x : Labels P a) :
    (f.seq g).cast x = g.cast (f.cast x) := by
  funext j k
  exact congrFun (HorizontalBar.cast_seq f.horizontal g.horizontal _) _

lemma cast_pick (e : Fin b.1 ↪ Fin a.1) (g : VerticalBar (Height P) a.2 b.2)
    (x : Labels P a) :
    (⟨.pick _ e, g⟩ : BarFamily P a b).cast x = fun j k => x (e j) (g.vertex k) := by
  funext j k
  exact congrFun (HorizontalBar.cast_pick e _) j

lemma cast_inert {f : BarFamily P a b} (s : f.Inert)
    (x : Labels P a) {i j} (h : f.hit i j) :
    (f.cast x).edge j = x.edge i := by
  rcases f with ⟨u, v⟩
  obtain ⟨⟨e, rfl⟩, ⟨d, rfl⟩⟩ := s
  rw [cast_pick]
  rw [Prod.ext (show i.1 = e j.1 from h.1) (show i.2 = d.index j.2 from h.2)
    (y := (e j.1, d.index j.2))]
  rfl

end Bar
end Geometry.Skein.CouponArray

end

end OAI
