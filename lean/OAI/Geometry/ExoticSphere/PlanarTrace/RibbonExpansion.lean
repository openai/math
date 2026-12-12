import OAI.Geometry.ExoticSphere.PlanarTrace.PairedLanes

/-!
A narrow ribbon in an axial chart expands into two lanes whose positions are determined by the
framing.
-/

/-!
## Red ribbon in an axial chart

Generic geometry of expansion at small radius.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart Disk.WritheRelations Disk.Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

abbrev axialInterval := Icc (-1 : ℝ) 1

lemma sign_mem (s) : PlanarTrace.sign s ∈ axialInterval := abs_le.mp (sign_abs s).le

def Narrow (v : ℝ × ℝ) := ‖zip2 v‖ < 1

def lateralOf (x : Solid) := (x.1.2, x.2)

lemma Narrow.mem_cylinder {v} (h : Narrow v) {t} (m : t ∈ axialInterval) :
    axisPoint t v ∈ barrel := ⟨abs_le.mpr m, h.le⟩

lemma narrow_zero : Narrow (0, 0) := by simp [Narrow, zip2_zero]

lemma axialCoord_at_boundary {x} (h : Narrow (lateralOf x)) (m : x ∈ rim) :
    ∃ s, axisCoord x = PlanarTrace.sign s := by
  have e := m.1.1.eq_or_lt.resolve_right (fun k => m.2 ⟨k, h⟩)
  rcases (abs_eq zero_le_one).mp e with e|e
  · exact ⟨true, e⟩
  exact ⟨false, e⟩

lemma axle_mem {x} (m : x ∈ barrel) : axisCoord x ∈ axialInterval := abs_le.mp m.1

lemma standardNormal_one (y x) : standardNormal 1 y x = zip2 (x.2, y-x.1.2) := one_smul ..

lemma standardNormal_iff (y t r v k) :
    standardNormal 1 y (axisPoint t v) = r • offset k ↔ v = (y+r*strandY k, 0) := by
  rcases v with ⟨x, z⟩
  simp [standardNormal_one, offset, axisPoint, ← map_smul, zip2.injective.eq_iff,
    sub_eq_iff_eq_add, neg_add_eq_sub]
  constructor <;> (rintro ⟨a, b⟩; constructor <;> linarith)

lemma standardNormal_scale (b y x) : b • standardNormal 1 y x = standardNormal b y x :=
  congrArg _ (standardNormal_one ..)

lemma d_standardNormal (b y x v) :
    derivAt ambientSpace (TangleCategory.Euclidean 2) (standardNormal b y) x v = b • radial v := by
  have e : standardNormal b y = (fun x => b • radial x + b • zip2 (0, y)) := by
    funext x
    rw [← smul_add, radial, standardNormal, ← map_add]
    simp [sub_eq_add_neg, add_comm]
  rw [e]
  erw [((smoothAt_const (B := R) b).smul (smoothAt_radial x)).d_add
      (smoothAt_const (B := TangleCategory.Euclidean 2) _),
    d_const, add_zero, d_radial_scaled]

structure ParallelLanes (sea : Option Bool) where
  normalCoords : Solid → Skein.Euclidean 2
  verticalFrame : ℝ → Skein.Euclidean 2
  laneCoords : ℝ → Fin 2 → ℝ → ℝ × ℝ
  center : ℝ → ℝ × ℝ
  level (t v r k) :
    normalCoords (axisPoint t v) = r • offset k ↔ v = laneCoords r k t
  base (k t) : laneCoords 0 k t = center t
  limit (k t) : t ∈ axialInterval → Tendsto (fun q : ℝ × ℝ => laneCoords q.1 k q.2) (𝓝 (0, t)) (𝓝 (center t))
  translate_normalCoords (x t) :
    normalCoords (translateHeight x t) = normalCoords x + t • verticalFrame (axisCoord x)
  narrow (t) : t ∈ axialInterval → Narrow (center t)
  boundary_formula (s) : ∀ᶠ t in 𝓝 (PlanarTrace.sign s), ∀ v,
    normalCoords (axisPoint t v) = standardNormal 1 (PairedLanes.centerY sea s) (axisPoint t v)

variable {sea : Option Bool}

def StandardFrame (L : ParallelLanes sea) (t y : ℝ) :=
  ∀ᶠ u in 𝓝 t, ∀ v, L.normalCoords (axisPoint u v) = standardNormal 1 y (axisPoint u v)

lemma StandardFrame.narrowBand_reparam {L : ParallelLanes sea} {t y} (h : StandardFrame L t y) (r k) :
    L.laneCoords r k t = (y + r * strandY k, 0) :=
  (standardNormal_iff y t ..).mp ((h.self_of_nhds _).symm.trans ((L.level ..).mpr rfl))

variable {M : OpenManifold 3} {o : Orientation.Field M} {c : Chart o}
  {m : ColoredLink M} {g : M.X → Skein.Euclidean 2} {K : Set M.X} {b r : ℝ} {L : ParallelLanes sea}

structure AxialStrand (sea : Option Bool) (w : BarrelFrame) : Prop where
  shape (x) : x ∈ barrel → (x ∈ TangleCategory.support w ↔ ∃ p, sea = some p ∧ lateralOf x = (0, 0))
  axis_frame (p) : sea = some p → ∀ᶠ t in 𝓝ˢ axialInterval, ∀ v, w (spine t) v = Boundary.signedFrame p (normalCoords v)

def SupportOnLanes (L : ParallelLanes sea) (r : ℝ) (w : BarrelFrame) :=
  ∀ t ∈ axialInterval, ∀ v,
    (axisPoint t v ∈ barrel ∩ TangleCategory.support w ↔
      (∃ k, v = L.laneCoords r k t) ∨ (∃ p, sea = some p ∧ v = (0, 0)))

structure FramedLanes (L : ParallelLanes sea) (r : ℝ) (w : BarrelFrame) : Prop where
  lanes : SupportOnLanes L r w
  lane_frame (t) : t ∈ axialInterval → ∀ k, w (axisPoint t (L.laneCoords r k t)) Diagram.vertical = r⁻¹ • L.verticalFrame t
  axial_frame (t) : t ∈ axialInterval → ∀ p, sea = some p → w (spine t) Diagram.vertical = firstUnit

structure RedStrandChart (L : ParallelLanes sea) (b : ℝ) (c : Chart o) (m : ColoredLink M)
    (g : M.X → Skein.Euclidean 2) (K : Set M.X)
    : Prop extends TubularNeighborhood m g K, AxialStrand sea (c.read m.blue) where
  connected : IsConnected (TangleCategory.support m.red)
  red (t) : t ∈ axialInterval → ∀ v,
    (axisPoint t v ∈ barrel ∩ TangleCategory.support (c.read m.red) ↔ v = L.center t)
  scale_pos : 0 < b
  color (t) : t ∈ axialInterval →
    g ∘ c.f =ᶠ[𝓝 (axisPoint t (L.center t))] (fun x => b • L.normalCoords x)

def AgreesNear (L : ParallelLanes sea) (b : ℝ) (c : Chart o)
    (g : M.X → Skein.Euclidean 2) (K : Set M.X) (x : Solid) :=
  LocalDiffeoAt ambientSpace M c.f x ∧ c.f x ∈ interior K ∧
    g ∘ c.f =ᶠ[𝓝 x] (fun x => b • L.normalCoords x)

lemma AgreesNear.near {x} (w : AgreesNear L b c g K x) :
    ∀ᶠ y in 𝓝 x, AgreesNear L b c g K y :=
  w.1.near.and ((w.1.continuous.eventually (isOpen_interior.eventually_mem w.2.1)).and
    w.2.2.eventually_nhds)

lemma level_agreesNear {t v} (w : AgreesNear L b c g K (axisPoint t v)) (pos : 0 < b) :
    OnOffsetLevel c g K (b*r) (axisPoint t v) ↔ ∃ k, v = L.laneCoords r k t := by
  unfold OnOffsetLevel
  rw [and_iff_right (interior_subset w.2.1)]
  refine exists_congr fun k => ?_
  erw [← Function.comp_apply (f := g), w.2.2.eq_of_nhds, mul_smul,
      (smul_right_injective _ pos.ne').eq_iff, L.level]

structure PairedExpansion (L : ParallelLanes sea) (b : ℝ) (c : Chart o) (m : ColoredLink M)
    (g : M.X → Skein.Euclidean 2) (K : Set M.X) (r : ℝ) : Prop
    extends RedStrandChart L b c m g K, RegularRadius m g K (b*r) where
  radius_bound : SmallRadius r
  narrow (k t) : t ∈ axialInterval → Narrow (L.laneCoords r k t)
  agreesNear (k t) : t ∈ axialInterval → AgreesNear L b c g K (axisPoint t (L.laneCoords r k t))
  catches (x) : x ∈ barrel → OnOffsetLevel c g K (b*r) x → AgreesNear L b c g K x
  extendsOnTube : ∀ᶠ t in 𝓝 (-1 : ℝ), ExtendsOnTube c g K b r (PairedLanes.centerY sea false) t

lemma smallRadius_eventually : ∀ᶠ r in 𝓝[>] (0 : ℝ), SmallRadius r :=
  Eventually.and (eventually_mem_nhdsWithin)
    ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds)

lemma scale_pos (p : 0 < b) :
    Tendsto (fun r => b*r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (tendsto_const_nhds (x:=b)).mul (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds),
      eventually_mem_nhdsWithin.mono fun _ i => mul_pos p i⟩

lemma StandardFrame.shift {t y} (p : StandardFrame L t y) (v b) :
    (fun x => b • L.normalCoords x) =ᶠ[𝓝 (axisPoint t v)] standardNormal b y := by
  filter_upwards [(continuous_axisCoord.continuousAt (x := axisPoint t v)).eventually p] with x e
  exact (congrArg (b • ·) (e (lateralOf x))).trans (standardNormal_scale ..)

namespace RedStrandChart
variable (h : RedStrandChart L b c m g K)
include h

lemma center {t} (m : t ∈ axialInterval) :
    AgreesNear L b c g K (axisPoint t (L.center t)) :=
  have r := (h.red t m _).mpr rfl
  ⟨c.regular r.1, h.inside ((c.regular r.1).supp_iff.mp r.2), h.color t m⟩

lemma extendsOnTube {t y} (m : t ∈ axialInterval) (p : StandardFrame L t y) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t), ExtendsOnTube c g K b q.1 y q.2 := by
  have e : L.center t = (y,0) := by simpa [L.base] using p.narrowBand_reparam 0 0
  have w := h.center m
  rw [e] at w
  exact extendsOnTube_here ((h.red _ m _).mpr e.symm).1 w.2.1 (w.2.2.trans (p.shift ..))

lemma eventually_pairedExpansion [T2Space M.X] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), PairedExpansion L b c m g K r := by
  have a : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ k, ∀ t ∈ axialInterval,
      Narrow (L.laneCoords r k t) ∧ AgreesNear L b c g K (axisPoint t (L.laneCoords r k t)) := by
    refine eventually_all.mpr fun k => eventually_uniform_on isCompact_Icc fun t i => ?_
    have z := L.limit k t i
    have j : Tendsto (fun q : ℝ × ℝ => axisPoint q.2 (L.laneCoords q.1 k q.2))
        (𝓝 (0, t)) (𝓝 (axisPoint t (L.center t))) :=
      (continuousAt_snd.prodMk_nhds (continuousAt_fst.tendsto.comp z)).prodMk_nhds (continuousAt_snd.tendsto.comp z)
    exact (z.eventually (zip2.continuous.norm.continuousAt.eventually
      (eventually_lt_nhds (L.narrow t i)))).and (j.eventually (h.center i).near)
  have d := charge_near h.toTubularNeighborhood (c := c) (P := AgreesNear L b c g K) (by
    rintro ⟨⟨t, y⟩, z⟩ i
    have j := axle_mem i.1
    have e := (h.red t j (y, z)).mp i
    change ∀ᶠ x in 𝓝 (axisPoint t (y, z)), _
    rw [e]
    exact (h.center j).near)
  have u := (h.extendsOnTube (sign_mem false) (L.boundary_formula false)).curry_nhds
  filter_upwards [(PlanarTrace.scale_pos h.scale_pos).eventually (h.toTubularNeighborhood.regularRadius.and d),
      smallRadius_eventually,
    (a.and u).filter_mono nhdsWithin_le_nhds] with r ⟨s, c⟩ k ⟨y, z⟩
  exact ⟨h, s.pos, s.clear, k, fun i t j => (y i t j).1, fun i t j => (y i t j).2, c, z⟩

end RedStrandChart

namespace PairedExpansion
variable (h : PairedExpansion L b c m g K r)
include h

abbrev pairedLanes : PairedLanes := ⟨sea, r, h.radius_bound⟩

abbrev localDiagram (_h : PairedExpansion L b c m g K r) := c.read (parallelFrame m g K (b*r))

lemma onOffsetLevel_lane (k) {t} (m : t ∈ axialInterval) :
    OnOffsetLevel c g K (b*r) (axisPoint t (L.laneCoords r k t)) :=
  (level_agreesNear (h.agreesNear k _ m) h.scale_pos).mpr ⟨k, rfl⟩

lemma supportOnLanes : SupportOnLanes L r h.localDiagram := by
  intro t i v
  by_cases m : axisPoint t v ∈ barrel
  · erw [mem_inter_iff, and_iff_right m, reference h.toRegularRadius (c.regular m),
      h.shape _ m, or_comm]
    refine or_congr ?_ .rfl
    constructor
    · intro j
      exact (level_agreesNear (h.catches _ m j) h.scale_pos).mp j
    rintro ⟨k, rfl⟩
    exact h.onOffsetLevel_lane k i
  refine ⟨fun j => (m j.1).elim, ?_⟩
  rintro (⟨k,rfl⟩ | ⟨_,_,rfl⟩)
  · exact (m ((h.narrow k _ i).mem_cylinder i)).elim
  exact (m (narrow_zero.mem_cylinder i)).elim

lemma axialStrand {p} (e : sea = some p) :
    ∀ᶠ t in 𝓝ˢ axialInterval, ∀ v, h.localDiagram (spine t) v = Boundary.signedFrame p
      (normalCoords v) := by
  refine eventually_nhdsSet_iff_forall.mpr fun t i => ?_
  have s : Continuous spine := (continuous_id.prodMk continuous_const).prodMk continuous_const
  filter_upwards [(h.axis_frame p e).filter_mono (nhds_le_nhdsSet i),
    s.continuousAt.eventually (c.regular (narrow_zero.mem_cylinder i)).near] with u k j v
  have x : spine u ∈ TangleCategory.support (c.read m.blue) := by
    intro n
    have z := k Diagram.vertical
    rw [n] at z
    have y := congrArg (fun a : Skein.Euclidean 2 => a 0) z
    simp [Boundary.signedFrame_apply, Diagram.vertical, normalCoords, zip2_fst, zip2_snd] at y
  erw [localDiagram, reference_blue h.toRegularRadius j x, k]

lemma framedLanes : FramedLanes L r h.localDiagram := by
  refine ⟨h.supportOnLanes, fun t i k => ?_, fun t i p e => ?_⟩
  · let x := axisPoint t (L.laneCoords r k t)
    have w := h.agreesNear k t i
    have s : SmoothAt ambientSpace (TangleCategory.Euclidean 2) (g ∘ c.f) x :=
      w.1.smoothAt.comp_smoothMap (h.smoothAt _ (interior_subset w.2.1))
    have v :
        derivAt ambientSpace (TangleCategory.Euclidean 2) (g ∘ c.f) x Diagram.vertical =
          b • L.verticalFrame t := by
      refine vertical_d_plane s ?_
      have d : Tendsto (translateHeight x) (𝓝 0) (𝓝 x) := by simpa only [ContinuousAt,translateHeight_zero] using (translateHeight_smooth x).continuous
      rw [w.2.2.eq_of_nhds]
      filter_upwards [d.eventually w.2.2] with z e
      refine e.trans ?_
      rw [L.translate_normalCoords, smul_add, smul_comm]
      rfl
    erw [localDiagram, (h.onOffsetLevel_lane k i).frame h.toRegularRadius w.1, smul_apply, v,
        mul_inv_rev, mul_smul,
      inv_smul_smul₀ h.scale_pos.ne']
  rw [((h.axialStrand e).filter_mono (nhds_le_nhdsSet i)).self_of_nhds]
  simp [Boundary.signedFrame_apply, Diagram.vertical, normalCoords, zip2_fst, zip2_snd, firstUnit]

lemma support_at_end (s) {t} (i : t ∈ axialInterval) (p : StandardFrame L t (h.pairedLanes.y s))
    (v : ℝ × ℝ) :
    axisPoint t v ∈ barrel ∩ TangleCategory.support h.localDiagram ↔ ∃ a, v = (h.pairedLanes.strandHeight s a,
        0) := by
  rw [h.supportOnLanes _ i]
  simp_rw [p.narrowBand_reparam]
  exact ⟨by
    rintro (⟨k,rfl⟩|⟨p,e,rfl⟩)
    · exact ⟨.inl k, rfl⟩
    exact ⟨.inr ⟨p, e⟩, rfl⟩, by
    rintro ⟨k|p,rfl⟩
    · exact Or.inl ⟨k, rfl⟩
    exact Or.inr ⟨p.1, p.2, rfl⟩⟩

lemma frame_at_end (s) {t} (i : t ∈ axialInterval) (p : StandardFrame L t (h.pairedLanes.y s))
    (a) : ∀ᶠ u in 𝓝 t, ∀ v,
      h.localDiagram ((u, h.pairedLanes.strandHeight s a), 0) v = h.pairedLanes.endpointFrame a
        (normalCoords v) := by
  rcases a with k | p'
  · have w := h.agreesNear k _ i
    rw [p.narrowBand_reparam] at w
    filter_upwards [((tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds
      tendsto_const_nhds).eventually w.near, p.eventually_nhds]
      with u w (q : StandardFrame L u (h.pairedLanes.y s)) v
    change AgreesNear _ _ _ _ _ (axisPoint u (h.pairedLanes.strandHeight s (.inl k), 0)) at w
    have z := (level_agreesNear w h.scale_pos).mpr ⟨k, (q.narrowBand_reparam r k).symm⟩
    change (h.localDiagram (axisPoint u (h.pairedLanes.strandHeight s (.inl k), 0))) v = _
    erw [localDiagram, z.frame h.toRegularRadius w.1, d_congr (w.2.2.trans (q.shift ..)),
      smul_apply, d_standardNormal, mul_inv_rev, mul_smul, inv_smul_smul₀ h.scale_pos.ne', radial_baton]
    rfl
  exact (h.axialStrand p'.2).filter_mono (nhds_le_nhdsSet i)

lemma connectedExpansion [T2Space M.X] : ConnectedExpansion h.pairedLanes c m g K b := by
  refine ⟨h.connected, h.toRegularRadius, h.extendsOnTube, h.pairedLanes.boundaryMatching
      (fun _ i =>
    (c.regular i.1).pull (h.toRegularRadius.tidy.frameRegularity _)) ?_
    (fun s => h.frame_at_end s (sign_mem s) (L.boundary_formula _))⟩
  intro x i k
  have m := axle_mem i.1
  have n : Narrow (lateralOf x) := by
    rcases (h.supportOnLanes _ m (lateralOf x)).mp ⟨i.1,k⟩ with ⟨j,e⟩ | ⟨_,_,e⟩
    · exact e.symm ▸ h.narrow j _ m
    exact e.symm ▸ narrow_zero
  obtain ⟨s, e⟩ := axialCoord_at_boundary n i
  have p : StandardFrame L (axisCoord x) (h.pairedLanes.y s) := e.symm ▸ L.boundary_formula s
  obtain ⟨a, u⟩ := (h.support_at_end s m p (lateralOf x)).mp ⟨i.1, k⟩
  exact ⟨s, a, e, Prod.mk.inj u⟩

lemma flat (p : ∀ t ∈ axialInterval, StandardFrame L t (PairedLanes.centerY sea false)) :
    EqOn h.localDiagram h.pairedLanes.boundaryOrder.line barrel := by
  rintro ⟨⟨t, y⟩, z⟩ i
  have j := axle_mem i
  by_cases k : ∃ a, (y, z) = (h.pairedLanes.strandHeight false a, 0)
  · obtain ⟨a, e⟩ := k
    obtain ⟨d, rfl⟩ := h.pairedLanes.ordering_surj false a
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact DFunLike.ext _ _ (fun v =>
      ((h.frame_at_end false (axle_mem i) (p t (axle_mem i)) _).self_of_nhds v).trans
      ((congrArg (fun f : Skein.Euclidean 2 ≃L[ℝ] Skein.Euclidean 2 => f (normalCoords v))
        (h.pairedLanes.frame false d).symm).trans (h.pairedLanes.boundaryOrder.line_at d t v).symm))
  refine (zero_of_off (fun m => k ((h.support_at_end false j (p t j) _).mp ⟨i, m⟩))).trans ?_
  refine (zero_of_off (fun m => ?_)).symm
  obtain ⟨a, u, v⟩ := (h.pairedLanes.mem_boundary_iff ..).mp m
  exact k ⟨a, Prod.ext u v⟩

end PairedExpansion

def LocalEvaluation (sea : Option Bool) (b : ℝ) (c : Chart o) (m : ColoredLink M)
    (g : M.X → Skein.Euclidean 2) (K : Set M.X) (l : MarkedMatching) (d : Degree) :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ j : SmallRadius r,
    Presentation m (singleSlot (parallelFrame m g K (b*r)) c (PairedLanes.port ⟨sea, r, j⟩) l) d

variable [T2Space M.X]

lemma LocalReplacement.evaluation_difference {n g' K'} (p : LocalReplacement c m n g g' K K')
    (a : 0 < b) {l d e}
    (left : LocalEvaluation sea b c m g K l d)
    (right : LocalEvaluation sea b c n g' K' l e) :
    GradedRelation o m n (d - e) := by
  obtain ⟨_, q, ⟨_, u⟩, _, v⟩ := (((scale_pos a).eventually p.agree).and (left.and right)).exists
  exact .meet u v ⟨⟨.refl _, fun _ => ⟨.rfl, rfl, .refl _⟩⟩,
    fun _ i => q (exterior_iff.mp i ())⟩

lemma RedStrandChart.flat {L : ParallelLanes none}
    (h : RedStrandChart L b c m g K)
    (p : ∀ t ∈ axialInterval, StandardFrame L t 0) :
    LocalEvaluation none b c m g K (markedMatching .capCup) 0 := by
  have z : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ axialInterval, ExtendsOnTube c g K b r 0 t :=
    (eventually_uniform_on isCompact_Icc (fun t i => h.extendsOnTube i (p t i))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h.eventually_pairedExpansion, z] with r s z
  exact ⟨s.radius_bound, ConnectedExpansion.flat s.connectedExpansion z (s.flat p)⟩

lemma RedStrandChart.twirl {L : ParallelLanes none}
    (h : RedStrandChart L b c m g K)
    (price : ∀ {r w}, 0 < r → FramedLanes L r w → CrossingData w [(0, true), (0, true)] ∧
        Turning w 1) :
    LocalEvaluation none b c m g K (markedMatching .capCup) (writheShift (-2)) := by
  filter_upwards [h.eventually_pairedExpansion] with r s
  obtain ⟨rates, turning⟩ := price s.radius_bound.1 s.framedLanes
  exact ⟨s.radius_bound, ConnectedExpansion.twirl s.connectedExpansion rates turning⟩

lemma RedStrandChart.cross {p} {L : ParallelLanes (some p)}
    (h : RedStrandChart L b c m g K) (e)
    (price : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w, FramedLanes L r w → CrossingData w (crossingOrder false e) ∧
        PositiveVertical w) :
    LocalEvaluation (some p) b c m g K (markedMatching (.capCupThrough false true))
      (writheShift (-Disk.Matching.sign (if p then e else !e))) := by
  filter_upwards [h.eventually_pairedExpansion, price] with r s q
  obtain ⟨rates, sky⟩ := q _ s.framedLanes
  exact ⟨s.radius_bound, ConnectedExpansion.cross s.connectedExpansion rates sky⟩

lemma lane {w} (s : FramedLanes L r w)
    {x : Solid} (i : x ∈ barrel) (m : x ∈ TangleCategory.support w) :
    w x Diagram.vertical = r⁻¹ • L.verticalFrame (axisCoord x) ∨ ∃ p, sea = some p ∧
      w x Diagram.vertical = firstUnit := by
  rcases x with ⟨⟨t, y⟩, z⟩
  rcases (s.lanes t (axle_mem i) (y,z)).mp ⟨i,m⟩ with ⟨k,e⟩ | ⟨p,j,e⟩
  · exact .inl ((congrArg (fun v => w (axisPoint t v) Diagram.vertical) e).trans
      (s.lane_frame t (axle_mem i) k))
  exact .inr ⟨p, j, (congrArg (fun v => w (axisPoint t v) Diagram.vertical) e).trans
    (s.axial_frame t (axle_mem i) p j)⟩

end PlanarTrace

end

end OAI.Geometry.ExoticSphere
