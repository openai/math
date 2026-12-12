import OAI.Geometry.ExoticSphere.CollarSlots.CuffCoordinates
import OAI.Geometry.ExoticSphere.Decomposition.CalibratedTori
import OAI.Geometry.ExoticSphere.Restoration.CollarProducts

/-!
Stretching the vertex embedding across its collars identifies the positive sheet insertions with the
vertex classes.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section
set_option maxHeartbeats 40000

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Restoration.Trace
open Set Function Filter
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition CollarSlots CollarSlots.Leg
open scoped _root_.Topology

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} (W : SlotAtlas O)
variable {i : Seam}

def legCollars (i) : Trace.DisjointCollars (vertex p i) (IncidentSlots i) where
  compress := W.armInclusion
  collar := W.halfCollarEmbedding
  apart := W.placements_disjoint
  fixes {d d'} h := by
    apply Manifold.Collars.OrientedEmbedding.ext_fun
    funext ⟨z, w⟩
    change (W.armInclusion d).f ((W.halfCollarEmbedding d').f (z, w)) = _
    apply W.pointLabel_inj (.vertex i)
    rw [SlotAtlas.armInclusion, W.pointLabel_stretch, W.halfCollarEmbedding_pointLabel,
        Reparametrization.mapLabel,
      clasp_else d (fun e => h (Subtype.ext e))]
    rfl

private lemma exists_stretch :
    ∃ q : Manifold.Collars.IncreasingDiffeo, q.fn =ᶠ[𝓝 (- (3/4) : ℝ)] id ∧
      ∀ x, -(1/2) ≤ x → q x = 2*x+1 := by
  obtain ⟨q, l, u, hl, hu, L, U⟩ := Manifold.Collars.IncreasingDiffeo.refl.splice
    (.affine 2 1 (by norm_num))
    (show -(3/4) < -(1/2 : ℝ) by norm_num) (by norm_num [Manifold.Collars.IncreasingDiffeo.refl, Manifold.Collars.IncreasingDiffeo.affine])
  exact ⟨q, (eventually_lt_nhds hl).mono (fun x hx => L x hx.le),
    fun x hx => U _ (hu.le.trans hx)⟩

def stretchProfile := exists_stretch.choose

lemma stretchProfile_line {x : ℝ} (h : -(1/2) ≤ x) : stretchProfile x = 2*x+1 :=
  exists_stretch.choose_spec.2 _ h

lemma stretchProfile_germ : stretchProfile.fn =ᶠ[𝓝 (- (3/4) : ℝ)] id :=
  exists_stretch.choose_spec.1

lemma stretchProfile_maps (x) : stretchProfile x ∈ Ioo (-(3/4)) 1 ↔ x ∈ leg :=
  stretchProfile.maps_Ioo stretchProfile_germ.eq_of_nhds
    (by rw [stretchProfile_line (by norm_num)]; norm_num) _

def vertexStretch (i) : Reparametrization (.vertex i) (.ambient true) where
  heightMap s := bend i s stretchProfile
  admissible _ hs := by
    refine bend_admissible (c := .ambient true) hs trivial _ ?_ stretchProfile_germ
    intro x hx
    obtain ⟨l, u⟩ := (stretchProfile_maps _).mpr hx
    exact fromJoint_mem_aperture (b := true) (i := i) trivial hs ⟨l, lt_trans u (by norm_num)⟩

def expandedVertex (i) : Manifold.Collars.OrientedEmbedding (vertex p i).inside r.Y :=
  W.stretch (vertexStretch i)

lemma expandedVertex_tube {s z w y} (hs : Incident i s)
    (h : W.label y = .tube s z w)
    (hw : toJoint i s w ∈ Ioo (-(3/4)) 1) :
    y ∈ range (expandedVertex W i).f := by
  obtain ⟨v, e⟩ := stretchProfile.onto (toJoint i s w)
  refine (W.range_stretch (vertexStretch i) _).mpr
    ⟨.tube s z (fromJoint i s v), ⟨hs, ?_⟩, ?_⟩
  · rw [leg_iff, ← stretchProfile_maps, e]
    exact hw
  rw [W.pointLabel_full, h, Reparametrization.mapLabel]
  simp only [vertexStretch, bend_from, e, from_to]

lemma expandedVertex_vertex (x : (vertex p i).inside.X) :
    (r.seamInclusion ∘ (p.cut.incl i).point ∘ (vertex p i).interiorInclusion) x ∈
      range (expandedVertex W i).f := by
  rw [← W.vertex_map]
  have v := W.pointLabel_valid (.vertex i) x
  cases h : W.label ((W.embed (.vertex i)).f x) with
  | core _ _ =>
    refine (W.range_stretch (vertexStretch i) _).mpr ⟨_, v, ?_⟩
    rw [W.pointLabel_full]
    unfold SlotAtlas.pointLabel
    rw [h]
    rfl
  | tube s z w =>
    unfold SlotAtlas.pointLabel at v
    rw [h] at v
    obtain ⟨l, u⟩ := (leg_to ..).mpr v.2
    exact expandedVertex_tube W v.1 h ⟨l, lt_trans u zero_lt_one⟩

private lemma joint (t) :
    r.seamInclusion (r.seamBody.manifold.collar.boundary t) = r.slotInclusion
      (r.slotBody.manifold.collar.boundary t) :=
  congrArg r.polygon.cut.gluedEquiv.boundaryMap
    ((r.polygon.cut.gluing.boundaryPushout.eq_iff ..).mpr ⟨t, rfl, rfl⟩)

lemma expandedVertex_joint (d : IncidentSlots i) (z : Angles) :
    r.slotInclusion (r.slotBody.manifold.collar.boundary (p.commonBoundary.chart ⟨i, d⟩ z)) ∈
      range (expandedVertex W i).f := by
  rcases d with ⟨s,h|h⟩ <;> subst i
  · change r.slotInclusion (r.slotBody.manifold.collar.map (p.commonBoundary.chart (low s) z, 0)) ∈
      _
    erw [← p.lower_eq, ← (p.slot.component s).collar]
    refine expandedVertex_tube W (.inl rfl) (W.joint_name s z (ClosedBand.left 0)) ?_
    norm_num [ClosedBand.left_val, toJoint]
  obtain ⟨y, rfl⟩ := (flipSlot s).diffeomorph.surjective z
  change r.slotInclusion (r.slotBody.manifold.collar.map (p.commonBoundary.chart (high s)
        ((flipSlot s).act y), 0)) ∈ _
  erw [← p.upper_eq, ← (p.slot.component s).collar]
  refine expandedVertex_tube W (.inr rfl) (W.joint_name s y (ClosedBand.right 0)) ?_
  norm_num [ClosedBand.right_val, toJoint, (lo_lt s).ne]

lemma expandedVertex_part :
    range (r.seamInclusion ∘ (p.cut.incl i).point) ⊆ range (expandedVertex W i).f := by
  rintro _ ⟨x, rfl⟩
  rcases (p.cut.part i).body.inner_or_boundary x with ⟨y,rfl⟩|⟨t,rfl⟩
  · exact expandedVertex_vertex W y
  obtain ⟨d, z, rfl⟩ := (p.seamBoundary i).chart_cover t
  change r.seamInclusion ((p.cut.incl i).point
    ((p.cut.part i).body.collar.map ((p.seamBoundary i).chart d z, 0))) ∈ _
  rw [(p.cut.incl i).collar, p.boundary_eq]
  change r.seamInclusion (r.seamBody.manifold.collar.boundary _) ∈ _
  rw [joint]
  exact expandedVertex_joint W d z

def incidentEnd (d : IncidentSlots i) : SlotEnd :=
  ⟨d, decide (lo d.val ≠ i)⟩

lemma incidentEnd_seam (d : IncidentSlots i) : (incidentEnd d).seam = i := by
  rcases d with ⟨s,h|h⟩ <;> subst i <;>
    simp [incidentEnd, SlotEnd.seam, (lo_lt s).ne]

lemma exists_incidentEnd {a : SlotEnd} (h : a.seam = i) :
    ∃ d : IncidentSlots i, incidentEnd d = a := by
  subst i
  rcases a with ⟨s,_|_⟩
  · exact ⟨(low s).2, by simp [incidentEnd]⟩
  exact ⟨(high s).2, by simp [incidentEnd, (lo_lt s).ne]⟩

lemma expandedVertex_patch :
    p.patch (.seam i) ⊆ range (expandedVertex W i).f := by
  rintro y (hy|⟨a,h,z,t,⟨l,u⟩,rfl⟩)
  · exact expandedVertex_part W hy
  obtain ⟨d, rfl⟩ := exists_incidentEnd h
  refine expandedVertex_tube W d.prop (W.joint_name d z _) ?_
  simp only [SlotEnd.outwardHeight, incidentEnd, Manifold.Collars.intervalOrZero, toJoint]
  by_cases h : lo d = i
  · have m : -(1/2) + t ∈ ClosedBand := by constructor <;> linarith
    simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,↓reduceIte,
        dite_eq_left m]
    constructor <;> linarith
  have m : 1/2 - t ∈ ClosedBand := by constructor <;> linarith
  simp only [h, ne_eq, not_false_eq_true, decide_true,↓reduceIte, dite_eq_left m]
  constructor <;> linarith

def polarity (b : Bool) : ℝ := if b then -1 else 1

abbrev patchHeight (b : Bool) : Band :=
  if b then ⟨1/2, by norm_num⟩ else ⟨-(1/2), by norm_num⟩

def heightMap (d : IncidentSlots i) (w : Band) : Band :=
  ⟨fromJoint i d ((w.val+1)/2), by
    rw [slot_iff]
    constructor <;> linarith [w.prop.1, w.prop.2]⟩

lemma heightMap_formula (d : IncidentSlots i) (w : Band) :
    (heightMap d w).val =
      (patchHeight (incidentEnd d).high).val + (polarity (incidentEnd d).high / 2) * w.val := by
  by_cases h : lo d = i <;>
    simp [heightMap, fromJoint, incidentEnd, polarity, patchHeight, h] <;> ring

lemma expandedVertex_collar (d : IncidentSlots i) (z : Angles) (w : Band) :
    (expandedVertex W i).f ((W.halfCollarEmbedding d).f (z, w)) =
      (W.slotEmb true d).f ((Leg.flip i d).act z, heightMap d w) := by
  apply W.pointLabel_inj (.ambient true)
  rw [expandedVertex, W.pointLabel_stretch, W.halfCollarEmbedding_pointLabel, W.pointLabel_slot,
      Reparametrization.mapLabel]
  simp only [vertexStretch, halfTorusCylinder, bend_from, heightMap]
  rw [stretchProfile_line (by linarith [w.prop.1]),
    show 2*((w.val-1)/4)+1 = (w.val+1)/2 by ring]

def slotReparam (d : IncidentSlots i) :
    Manifold.Collars.OrientedEmbedding torusModelCylinder.inside torusModelCylinder.inside := by
  let f (x : torusModelCylinder.inside.X) := ((Leg.flip i d).act x.1, heightMap d x.2)
  let e := (W.halfCollarEmbedding d).comp (expandedVertex W i)
  have h : (W.slotEmb true d).f ∘ f = e.f :=
    funext fun _ => (expandedVertex_collar W d ..).symm
  exact
    { f := f
      preservesOrientation := (W.slotEmb true d).preservesOrientation.of_comp_left (W.slotEmb true d).inj (by rw [h]; exact e.preservesOrientation)
      inj := Injective.of_comp (h.symm ▸ e.inj) }

lemma placements_eq (d : IncidentSlots i) :
    (W.halfCollarEmbedding d).comp (expandedVertex W i) = (slotReparam W d).comp
      (W.slotEmb true d) :=
  Manifold.Collars.OrientedEmbedding.ext_fun (funext fun _ => expandedVertex_collar W d ..)

open Skein.EnhancedSewing AnnularWords AnnularWords.TorusSheets
open OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG

lemma slotReparam_zero (d : IncidentSlots i) (z) :
    (slotReparam W d).f (z, Profile.zeroBand) = ((Leg.flip i d).act z,
        patchHeight (incidentEnd d).high) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (heightMap d Profile.zeroBand).val = _
  rw [heightMap_formula, show Profile.zeroBand.val = 0 from rfl, mul_zero, add_zero]

variable {K : Skein.BallOperations} {R : PhasedCategories}

structure VertexSheets (i : Seam) (a : VacuumCobordism K .lifted r.Y.withoutBoundary) : Prop where
  captured_of_contains (e : Manifold.Collars.OrientedEmbedding (vertex p i).inside r.Y) : p.patch (.seam i) ⊆ range e.f →
    a.SupportedIn (M := vertex p i) e
  support (y t) :
    (y, t) ∈ TangleCategory.support a.diagram.w ↔
      t = Profile.midpoint ∧ ∃ d : IncidentSlots i, ∃ z,
        (W.slotEmb true d).f (z, patchHeight (incidentEnd d).high) = y
  jet (d : IncidentSlots i) (z v) :
    let u := pullFrame torusModelCylinder r.Y.withoutBoundary (W.slotEmb true d) a.diagram.w
      ((z, patchHeight (incidentEnd d).high), Profile.midpoint) v
    u 0 = 1/2 * id (α := ℝ) v.2 ∧ u 1 = polarity (incidentEnd d).high * id (α := ℝ) v.1.2

namespace VertexSheets

variable {W} {a : VacuumCobordism K .lifted r.Y.withoutBoundary} (s : VertexSheets W i a)
include s

lemma captured : a.SupportedIn (M := vertex p i) (expandedVertex W i) :=
  s.captured_of_contains _ (expandedVertex_patch W)

def compressed : VacuumCobordism K .lifted (vertex p i) :=
  s.captured.pull

lemma labels_nil : s.compressed.diagram.list = [] := rfl

lemma compressed_support (x t) :
    (x, t) ∈ TangleCategory.support s.compressed.diagram.w ↔
      t = Profile.midpoint ∧ ∃ d : IncidentSlots i, ∃ z,
        (W.halfCollarEmbedding d).f (z, Profile.zeroBand) = x := by
  have bead (d : IncidentSlots i) (z) :
      (expandedVertex W i).f ((W.halfCollarEmbedding d).f (z, Profile.zeroBand)) =
        (W.slotEmb true d).f ((Leg.flip i d).act z, patchHeight (incidentEnd d).high) := by
    have := congrArg (fun e => e.f (z, Profile.zeroBand)) (placements_eq W d)
    rw [← slotReparam_zero W d]
    exact this
  rw [compressed, s.captured.pull_supp, s.support]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨d, z, h⟩
    refine ⟨d, (Leg.flip i d).act z, (expandedVertex W i).inj ?_⟩
    rw [bead, flip_cancel, h]
  rintro ⟨d, z, rfl⟩
  exact ⟨d, _, (bead d z).symm⟩

lemma standardSheet (d : IncidentSlots i) :
    StandardSheet (pullFrame torusModelCylinder (vertex p i) (W.halfCollarEmbedding d)
        s.compressed.diagram.w) where
  supp x t := by
    rw [pullFrame_supp, s.compressed_support]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨d', z, e⟩
      obtain rfl : d' = d := by
        by_contra h
        exact disjoint_left.mp ((legCollars W i).apart_collar h) ⟨_, e⟩ ⟨x, rfl⟩
      exact congrArg Prod.snd ((W.halfCollarEmbedding _).inj e).symm
    intro h
    exact ⟨d, x.1, by rw [← h]; rfl⟩

  jet z v := by
    rw [show s.compressed.diagram.w = pullFrame _ r.Y.withoutBoundary
        (expandedVertex W i) a.diagram.w from rfl,
      pullFrame_pullFrame, placements_eq, ← pullFrame_pullFrame torusModelCylinder torusModelCylinder _]
    let w := pullFrame torusModelCylinder r.Y.withoutBoundary (W.slotEmb true d) a.diagram.w
    let v' :=
      FramedFamily.derivAt spacetime spacetime (Prod.map (slotReparam W d).f id)
        ((z, Profile.zeroBand), Profile.midpoint) v
    change w ((slotReparam W d).f (z, Profile.zeroBand), Profile.midpoint) v' 0 = _ ∧
      w ((slotReparam W d).f (z, Profile.zeroBand), Profile.midpoint) v' 1 = _
    rw [slotReparam_zero]
    unfold w
    erw [(s.jet ..).1, (s.jet ..).2]
    obtain ⟨h₁, h₂⟩ := axes_jet (slotReparam W d) (patchHeight (incidentEnd d).high).val
      (polarity (incidentEnd d).high / 2) (fun x => heightMap_formula d x.2)
      ((z, Profile.zeroBand), Profile.midpoint) v
    erw [h₁, h₂]
    refine ⟨rfl, ?_⟩
    cases (incidentEnd d).high <;> simp [polarity, neg_div]

lemma series (l : List (IncidentSlots i)) (all : ∀ d, d ∈ l) :
    (legCollars W i).SheetUnion l (eraseCobordism s.compressed).diagram.w where
  standard d _ := s.standardSheet d
  covers h := by
    obtain ⟨_, d, z, e⟩ := (s.compressed_support ..).mp h
    exact ⟨d, all d, _, e⟩

end VertexSheets

structure StretchInvariant (R : PhasedCategories) : Prop where
  compression_eq_id (i : Seam) : (legCollars W i).CompressionInvariant R
  expansion_eq (i : Seam) :
    pushforward R .lifted (vertex p i) r.Y.withoutBoundary (expandedVertex W i) =
      pushforward R .lifted (vertex p i) r.Y.withoutBoundary (W.vertexEmb true i trivial)

open OAI.Algebra.BigradedComplex.OrderedProduct

def sheetProduct (Q : FilmEvaluation K R) (i) (pos : Bool) :=
  word Finset.univ.toList ((legCollars W i).legSheet Q pos)

lemma cls_mul {A : Morita.DGAlgebra} (x y : Morita.AlgebraCohomology A) :
    (x*y).val = x.val ⋄ y.val := rfl

lemma mul_zero_gr {A : Morita.DGAlgebra} {x y : A.cohomHom () ()} (hx : Morita.Homogeneous 0 x)
    (hy : Morita.Homogeneous 0 y) :
    Morita.Homogeneous 0 (x ⋄ y) := by
  simpa only [add_zero] using Morita.Homogeneous.mul hx hy

lemma gr_times {A : Morita.DGAlgebra} {x y : Morita.AlgebraCohomology A}
    (hx : Morita.Homogeneous 0 x.val) (hy : Morita.Homogeneous 0 y.val) :
    Morita.Homogeneous 0 (x*y).val := by
  rw [cls_mul]
  exact mul_zero_gr hx hy

lemma gr_one (A : Morita.DGAlgebra) : Morita.Homogeneous 0 (1 : Morita.AlgebraCohomology A).val :=
  A.one_degree ()

lemma gr_word {I : Type} {A : Morita.DGAlgebra} {f : I → Morita.AlgebraCohomology A}
    (h : ∀ i, Morita.Homogeneous 0 (f i).val)
    (l : List I) :
    Morita.Homogeneous 0 (word l f).val :=
  word_induction (P := fun x : Morita.AlgebraCohomology A => Morita.Homogeneous 0 x.val) (gr_one A)
    (fun ha hb => gr_times ha hb) h l

lemma sheetProduct_gr (Q : FilmEvaluation K R) (i pos) :
    Morita.Homogeneous 0 (sheetProduct W Q i pos).val :=
  gr_word ((legCollars W i).legSheet_gr Q pos) _

variable {W} (C : VacuumPlacement.AlgebraAction R .bare) (st : StretchInvariant W R)
include C st

lemma sheetProduct_central (Q : FilmEvaluation K R) (i pos x) :
    Commute (sheetProduct W Q i pos) x :=
  (comm_word (fun d => ((st.compression_eq_id i).central C Q pos d x).symm) _).symm

lemma sheetProduct_word (Q : FilmEvaluation K R) (l : List (IncidentSlots i))
    (all : ∀ d, d ∈ l) (nd : l.Nodup) (pos) :
    sheetProduct W Q i pos = word l ((legCollars W i).legSheet Q pos) := by
  apply word_perm _ (fun d _ => (st.compression_eq_id i).central C Q pos d _)
  exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) nd).mpr (by simp [all])

namespace VertexSheets

variable {Q : FilmEvaluation K R} {d : PhaseErasure R} (τ : ErasureLaws Q d)
variable {a : VacuumCobordism K .lifted r.Y.withoutBoundary} (s : VertexSheets W i a)

/-- Our b before localization. -/
def vertexTrace (s : VertexSheets W i a) (Q : FilmEvaluation K R) :
    VacuumEnd R .lifted (vertex p i) :=
  evaluation Q s.compressed

omit C in
lemma placed (Q : FilmEvaluation K R) :
    pushforward R .lifted (vertex p i) r.Y.withoutBoundary (W.vertexEmb true i trivial)
      (s.vertexTrace Q) =
      evaluation Q a := by
  rw [← st.expansion_eq]
  exact capture_evaluation Q s.captured

include τ

lemma erased :
    erase d (vertex p i) (s.vertexTrace Q) = sheetProduct W Q i true := by
  rw [vertexTrace, τ.evaluation]
  exact (s.series Finset.univ.toList (by simp)).eval_eq_product C (st.compression_eq_id i) Q
    s.labels_nil (Finset.nodup_toList _)

variable (vent : NoCompactInteriorComponent (vertex p i))
include vent

lemma vertexTrace_gr :
    Morita.Homogeneous 0 (s.vertexTrace Q).val := by
  apply erase_reflect d (τ.injective vent)
  rw [s.erased C st τ]
  exact sheetProduct_gr ..

lemma vertexTrace_central (x) : Commute (s.vertexTrace Q) x := by
  apply τ.injective vent
  rw [map_mul, map_mul, s.erased C st τ]
  exact sheetProduct_central C st ..

end VertexSheets

end Restoration.Trace

end

end OAI.Geometry.ExoticSphere
