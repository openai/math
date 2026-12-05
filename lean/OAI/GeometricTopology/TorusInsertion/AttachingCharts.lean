module

public import OAI.GeometricTopology.ModelTori.RelativeModel

namespace OAI

@[expose] public section

/-!
The three torus attachment maps in cube coordinates, with their boundary markings.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology.TorusInsertion
open TorusSubdivision DifferentialTopology
open DifferentialTopology.Handles (TorusFactor twoTorus)
open TorusEmbedding (circleEquiv)
open SquareCircle
open ModelTori

abbrev modelSpace := twoTorus×SquareBoundary
abbrev attachmentIndex := Option TorusFactor
def angleCoordinates (z : Plane) : twoTorus := (circleParam (1/2+z.1/8), circleParam (1/2+z.2/8))
def offset : TorusFactor → ℝ
 | .first => 1/4
 | .second => 3/4
def attachingChart : attachmentIndex → OpenSolidTorus → modelSpace
 | .none, x => (angleCoordinates x.1, x.2)
 | .some r, x => (r.permute (circleEquiv x.2, circleParam (-x.1.2/8)), boundaryEquivCircle.symm (circleParam (offset r+x.1.1/8)))

def angleChange : CircleHomeomorphism := circleEquiv.trans boundaryEquivCircle.symm
def squarePoint (x : DifferentialTopology.unitCircle) : Plane :=
    circlePoint (boundaryEquivCircle.symm x)
def toCubeCoordinates (x : modelSpace) : planeTriple :=
    ((squarePoint x.1.1, squarePoint x.1.2), circlePoint x.2)
lemma parametrize_boundary {x : Plane} {s : SquareBoundary} (e : circlePoint s = x)
    (v : DifferentialTopology.unitCircle) (f : boundaryEquivCircle s = v) : squarePoint v = x :=
  by rw [←f, squarePoint, boundaryEquivCircle.symm_apply_apply, e]
lemma parametrize_bottom {x : ℝ} (e : x ∈ Icc (-1) 1) : squarePoint (circleParam (1/4+x/8)) =
    (x,-1) := parametrize_boundary (squarePath_bottom e).2 _ (boundaryEquivCircle_bottom e (squarePath_bottom e).2)
lemma parametrize_right {x : ℝ} (e : x ∈ Icc (-1) 1) : squarePoint (circleParam (1/2+x/8)) =
    (1, x) := parametrize_boundary (squarePath_right e).2 _ (boundaryEquivCircle_right e (squarePath_right e).2)
lemma parametrize_top {x : ℝ} (e : x ∈ Icc (-1) 1) : squarePoint (circleParam (3/4-x/8)) =
    (x, 1) := parametrize_boundary (squarePath_top e).2 _ (boundaryEquivCircle_top e (squarePath_top e).2)
lemma parametrize_left {x : ℝ} (e : x ∈ Icc (-1) 1) : squarePoint (circleParam (-x/8)) =
    (-1, x) := parametrize_boundary (squarePath_left e).2 _ (boundaryEquivCircle_left e (squarePath_left e).2)

lemma coord_bounds_of_norm {r x y : ℝ} (h : ‖(x, y)‖ ≤ r) :
   (-r ≤ x ∧ x ≤ r) ∧ (-r ≤ y ∧ y ≤ r) :=
  ⟨abs_le.mp (max_le_iff.mp h).1, abs_le.mp (max_le_iff.mp h).2⟩

lemma chart_d {z : Plane} (x : SquareBoundary) (h :‖z‖ ≤ 1) :
   toCubeCoordinates (attachingChart none (z, x)) = outerEmbedding (z, circlePoint x) := by
 rw [attachingChart, toCubeCoordinates, angleCoordinates]
 have u := coord_bounds_of_norm h
 dsimp only
 rw [parametrize_right u.1, parametrize_right u.2]
 rfl

lemma chart_r {z : Plane} (x : SquareBoundary) (r : TorusFactor) (h :‖z‖ ≤ 1) :
   toCubeCoordinates (attachingChart (some r) (z, x)) = childEmbedding r (circlePoint (angleChange x), z) := by
 have u := coord_bounds_of_norm h
 cases r <;> simp only[toCubeCoordinates, attachingChart, offset, TorusFactor.permute_a, TorusFactor.permute_b, id_eq]
 · rw [parametrize_left u.2, show circlePoint (boundaryEquivCircle.symm _) = _ from parametrize_bottom u.1]; rfl
 erw [parametrize_left u.2, show 3/4+z.1/8 = 3/4- -z.1/8 by ring,
    show circlePoint (boundaryEquivCircle.symm _) = _ from parametrize_top (x := -z.1) (by rcases u.1; constructor<;>linarith)]
 rfl

lemma toCubeCoordinates_inj : Injective toCubeCoordinates := fun _ _ h =>
 have w : Injective squarePoint := injective_circlePoint.comp boundaryEquivCircle.symm.injective
 Prod.ext (Prod.ext (w (congr_arg (fun z : planeTriple => z.1.1) h)) (w (congr_arg (fun z : planeTriple => z.1.2) h))) (injective_circlePoint (congr_arg Prod.snd h))
lemma toCubeCoordinates_onto : toCubeCoordinates '' univ = tripleTorus.s := by
 apply Subset.antisymm
 · rintro _ ⟨x, _, rfl⟩; exact ⟨⟨circlePoint_mem_squareBoundary _, circlePoint_mem_squareBoundary _⟩, circlePoint_mem_squareBoundary _⟩
 rintro ⟨⟨u, v⟩, t⟩ ⟨⟨a, b⟩, d⟩
 obtain ⟨x, rfl⟩ := rings_surj a
 obtain ⟨y, rfl⟩ := rings_surj b
 obtain ⟨z, rfl⟩ := rings_surj d
 exact ⟨((boundaryEquivCircle x, boundaryEquivCircle y), z), trivial, by simp [toCubeCoordinates, squarePoint]⟩
@[fun_prop] lemma c_toCubeCoordinates : Continuous toCubeCoordinates := by unfold toCubeCoordinates squarePoint; fun_prop

-- physical
def chartRadius : ℝ := 3/2
def closedCylinder (r : ℝ) : Set OpenSolidTorus := closedBall 0 r ×ˢ univ
def openCylinder (r : ℝ) : Set OpenSolidTorus := ball 0 r ×ˢ univ
lemma isCompact_closedSlot (r : ℝ) : IsCompact (closedCylinder r) :=
    (isCompact_closedBall ..).prod isCompact_univ
@[simp] lemma mem_closedSlot (r x) : x ∈ closedCylinder r ↔ ‖x.1‖ ≤ r := by simp [closedCylinder]
@[simp] lemma mem_openSlot (r x) : x ∈ openCylinder r ↔ ‖x.1‖<r := by simp[openCylinder]

abbrev chartClosure := closedCylinder chartRadius
abbrev chartInterior := openCylinder chartRadius
lemma into_wide : closedCylinder 1 ⊆ chartClosure :=
    prod_mono_left (closedBall_subset_closedBall (by norm_num [chartRadius]))

@[fun_prop] lemma cont_attachingChart (i) : Continuous (attachingChart i) := by
 cases i
 · unfold attachingChart angleCoordinates; fun_prop
 case some r => cases r<;>unfold attachingChart TorusFactor.permute<;>fun_prop

lemma coordinate_bounds {x y : ℝ} {t : SquareBoundary} (m : ((x, y), t) ∈ chartClosure) :
   (-3/2 ≤ x ∧ x ≤ 3/2) ∧ (-3/2 ≤ y ∧ y ≤ 3/2) := by
 obtain ⟨a, b⟩ := coord_bounds_of_norm ((mem_closedSlot _ _).mp m)
 unfold chartRadius at *; grind

lemma attachingChart_inj (i) : InjOn (attachingChart i) chartClosure := by
 rintro ⟨⟨x, y⟩, u⟩ a ⟨⟨X, Y⟩, v⟩ b
 obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩ := coordinate_bounds a
 obtain ⟨⟨X0, X1⟩, ⟨puncture, Y1⟩⟩ := coordinate_bounds b
 cases i
 · simp only[attachingChart, angleCoordinates, Prod.mk.injEq]
   rw[circleParam_eq_of_close (abs_lt.mpr (by constructor <;> linarith)),
        circleParam_eq_of_close (abs_lt.mpr (by constructor <;> linarith))]
   rintro ⟨⟨e, f⟩, t⟩; exact ⟨⟨by linarith, by linarith⟩, t⟩
 case some r =>
   simp only [attachingChart, Prod.mk.injEq]
   erw [r.injective_permute.eq_iff, boundaryEquivCircle.symm.injective.eq_iff, Prod.mk.injEq,
       circleParam_eq_of_close (abs_lt.mpr (by constructor <;> linarith)),
       circleParam_eq_of_close (abs_lt.mpr (by constructor <;> linarith))]
   rintro ⟨⟨m, t⟩, s⟩; exact ⟨⟨by linarith, by linarith⟩, circleEquiv.injective m⟩

lemma apart_none (r) : Disjoint (attachingChart none '' chartClosure)
    (attachingChart (some r) '' chartClosure) := by
 rw[disjoint_left]
 rintro _ ⟨⟨⟨x, y⟩, v⟩, h, rfl⟩ ⟨⟨⟨_, z⟩, u⟩, k, e⟩
 obtain ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩ := coordinate_bounds h
 obtain ⟨-, ⟨z0, z1⟩⟩ := coordinate_bounds k
 cases r
 · have e1 := congr_arg (fun g => g.1.2) e
   have := (circleParam_eq_of_close (show |-z/8-(1/2+y/8)|<1 from abs_lt.mpr (by constructor<;>linarith))).mp e1
   linarith
 have e1 := congr_arg (fun g => g.1.1) e
 have := (circleParam_eq_of_close (show |-z/8-(1/2+x/8)|<1 from abs_lt.mpr (by constructor<;>linarith))).mp e1
 linarith

lemma apart_arms : Disjoint (attachingChart (some .first) '' chartClosure)
    (attachingChart (some .second) '' chartClosure) := by
 rw[disjoint_left]
 rintro _ ⟨⟨⟨x, y⟩, u⟩, h, rfl⟩ ⟨⟨⟨a, b⟩, v⟩, k, e⟩
 have e1 : circleParam (3/4+a/8) = circleParam (1/4+x/8) := boundaryEquivCircle.symm.injective (congrArg Prod.snd e)
 obtain ⟨x0, x1⟩ := (coordinate_bounds h).1
 obtain ⟨a0, a1⟩ := (coordinate_bounds k).1
 rw [circleParam_eq_of_close (abs_lt.mpr (by constructor<;>linarith))] at e1
 linarith

theorem disjoint_portImages : Pairwise
    (Disjoint on fun i : attachmentIndex => attachingChart i '' chartClosure) := by
 intro i j n
 rw[onFun]
 cases i <;> cases j <;> first | exact apart_none _| exact (apart_none _).symm|exact (n rfl).elim|skip
 case some.some r t =>
   cases r <;> cases t <;> first | exact apart_arms|exact apart_arms.symm|exact (n rfl).elim

lemma isOpen_portImage (s : attachmentIndex) {r : ℝ} (a : r ≤ chartRadius) : IsOpen
    (attachingChart s '' openCylinder r) :=
 isOpen_image_of_injOn euclideanAt_openSolidTorus (fun _ => euclideanAt_prod (m := 2) (euclideanAt_prod (euclideanAt_complexCircle _) (euclideanAt_complexCircle _)) (euclideanAt_squareBoundary _))
  (cont_attachingChart s).continuousOn (attachingChart_inj s)
  (prod_mono_left (ball_subset_closedBall.trans (closedBall_subset_closedBall a)))
  (isOpen_ball.prod isOpen_univ)

def standardAttachments : AttachingMaps TorusFactor modelSpace where
   boundarySet := (⋃i, attachingChart i '' openCylinder 1)ᶜ
   outerMap x y := attachingChart none (circlePoint x, y)
   innerMaps r x y := attachingChart (some r) (circlePoint y, x)

lemma isCompact_modelBoundary : IsCompact standardAttachments.boundarySet :=
   (isOpen_iUnion (fun s => isOpen_portImage s (show 1 ≤ chartRadius by norm_num [chartRadius]))).isClosed_compl.isCompact

lemma outerPort_image :
   toCubeCoordinates '' (attachingChart none '' openCylinder 1) = outerEmbedding '' (ball 0 1 ×ˢ squareBoundary.s) := by
 apply Subset.antisymm
 · rintro _ ⟨_, ⟨⟨z, x⟩, u, rfl⟩, rfl⟩
   exact ⟨_, ⟨u.1, circlePoint_mem_squareBoundary x⟩, (chart_d _ ((mem_openSlot _ _).mp u).le).symm⟩
 rintro _ ⟨⟨z, t⟩, i, rfl⟩
 obtain ⟨x, rfl⟩ := rings_surj i.2
 exact ⟨_, ⟨(z, x), ⟨i.1, trivial⟩, rfl⟩, chart_d x (mem_ball_zero_iff.mp i.1).le⟩

lemma innerPort_image (r) :
   toCubeCoordinates '' (attachingChart (some r) '' openCylinder 1) = childEmbedding r '' (squareBoundary.s ×ˢ ball 0 1) := by
 apply Subset.antisymm
 · rintro _ ⟨_, ⟨⟨z, x⟩, u, rfl⟩, rfl⟩
   exact ⟨(circlePoint (angleChange x), z), ⟨circlePoint_mem_squareBoundary _, u.1⟩, (chart_r x r ((mem_openSlot _ _).mp u).le).symm⟩
 rintro _ ⟨⟨t, z⟩, u, rfl⟩
 obtain ⟨x, rfl⟩ := rings_surj u.1
 exact ⟨_, ⟨(z, angleChange.symm x), ⟨u.2, trivial⟩, rfl⟩,
   (chart_r _ r (mem_ball_zero_iff.mp u.2).le).trans (by rw[angleChange.apply_symm_apply])⟩

lemma lip_eq : toCubeCoordinates '' standardAttachments.boundarySet = modelAttachments.boundarySet := by
 change toCubeCoordinates '' (⋃i, attachingChart i '' openCylinder 1)ᶜ = tripleTorus.s\ Holes.s
 rw [Set.compl_eq_univ_sdiff, image_sdiff toCubeCoordinates_inj, toCubeCoordinates_onto, image_iUnion, holes_eq, rim_ball]
 congr 1
 rw[←outerPort_image]
 rw[←show childEmbedding .first = firstEmbedding from rfl,←show childEmbedding .second = secondEmbedding from rfl, ←innerPort_image,←innerPort_image]
 ext; rw[mem_iUnion]

 constructor
 · rintro ⟨i, h⟩; cases i
   · exact Or.inl (Or.inl h)
   case some r =>
     cases r
     · exact Or.inl (Or.inr h)
     exact Or.inr h
 rintro ((h|h)|h) <;>
   first | exact ⟨none, h⟩|exact ⟨some .first, h⟩|exact ⟨some .second, h⟩

def boundaryMarkings : BoundaryMarkings TorusFactor :=
  { identityMarkings TorusFactor with innerMeridian := fun _ => angleChange }

theorem exists_model_replacement :
    ∃ C, MarkedReplacement standardAttachments C boundaryMarkings ∧ C.HasEdgeAngles ∧∀ i, Nonempty
    (CoreParametrization (C.e i)) := by
 obtain ⟨C, t, o, e⟩ := ModelTori.exists_model_replacement
 let a := CompactGraph.ofInjection isCompact_modelBoundary toCubeCoordinates c_toCubeCoordinates.continuousOn lip_eq toCubeCoordinates_inj.injOn
 obtain ⟨b, u, v⟩ := t.exists_marked_correspondence
 have supports0 (x y) : toCubeCoordinates (standardAttachments.outerMap x y) = modelAttachments.outerMap x y := chart_d _ (norm_ring _).le
 have supportsR (r x y) : toCubeCoordinates (standardAttachments.innerMaps r x y) = modelAttachments.innerMaps r (angleChange x) y := chart_r _ _ (norm_ring _).le
 have goes {x z} (f : toCubeCoordinates x = z) (m : z ∈ modelAttachments.boundarySet) : a.rel x z := by
   rw [← lip_eq] at m
   obtain ⟨w, w0, l⟩ := m
   exact CompactGraph.ofInjection_iff.mpr ⟨toCubeCoordinates_inj (l.trans f.symm) ▸ w0, f⟩
 exact ⟨C, ⟨b.trans a.symm, fun x y => ⟨_, u x y, goes (supports0 ..) (b.mem_target (u x y))⟩,
    fun r x y => ⟨_, v r (angleChange x) y, goes (supportsR r x y) (b.mem_target (v r (angleChange x) y))⟩⟩,
    o, e⟩

end GeometricTopology.TorusInsertion

end

end

end OAI
