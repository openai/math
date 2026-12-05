module

public import OAI.GeometricTopology.PeriodicCurve.Parametrization

namespace OAI

@[expose] public section

/-!
Piecewise linear angular coordinates around the boundary of the square.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology

open TorusSubdivision
local notation "J" => Icc (0:ℝ) 1

lemma injective_circlePoint : Injective circlePoint := fun _ _ g => Subtype.ext (Subtype.ext g)
@[fun_prop] lemma continuous_circlePoint : Continuous circlePoint :=
 continuous_subtype_val.comp continuous_subtype_val

namespace SquareCircle

def clamp (t : ℝ) := min 1 (max 0 t)
def edgeParameter (k : ℝ) (t : ℝ) := clamp (4*t-k)
def edgeDifference (t : ℝ) (k : ℝ) := edgeParameter k t - edgeParameter (k+2) t
def squareCoordinates (t : ℝ) : Plane := (-1+2*edgeDifference t 0,-1+2*edgeDifference t 1)

@[fun_prop] lemma c_clamp : Continuous clamp := by unfold clamp; fun_prop
@[fun_prop] lemma continuous_edgeParameter : Continuous (uncurry edgeParameter) := by unfold uncurry edgeParameter; fun_prop
lemma monotone_edgeParameter (k : ℝ) : Monotone
    (edgeParameter k) := by intro _ _ h; unfold edgeParameter clamp; gcongr

variable {r s t : ℝ}
@[simp] lemma clamp_left (h : t ≤ 0) : clamp t = 0 := by rw [clamp, max_eq_left h, min_eq_right zero_le_one]
lemma clamp_zero : clamp 0 = 0 := clamp_left le_rfl
lemma clamp_right (h : 1 ≤ t) : clamp t = 1 := by rw[clamp, min_eq_left (le_max_of_le_right h)]
lemma clamp_of_mem (h : t ∈ J) : clamp t = t := by rw[clamp, max_eq_right h.1, min_eq_right h.2]
lemma clamp_mem (t : ℝ) : clamp t ∈ J := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma edgeParameter_of_mem {k : ℝ} (h : k ≤ 4*t) (m : 4*t ≤ k+1) : edgeParameter k t = 4*t-k :=
    clamp_of_mem ⟨by linarith, by linarith⟩
lemma edgeParameter_of_le {k : ℝ} (h : 4*t ≤ k) : edgeParameter k t = 0 := clamp_left (by linarith)
lemma edgeParameter_of_ge {k : ℝ} (h : k+1 ≤ 4*t) : edgeParameter k t = 1 := clamp_right (by linarith)
lemma squareCoordinates_bottom (l : 0 ≤ 4*t) (h : 4*t ≤ 1) : squareCoordinates t = (8*t-1,-1) := by
 unfold squareCoordinates edgeDifference
 rw[edgeParameter_of_mem l (by linarith), edgeParameter_of_le (by linarith), edgeParameter_of_le (by linarith), edgeParameter_of_le (by linarith)]
 congr 1 <;> ring

lemma squareCoordinates_right (l : 1 ≤ 4*t) (h : 4*t ≤ 2) : squareCoordinates t = (1, 8*t-3) := by
 unfold squareCoordinates edgeDifference
 rw[edgeParameter_of_ge (by linarith), edgeParameter_of_le (by linarith), edgeParameter_of_mem (by linarith) (by linarith), edgeParameter_of_le (by linarith)]
 congr 1 <;> ring

lemma squareCoordinates_top (l : 2 ≤ 4*t) (h : 4*t ≤ 3) : squareCoordinates t = (5-8*t, 1) := by
 unfold squareCoordinates edgeDifference
 rw[edgeParameter_of_ge (by linarith), edgeParameter_of_mem (by linarith) (by linarith), edgeParameter_of_ge (by linarith), edgeParameter_of_le (by linarith)]
 congr 1 <;> ring

lemma squareCoordinates_left (l : 3 ≤ 4*t) (h : 4*t ≤ 4) : squareCoordinates t = (-1, 7-8*t) := by
 unfold squareCoordinates edgeDifference
 rw[edgeParameter_of_ge (by linarith), edgeParameter_of_ge (by linarith), edgeParameter_of_ge (by linarith), edgeParameter_of_mem (by linarith) (by linarith)]
 congr 1 <;> ring

lemma parameter_cases (t) (h : t ∈ J) : (0 ≤ 4*t ∧ 4*t ≤ 1) ∨ (1 ≤ 4*t ∧ 4*t ≤ 2) ∨
                        (2 ≤ 4*t ∧ 4*t ≤ 3) ∨ (3 ≤ 4*t ∧ 4*t ≤ 4) := by
 rw[mem_Icc] at h; grind

lemma squareCoordinates_cases (t) (h : t ∈ J) :
  (0 ≤ 4*t ∧ 4*t ≤ 1 ∧ squareCoordinates t = (8*t-1,-1)) ∨
  (1 ≤ 4*t ∧ 4*t ≤ 2 ∧ squareCoordinates t = (1, 8*t-3)) ∨
  (2 ≤ 4*t ∧ 4*t ≤ 3 ∧ squareCoordinates t = (5-8*t, 1)) ∨
  (3 ≤ 4*t ∧ 4*t ≤ 4 ∧ squareCoordinates t = (-1, 7-8*t)) :=
 (parameter_cases t h).imp (fun ⟨a, b⟩ => ⟨a, b, squareCoordinates_bottom a b⟩)
   fun d => d.imp (fun ⟨a, b⟩ => ⟨a, b, squareCoordinates_right a b⟩)
    fun m => m.imp (fun ⟨a, b⟩ => ⟨a, b, squareCoordinates_top a b⟩) fun ⟨a, b⟩ => ⟨a, b, squareCoordinates_left a b⟩

lemma norm_eq_one_iff (u w : ℝ) : ‖((u, w) : Plane)‖= 1 ↔
    ((u = -1 ∨ u = 1) ∧ w ∈ Icc (-1) 1) ∨ ((w = -1 ∨ w = 1) ∧ u ∈ Icc (-1) 1) := by
 simp only[Prod.norm_def, Real.norm_eq_abs, mem_Icc, max_eq_iff, abs_eq (zero_le_one : (0 : ℝ) ≤ 1), abs_le]
 grind
lemma norm_squareCoordinates (h : t ∈ J) :‖squareCoordinates t‖= 1 := by
 rcases squareCoordinates_cases t h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
 all_goals rw [c, norm_eq_one_iff, mem_Icc, mem_Icc]; grind

def squarePath (t : ℝ) : SquareBoundary := boundaryEquivSphere.symm ⟨squareCoordinates (clamp t),
      mem_sphere_zero_iff_norm.mpr (norm_squareCoordinates (clamp_mem t))⟩
lemma squarePath_apply (h : t ∈ J) : circlePoint (squarePath t) = squareCoordinates t :=
    congrArg squareCoordinates (clamp_of_mem h)
@[fun_prop] lemma continuous_squarePath : Continuous squarePath := by
 unfold squarePath
 refine boundaryEquivSphere.symm.continuous.comp (Continuous.subtype_mk ?_ _)
 unfold squareCoordinates edgeDifference edgeParameter; fun_prop

def bottomParameter (x : ℝ) := (1+x)/8
lemma squarePath_bottom {x : ℝ} (h : x ∈ Icc (-1) 1) :
   bottomParameter x ∈ J ∧ circlePoint (squarePath (bottomParameter x)) = (x,-1) := by
 unfold bottomParameter
 rcases h with ⟨u, v⟩
 refine ⟨⟨by linarith, by linarith⟩,?_⟩
 rw[squarePath_apply ⟨by linarith, by linarith⟩, squareCoordinates_bottom (by linarith) (by linarith)]
 congr 1; ring

def rightParameter (x : ℝ) := (3+x)/8
lemma squarePath_right {x : ℝ} (h : x ∈ Icc (-1) 1) :
   rightParameter x ∈ J ∧ circlePoint (squarePath (rightParameter x)) = (1, x) := by
 unfold rightParameter
 rcases h with ⟨u, v⟩
 refine ⟨⟨by linarith, by linarith⟩,?_⟩
 rw[squarePath_apply ⟨by linarith, by linarith⟩, squareCoordinates_right (by linarith) (by linarith)]
 congr 1; ring

def topParameter (x : ℝ) := (5-x)/8
lemma squarePath_top {x : ℝ} (h : x ∈ Icc (-1) 1) :
   topParameter x ∈ J ∧ circlePoint (squarePath (topParameter x)) = (x, 1) := by
 unfold topParameter
 rcases h with ⟨u, v⟩
 refine ⟨⟨by linarith, by linarith⟩,?_⟩
 rw[squarePath_apply ⟨by linarith, by linarith⟩, squareCoordinates_top (by linarith) (by linarith)]
 congr 1; ring

def leftParameter (x : ℝ) := (7-x)/8
lemma squarePath_left {x : ℝ} (h : x ∈ Icc (-1) 1) :
   leftParameter x ∈ J ∧ circlePoint (squarePath (leftParameter x)) = (-1, x) := by
 unfold leftParameter
 rcases h with ⟨u, v⟩
 refine ⟨⟨by linarith, by linarith⟩,?_⟩
 rw[squarePath_apply ⟨by linarith, by linarith⟩, squareCoordinates_left (by linarith) (by linarith)]
 congr 1; ring

theorem periodicCurve_squarePath : PeriodicCurve squarePath := by
 refine ⟨continuous_squarePath.continuousOn,?_,?_⟩
 · intro s t i j
   rw [← injective_circlePoint.eq_iff, squarePath_apply i, squarePath_apply j]
   unfold SameAngle
   have b1 := squareCoordinates_cases s i; have b2 := squareCoordinates_cases t j
   grind
 intro q
 rcases q with ⟨⟨⟨u, v⟩, _⟩, m⟩
 rcases (norm_eq_one_iff u v).mp m with ⟨rfl|rfl, h⟩|⟨rfl|rfl, h⟩
 · exact ⟨_, (squarePath_left h).1, injective_circlePoint (squarePath_left h).2⟩
 · exact ⟨_, (squarePath_right h).1, injective_circlePoint (squarePath_right h).2⟩
 · exact ⟨_, (squarePath_bottom h).1, injective_circlePoint (squarePath_bottom h).2⟩
 exact ⟨_, (squarePath_top h).1, injective_circlePoint (squarePath_top h).2⟩

open DifferentialTopology
/-- Identify K=SquareBoundary with DifferentialTopology.unitCircle using σ(s) ↦ beat (1/8+s) to put midpoint of I on beat zero. Distinct use from TorusEmbedding.circleEquiv. -/
def boundaryEquivCircle : SquareBoundary ≃ₜ DifferentialTopology.unitCircle:=
    periodicCurve_squarePath.homeomorphOfParametrizations (increasingLift_add (1/8)).periodicCurve_complexCircle
lemma angleEquiv_step (h : t ∈ J) : boundaryEquivCircle (squarePath t) = circleParam (1/8+t) :=
 periodicCurve_squarePath.homeomorph_apply _ h

lemma boundaryEquivCircle_bottom {z : SquareBoundary} {x : ℝ} (h : x ∈ Icc (-1) 1)
    (e : circlePoint z = (x,-1)) : boundaryEquivCircle z = circleParam (1/4+x/8) := by
 rw [← injective_circlePoint ((squarePath_bottom h).2.trans e.symm), angleEquiv_step (squarePath_bottom h).1]
 unfold bottomParameter
 congr 1; ring

lemma boundaryEquivCircle_right {z : SquareBoundary} {x : ℝ} (h : x ∈ Icc (-1) 1)
    (e : circlePoint z = (1, x)) : boundaryEquivCircle z = circleParam (1/2+x/8) := by
 rw [← injective_circlePoint ((squarePath_right h).2.trans e.symm), angleEquiv_step (squarePath_right h).1]
 unfold rightParameter
 congr 1; ring

lemma boundaryEquivCircle_top {z : SquareBoundary} {x : ℝ} (h : x ∈ Icc (-1) 1)
    (e : circlePoint z = (x, 1)) : boundaryEquivCircle z = circleParam (3/4-x/8) := by
 rw [← injective_circlePoint ((squarePath_top h).2.trans e.symm), angleEquiv_step (squarePath_top h).1]
 unfold topParameter
 congr 1; ring

lemma boundaryEquivCircle_left {z : SquareBoundary} {x : ℝ} (h : x ∈ Icc (-1) 1)
    (e : circlePoint z = (-1, x)) : boundaryEquivCircle z = circleParam (-x/8) := by
 rw [← injective_circlePoint ((squarePath_left h).2.trans e.symm), angleEquiv_step (squarePath_left h).1]
 unfold leftParameter
 refine DifferentialTopology.circleParam_eq.mpr ⟨1,?_⟩; rw[Int.cast_one]; ring

-- Grip the left edge
def angleLift (p : unitInterval) (t : ℝ) :=
  squarePath (p.val*t+(1-p.val)*edgeParameter 3 t)
lemma angleLift_endpoints (p) : angleLift p 0 = angleLift p 1 := by
 simp only [angleLift, edgeParameter_of_le (by norm_num : 4*(0 : ℝ) ≤ 3),
     edgeParameter_of_ge (by norm_num : 3+1 ≤ 4*(1 : ℝ)), mul_zero, mul_one, add_zero,
     add_sub_cancel]
 exact periodicCurve_squarePath.endpoints_eq

def reparametrize (p : unitInterval) : SquareBoundary → SquareBoundary :=
    periodicCurve_squarePath.push (angleLift p)
@[fun_prop] lemma reparametrize_ct : Continuous (uncurry reparametrize) :=
 periodicCurve_squarePath.push_family angleLift_endpoints (by unfold uncurry angleLift edgeParameter; fun_prop)
lemma reparametrize_step (p) (i : t ∈ J) : reparametrize p (squarePath t) = squarePath
    (p.val*t+(1-p.val)*edgeParameter 3 t) :=
 periodicCurve_squarePath.push_apply _ (angleLift_endpoints p) i
@[simp] lemma reparametrize_one (x : SquareBoundary) : reparametrize 1 x = x := by
 obtain ⟨t, i, rfl⟩ := periodicCurve_squarePath.surj x
 rw[reparametrize_step 1 i]; simp

lemma reparametrize_left {x : SquareBoundary} (h : reparametrize 0 x ≠ squarePath 0) :
    (circlePoint x).1 = -1 ∧ |(circlePoint x).2|<1 := by
 obtain ⟨t, i, rfl⟩ := periodicCurve_squarePath.surj x
 rw [reparametrize_step 0 i] at h
 simp at h
 have l : 3<4*t := lt_of_not_ge fun u => h (by rw [edgeParameter_of_le u])
 have k : 4*t<4 := lt_of_not_ge fun u => h (by rw [edgeParameter_of_ge (show 3+1 ≤ 4*t by linarith)]; exact periodicCurve_squarePath.endpoints_eq.symm)
 rw [squarePath_apply i, squareCoordinates_left l.le k.le]
 exact ⟨rfl, abs_lt.mpr (by dsimp; constructor<;>linarith)⟩

end SquareCircle

end GeometricTopology

end

end

end OAI
