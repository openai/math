module

public import OAI.DifferentialTopology.Handles.MorseCoordinates

/-! Parametrizations of the attaching regions near a Morse critical level. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {p q : ℕ} {R t : ℝ}

def transverseRadius (R t : ℝ) := Real.sqrt ((R-t)/2)
def longitudinalRadius (R t : ℝ) (z : euclidean q) := Real.sqrt (t+((R-t)/2)*‖z‖^2)
def radiusSqAt (R t r : ℝ) := t + (R-t)*r^2

@[simp] lemma radiusSqAt_one : radiusSqAt R t 1 = R := by simp [radiusSqAt]
lemma transverseRadius_pos (l : t < R) : 0 < transverseRadius R t := Real.sqrt_pos.mpr (by linarith)
lemma transverseRadius_sq (l : t < R) : transverseRadius R t ^ 2 = (R-t)/2 :=
    Real.sq_sqrt (by linarith)

lemma longitudinalRadius_pos (h : t ∈ Ioo 0 R) (z : euclidean q) : 0 < longitudinalRadius R t z :=
 Real.sqrt_pos.mpr (by
    have : 0 < R-t := sub_pos.mpr h.2
    have := h.1
    positivity)

lemma longitudinalRadius_sq (h : t ∈ Ioo 0 R) (z : euclidean q) :
    longitudinalRadius R t z ^ 2 = t+((R-t)/2)*‖z‖^2 :=
  Real.sq_sqrt (by
    have : 0 < R-t := sub_pos.mpr h.2
    have := h.1
    positivity)

def levelParametrization (R t : ℝ) (y : attachingChartDomain p q) : morseCoordinates p q :=
 (longitudinalRadius R t y.2 • y.1.val, transverseRadius R t • y.2)

lemma levelParametrization_smoothAt (h : t ∈ Ioo 0 R) (y : attachingChartDomain p q) :
    SmoothAt (levelParametrization R t) y := by
 have := h.1
 have : 0 < R-t := sub_pos.mpr h.2
 unfold levelParametrization longitudinalRadius; fun_prop (disch := positivity)

lemma levelParametrization_norm (h : t ∈ Ioo 0 R) (y : attachingChartDomain p q) :
   ‖(levelParametrization R t y).1‖ = longitudinalRadius R t y.2 :=
 norm_fromPolar (q := (y.1, _)) (longitudinalRadius_pos h y.2).le

lemma levelParametrization_norm' (h : t ∈ Ioo 0 R) (y : attachingChartDomain p q) :
   ‖(levelParametrization R t y).2‖ = transverseRadius R t * ‖y.2‖ := by
 simp [levelParametrization, norm_smul, abs_of_pos (transverseRadius_pos h.2)]

lemma levelParametrization_length (h : t ∈ Ioo 0 R) (y : attachingChartDomain p q) :
   radiusSq (levelParametrization R t y) = radiusSqAt R t ‖y.2‖ := by
 rw [radiusSq, levelParametrization_norm h, levelParametrization_norm' h, longitudinalRadius_sq h, mul_pow, transverseRadius_sq h.2]
 unfold radiusSqAt; ring

lemma levelParametrization_morseForm (h : t ∈ Ioo 0 R) (y : attachingChartDomain p q) :
   morseForm (levelParametrization R t y) = -t := by
 rw [morseForm, levelParametrization_norm h, levelParametrization_norm' h, longitudinalRadius_sq h, mul_pow, transverseRadius_sq h.2]; ring

def levelCoordinates (R t : ℝ) [Nonempty (unitEuclideanSphere p)] (z : morseCoordinates p q) :
    attachingChartDomain p q :=
 (radialDirection z.1, (transverseRadius R t)⁻¹ • z.2)

lemma leftInverse_levelCoordinates [Nonempty (unitEuclideanSphere p)] (h : t ∈ Ioo 0 R)
    (x : attachingChartDomain p q) :
    levelCoordinates R t (levelParametrization R t x) = x :=
  Prod.ext (radialDirection_fromPolar (q := (x.1, _)) (longitudinalRadius_pos h x.2))
     (inv_smul_smul₀ (transverseRadius_pos h.2).ne' _)

lemma levelParametrization_embeddingOn (h : t ∈ Ioo 0 R) : EmbeddingOn (levelParametrization R t)
   (univ : Set (attachingChartDomain p q)) := by
 refine ⟨fun x _ => ?_, fun x _ y _ n => ?_⟩
 · have : Nonempty (unitEuclideanSphere p) := ⟨x.1⟩
   have w : (levelParametrization R t x).1 ≠ 0 :=
      norm_pos_iff.mp ((levelParametrization_norm h x).symm ▸ longitudinalRadius_pos h _)
   exact LeftInverseGerm.immersionAt (g := levelCoordinates R t)
     ⟨levelParametrization_smoothAt h _, ((SmoothAt.fst _).thenComp (SmoothAt.radialDirection_smoothAt w)).mk (by fun_prop),
       .of_forall (leftInverse_levelCoordinates h)⟩
 · have : Nonempty (unitEuclideanSphere p) := ⟨x.1⟩
   exact LeftInverse.injective (f := levelParametrization R t) (leftInverse_levelCoordinates h) n

lemma levelParametrization_range (h : t ∈ Ioo 0 R) (z : morseCoordinates p q) :
    z ∈ range (levelParametrization R t) ↔ morseForm z = -t := by
 refine ⟨?_, fun e => ?_⟩
 · rintro ⟨_, rfl⟩; exact levelParametrization_morseForm h _
 unfold morseForm at e
 have w : z.1 ≠ 0 := by intro d; rw [d, norm_zero] at e; nlinarith [h.1, sq_nonneg ‖z.2‖]
 let y : attachingChartDomain p q := (normalize w, (transverseRadius R t)⁻¹ • z.2)
 have k : (levelParametrization R t y).2 = z.2 := smul_inv_smul₀ (transverseRadius_pos h.2).ne' _
 have E := levelParametrization_morseForm h y
 unfold morseForm at E
 rw [levelParametrization_norm h, k] at E
 have n : longitudinalRadius R t y.2 = ‖z.1‖ :=
    (sq_eq_sq₀ (longitudinalRadius_pos h _).le (norm_nonneg _)).mp (by linarith)
 exact ⟨y, Prod.ext (by unfold levelParametrization; rw [n]; simp [y, normalize, w]) k⟩

lemma attach_radialCoordinates (h : t ∈ Ioo 0 R) (x : unitEuclideanSphere p)
    (y : unitEuclideanSphere q)
    (r : ℝ) (u : 0 ≤ r) :
    levelParametrization R t (radialCoordinates x y r) = cornerParametrization (radiusSqAt R t r) (-t) (x, y) := by
 have e : longitudinalRadius R t (radialCoordinates x y r).2 = levelRadius (radiusSqAt R t r) (- -t) := by
    rw [longitudinalRadius, norm_snd_radialCoordinates _ _ u, levelRadius, radiusSqAt]; congr 1; ring
 have b : transverseRadius R t * r = levelRadius (radiusSqAt R t r) (-t) := by
    rw [levelRadius, radiusSqAt, show (t + (R-t)*r^2+-t)/2 =
        ((R-t)/2)*r^2 by ring, Real.sqrt_mul (show 0 ≤ (R-t)/2 by linarith [h.2]),
        Real.sqrt_sq u]
    rfl
 exact Prod.ext (congr_arg (fun d => d • x.val) e)
       ((mul_smul _ _ _).symm.trans (congr_arg (fun d => d • y.val) b))

lemma levelParametrization_weak (h : t ∈ Ioo 0 R) (y : attachingChartDomain p q) :
   radiusSq (levelParametrization R t y) ≤ R ↔ ‖y.2‖ ≤ 1 := by
 rw [levelParametrization_length h, radiusSqAt]
 have : 0 < R-t := sub_pos.mpr h.2
 rw [add_comm,← le_sub_iff_add_le]
 conv_lhs => rhs; rw [←mul_one (R-t)]
 rw [mul_le_mul_iff_right₀ this]
 exact sq_le_one_iff₀ (norm_nonneg _)
lemma levelParametrization_strong (h : t ∈ Ioo 0 R) (y : attachingChartDomain p q) :
   radiusSq (levelParametrization R t y) < R ↔ ‖y.2‖ < 1 := by
 rw [levelParametrization_length h, radiusSqAt]
 have : 0 < R-t := sub_pos.mpr h.2
 rw [add_comm,← lt_sub_iff_add_lt]
 conv_lhs => rhs; rw [←mul_one (R-t)]
 rw [mul_lt_mul_iff_right₀ this]
 simp

end DifferentialTopology.Handles

end

end

end OAI
