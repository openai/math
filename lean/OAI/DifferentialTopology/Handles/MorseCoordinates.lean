module

public import OAI.DifferentialTopology.Handles.CriticalSurgery

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {p q : ℕ} {R S t δ : ℝ}
abbrev morseCoordinates (p q : ℕ) := euclidean p × euclidean q

def radiusSq (x : morseCoordinates p q) : ℝ := ‖x.1‖^2 + ‖x.2‖^2
def morseForm (x : morseCoordinates p q) : ℝ := ‖x.2‖^2 - ‖x.1‖^2
abbrev closedCoordinateBall (p q : ℕ) (R : ℝ) := {x : morseCoordinates p q | radiusSq x ≤ R}
abbrev openCoordinateBall (p q : ℕ) (R : ℝ) := {x : morseCoordinates p q | radiusSq x < R}

lemma length_cont : Continuous (radiusSq (p := p) (q := q)) := by unfold radiusSq; fun_prop
lemma morseForm_cont : Continuous (morseForm (p := p) (q := q)) := by unfold morseForm; fun_prop
@[fun_prop] lemma length_smoothAt (x : morseCoordinates p q) : SmoothAt radiusSq x := by unfold radiusSq; fun_prop
@[fun_prop] lemma morseForm_smoothAt (x : morseCoordinates p q) : SmoothAt morseForm x := by unfold morseForm; fun_prop
lemma qnorm (x : morseCoordinates p q) : ‖x‖^2 ≤ radiusSq x := by
 rw [Prod.norm_def]; unfold radiusSq; rcases le_total ‖x.1‖ ‖x.2‖ with g|g
 · rw [max_eq_right g]; nlinarith
 rw [max_eq_left g]; nlinarith

lemma round_in_ball (p q : ℕ) (R : ℝ) :
   closedCoordinateBall p q R ⊆ closedBall 0 (Real.sqrt R) := by
 intro x t
 rw [mem_closedBall, dist_zero_right]
 exact Real.le_sqrt_of_sq_le ((qnorm x).trans t)

lemma round_compact (p q) (R : ℝ) : IsCompact (closedCoordinateBall p q R) :=
 (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_le length_cont continuous_const) (round_in_ball _ _ _)

lemma round_small {K : Set (morseCoordinates p q)} (i : K ∈ 𝓝 0) :
    ∃ R > 0, closedCoordinateBall p q R ⊆ K := by
 obtain ⟨R, h, r⟩ := nhds_basis_closedBall.mem_iff.mp i
 refine ⟨R^2, by positivity, (round_in_ball _ _ _).trans ?_⟩
 rw [Real.sqrt_sq h.le]; exact r

lemma ballQ_swap (x : morseCoordinates p q) : radiusSq x.swap = radiusSq x :=
 by simp [radiusSq, add_comm]
lemma morseForm_swap (x : morseCoordinates p q) : morseForm x.swap = -morseForm x :=
 by simp [morseForm]

-- Coordinates on a neighborhood of the link.
abbrev cornerSphereProduct (p q : ℕ) := commonBoundary (euclidean p) (euclidean q)

def levelRadius (R t : ℝ) := Real.sqrt ((R + t)/2)
lemma step_pos (a : |t| < R) : 0 < levelRadius R t :=
   Real.sqrt_pos.mpr (by linarith [(abs_lt.mp a).1])
lemma step_sq (a : |t| < R) : levelRadius R t ^ 2 = (R + t) / 2 :=
   Real.sq_sqrt (by linarith [(abs_lt.mp a).1])
lemma abs_lt_neg' (a : |t| < R) : |-t| < R := by rwa [abs_neg]

def cornerParametrization (R t : ℝ) (x : cornerSphereProduct p q) : morseCoordinates p q :=
   (levelRadius R (-t) • x.1.val, levelRadius R t • x.2.val)

lemma cornerParametrization_cont : Continuous
    (fun z : ℝ × ℝ × cornerSphereProduct p q => cornerParametrization z.1 z.2.1 z.2.2) :=
 by unfold cornerParametrization levelRadius; fun_prop

lemma cornerParametrization_swap (x : cornerSphereProduct p q) :
    (cornerParametrization R t x).swap = cornerParametrization R (-t) x.swap :=
 by simp [cornerParametrization]

variable (x : cornerSphereProduct p q)
lemma cornerParametrization_fst (a : |t| < R) :
    ‖(cornerParametrization R t x).1‖ = levelRadius R (-t) :=
 norm_fromPolar (q := (x.1, _)) (step_pos (abs_lt_neg' a)).le

lemma cornerParametrization_snd (a : |t| < R) : ‖(cornerParametrization R t x).2‖ = levelRadius R t :=
 norm_fromPolar (q := (x.2, _)) (step_pos a).le

lemma cornerParametrization_length (a : |t| < R) : radiusSq (cornerParametrization R t x) = R := by
 rw [radiusSq, cornerParametrization_fst x a, cornerParametrization_snd x a, step_sq (abs_lt_neg' a), step_sq a]; ring
lemma cornerParametrization_morseForm (a : |t| < R) : morseForm
    (cornerParametrization R t x) = t := by
 rw [morseForm, cornerParametrization_fst x a, cornerParametrization_snd x a, step_sq (abs_lt_neg' a), step_sq a]; ring

lemma cornerParametrization_range (a : |t| < R) {z : morseCoordinates p q}
    (b : radiusSq z = R) (c : morseForm z = t) :
    z ∈ range (cornerParametrization R t) := by
 unfold radiusSq at b; unfold morseForm at c
 have d := step_sq (abs_lt_neg' a)
 have e := step_sq a
 have i := step_pos (abs_lt_neg' a)
 have j := step_pos a
 have p : levelRadius R (-t) = ‖z.1‖ :=
   (sq_eq_sq₀ i.le (norm_nonneg _)).mp (by linarith)
 have q : levelRadius R t = ‖z.2‖ :=
   (sq_eq_sq₀ j.le (norm_nonneg _)).mp (by linarith)
 exact ⟨(normalize (norm_pos_iff.mp (p.symm ▸ i)),
      normalize (norm_pos_iff.mp (q.symm ▸ j))),
      by simp [normalize, cornerParametrization, p, q, norm_ne_zero_iff.mpr (norm_pos_iff.mp (p.symm ▸ i)),
          norm_ne_zero_iff.mpr (norm_pos_iff.mp (q.symm ▸ j))]⟩

end DifferentialTopology.Handles

end

end

end OAI
