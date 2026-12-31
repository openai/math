module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import Mathlib.Analysis.LocallyConvex.Separation

-- internal

/-!
# Smooth blending of bounded data

The data need not even be measurable. First make a bounded measurable
field by choosing nearby samples using a dense sequence; then apply a
positive mollifier.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Glaze

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

variable {d : ℕ} {F : Type} [NormedAddCommGroup F]

-- begin internal

open Paint TopologicalSpace

private lemma found {r : ℝ} (hr : 0 < r) (y : X d) :
    ∃ n, dist y (denseSeq (X d) n) < r/8 :=
  (denseRange_denseSeq _).exists_dist_lt y (by positivity)

open Classical in
private def sample (r : ℝ) (s : Set (X d)) (f : X d → F) (n : ℕ) : F :=
  if h : ∃ z ∈ s, dist z (denseSeq (X d) n) < r/2 then f h.choose else 0

private def fill (r : ℝ) (s : Set (X d)) (f : X d → F) (y : X d) : F :=
  if hr : 0 < r then sample r s f (Nat.find (found hr y)) else 0

section

variable {r B : ℝ} {s : Set (X d)} {f : X d → F}

private lemma fill_wash (hr : 0 < r) (hB : 0 ≤ B) (hb : ∀ x ∈ s, ‖f x‖ ≤ B) :
    Wash (fill r s f) B := by
  unfold fill
  simp only [dite_eq_left hr]
  constructor
  · exact (continuous_of_discreteTopology (f := sample r s f)).stronglyMeasurable.comp_measurable
      (measurable_find (found hr) (fun _ => Metric.isOpen_ball.measurableSet))
  · intro y
    unfold sample
    split
    · rename_i h
      exact hb _ h.choose_spec.1
    · simpa using hB

private lemma fill_mem (hr : 0 < r) {x u : X d} (hx : x ∈ s) (hu : dye d u ≠ 0) :
    fill r s f (x + r • u) ∈ f '' (s ∩ Metric.ball x r) := by
  rw [fill, dite_eq_left hr]
  have h := Nat.find_spec (found hr (x+r • u))
  generalize Nat.find (found hr (x+r • u)) = n at h ⊢
  have hx' : dist x (denseSeq (X d) n) < r/2 := by
    linarith [dist_triangle x (x+r • u) (denseSeq (X d) n), dist_comm x (x+r • u),
      small hr hu x]
  have hm : ∃ z ∈ s, dist z (denseSeq (X d) n) < r/2 := ⟨x, hx, hx'⟩
  rw [sample, dite_eq_left hm]
  refine Set.mem_image_of_mem _ ⟨hm.choose_spec.1, ?_⟩
  exact lt_of_le_of_lt (dist_triangle_right _ _ _)
    ((add_lt_add hm.choose_spec.2 hx').trans_le (add_halves r).le)

end

-- end internal

/-- Smooth local blending on `s`, at radius `r`. -/
def blend {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℝ) (s : Set (X d)) (f : X d → F) : X d → F := /-impl-/
  moll (dye d) r (fill r s f)

-- Keep existing complete-space API (the membership assertion uses
-- completeness; the bounds separately need not).

set_option linter.unusedSectionVars false

variable [NormedSpace ℝ F] [CompleteSpace F]
variable {r B : ℝ} {s : Set (X d)} {f : X d → F}

lemma blend_contDiff (hr : 0 < r) (hb : ∀ x ∈ s, ‖f x‖ ≤ B) :
    ContDiff ℝ ∞ (blend r s f) := /-impl-/ by
  have hw := fill_wash hr (le_max_right B 0) (fun x hx => (hb x hx).trans (le_max_left ..))
  exact (dye_kernel d).moll_smooth hr (hw.loc r)

lemma blend_mem (hr : 0 < r) (hb : ∀ x ∈ s, ‖f x‖ ≤ B)
    {x : X d} (hx : x ∈ s) :
    blend r s f x ∈ closedConvexHull ℝ (f '' (s ∩ Metric.ball x r)) := /-impl-/ by
  have hw := fill_wash hr ((norm_nonneg _).trans (hb x hx)) hb
  by_contra hn
  obtain ⟨L, c, hc, hlt⟩ := geometric_hahn_banach_closed_point
    (convex_closedConvexHull ..) (isClosed_closedConvexHull ..) hn
  apply hlt.not_ge
  rw [blend, moll, ← L.integral_comp_comm (hw.integrable x r)]
  have hie : ∫ u, dye d u * c = c := by rw [integral_mul_const, dye_mass, one_mul]
  refine le_trans ?_ hie.le
  refine integral_mono (L.integrable_comp (hw.integrable x r))
    ((dye_kernel d).integrable.mul_const c) (fun u => ?_)
  by_cases hu : dye d u = 0
  · simp [hu]
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (hc _ (subset_closedConvexHull (fill_mem hr hx hu))).le (dye_nonneg u)

lemma blend_norm_le (hr : 0 < r) (hB : 0 ≤ B) (hb : ∀ x ∈ s, ‖f x‖ ≤ B)
    (x : X d) : ‖blend r s f x‖ ≤ B := /-impl-/
  norm_moll_dye_le x (fun _ _ => (fill_wash hr hB hb).bound _)

lemma blend_bound (d k : ℕ) :
    ∃ C > 0, ∀ (r B : ℝ), 0 < r → 0 ≤ B → ∀ (s : Set (X d)) (f : X d → F),
      (∀ x ∈ s, ‖f x‖ ≤ B) → ∀ (x : X d) (w : List (Fin d)), w.length ≤ k →
        ‖pds w (blend r s f) x‖ ≤ C * B * r⁻¹ ^ w.length := /-impl-/ by
  obtain ⟨C, hC, h⟩ := wash_bound (F := F) d k
  exact ⟨C, hC, fun r B hr hB _ _ hb => h r B hr _ (fill_wash hr hB hb)⟩

lemma blend_sym (G : Gauge) {δ A : ℋ ℝ} (hr : Ev (0 < δ))
    {S : ℋ (Set (X d))} {g : ℋ (X d → F)}
    (hb : ∀ y : ℋ (X d), Ev (y ∈ S) → G.Dom (g y) A)
    (x : ℋ (X d)) : G.Sym ⊤ (blend δ S g) x (fun _ => δ⁻¹) A := /-impl-/ by
  obtain ⟨c, hc, hu⟩ := Gauge.Dom.uniform (x := g) (a := fun _ => A) (p := fun y => y ∈ S) hb
  have hw : Ev (Wash (fill δ S g) (c * |A|)) := by
    evt [hr, hu]
    exact fill_wash hr (mul_nonneg (zero_le_one.trans hu.1) (abs_nonneg _)) hu.2
  refine (wash_sym G hr hw x).mono ?_
  simpa using hc.mul_real (Gauge.Dom.refl (a := A)).norm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Glaze
