module

public import OAI.DifferentialTopology.Handles.Commutators
public import OAI.DifferentialTopology.IsotopyConjugation
public import OAI.DifferentialTopology.Handles.FingerCoordinates

/-! The displacement of the moving sheet in the height coordinate of a finger chart. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

/-- The line in the normal 3-space along which to look for roots. -/
def longitudinalAxis (x : ℝ) : normalThreeSpace := ((x, 0), 0)
@[simp] lemma longitudinalAxis_zero : longitudinalAxis 0 = 0 := rfl
@[simp] lemma longitudinalAxis_eq0 {x : ℝ} : longitudinalAxis x = 0 ↔ x = 0 := by simp[longitudinalAxis]

@[fun_prop] lemma smoothAt_longitudinalAxis (x : ℝ) : SmoothAt longitudinalAxis x := by unfold longitudinalAxis; fun_prop
@[fun_prop] lemma cont_longitudinalAxis : Continuous longitudinalAxis := continuous_iff_continuousAt.mpr
   fun x => (smoothAt_longitudinalAxis x).continuousAt

variable {b : normalThreeSpace → ℝ} {s : ℝ}

def heightInterpolation (b : normalThreeSpace → ℝ) (t : ℝ) (v : normalThreeSpace) := 1+b v*(t-1)
lemma heightInterpolation_smoothAt (d : SmoothCutoff b) (t : ℝ) (v : normalThreeSpace) :
    SmoothAt (heightInterpolation b t) v := by
 unfold heightInterpolation
 have := d.smoothAt v
 fun_prop

def axialHeight (b : normalThreeSpace → ℝ) (z : ℝ×ℝ) :=
    heightInterpolation b z.1 (longitudinalAxis z.2)
lemma smoothAt_axialHeight (d : SmoothCutoff b) (p : ℝ×ℝ) : SmoothAt (axialHeight b) p := by
 unfold axialHeight heightInterpolation
 have := d.smoothAt (longitudinalAxis p.2)
 fun_prop

lemma heightInterpolation_surjectiveDifferential (d : SmoothCutoff b) {x : ℝ}
    (e : axialHeight b (s, x) = 0) :
 SurjectiveDifferential (axialHeight b) (s, x) := by
 have i : b (longitudinalAxis x) ≠ 0 := fun r => by simp[axialHeight, heightInterpolation, r] at e

 rw [SurjectiveDifferential.iff_surjective_of_vectorTarget]
 intro w
 refine ⟨(w/b (longitudinalAxis x), 0),?_⟩
 rw[←differential_apply_left (smoothAt_axialHeight d (s, x))]
 simp [axialHeight, heightInterpolation, differentialProc]
 rw [tangentProjection_eq_id]
 change b _ * (w / b _) = w
 exact mul_div_cancel₀ _ i

lemma heightInterpolation_neg (d : SmoothCutoff b) {A : Set ℝ} (n : A ∈ 𝓝 (0 : ℝ)) :
 ∃t∈A,t<0∧∀x,heightInterpolation b t (longitudinalAxis x)=0→LocalDiffeoAt (heightInterpolation b t∘longitudinalAxis) x:=by
 obtain ⟨p, n, u⟩ := Metric.mem_nhds_iff.mp n
 let F := 𝓝 (-p/2) ⊓ genericParameters ℝ
 have c : (-p/2) ∈ ball (0 : ℝ) p := by rw[mem_ball, Real.dist_eq, abs_lt]; constructor<;>linarith
 have w:∀ᶠt in F,(t∈ball 0 p ∧ t<0):=
    Eventually.filter_mono (show F ≤ 𝓝 (-p/2) from inf_le_left)
       ((isOpen_ball.eventually_mem c).and (gt_mem_nhds (by linarith : -p/2<0)))
 obtain ⟨t, ⟨i, j⟩, q⟩ := (w.and ((generic_regular_slices (axialHeight b)).filter_mono (show F ≤ _ from inf_le_right))).exists
 refine ⟨t, u i, j, fun x e =>?_⟩
 have r := q x (by simp[localDim_eq_finrank]) e (smoothAt_axialHeight d _) (heightInterpolation_surjectiveDifferential d e)
 have s : SmoothAt (heightInterpolation b t ∘ longitudinalAxis) x := (smoothAt_axialHeight d (t, x)).right
 exact ⟨⟨s, (injective_iff_surjective_of_dim_eq s (by simp[localDim_eq_finrank])).2 r⟩, r⟩

structure AdmissibleHeight (o : FingerChart X) (c : normalThreeSpace → ℝ) : Prop where
 smoothAt :∀ w, SmoothAt c w
 memInterval :∀ w, c w ∈ o.interval
 le_one :∀ w, c w ≤ 1

structure FingerMove (X : Type)[TopologicalSpace X] where
 height : normalThreeSpace → ℝ
 homeomorph:X≃ₜX

structure CreatesCrossing (o : FingerChart X) (p : FingerMove X) :
    Prop extends AdmissibleHeight o p.height where
 negativeAtZero : p.height 0<0
 crossing:∀x,p.height (longitudinalAxis x)=0→LocalDiffeoAt (p.height∘longitudinalAxis) x
 ambientIsotopy : IsAmbientIsotopyEnd p.homeomorph o.image
 displaces :∀ w ∈ ball 0 o.radius, p.homeomorph (o.chart (1, w)) = o.chart (p.height w, w)

structure SupportedHeight (o : FingerChart X) (p : FingerMove X) (D : Set X) (x : ℝ) : Prop
   extends CreatesCrossing o p where
 equalsOne : p.height (longitudinalAxis x) = 1
 supportControl :∀ w ∈ ball 0 o.radius, p.height w ≠ 1 → o.chart (1, w) ∈ D ∧ o.chart (p.height w, w) ∈ D

variable {o : FingerChart X} {D : Set X} {x : ℝ}

lemma heightInterpolation_icc (d : SmoothCutoff b) (h : s<0) (w : normalThreeSpace) :
   heightInterpolation b s w ∈ Icc s 1 :=
   ⟨by unfold heightInterpolation; nlinarith[(d.values w).2],
    by unfold heightInterpolation; nlinarith[(d.values w).1]⟩

lemma RegularFingerChart.exists_supported_height (i : RegularFingerChart o)
    (v : D ∈ 𝓝ˢ (arcImage o.chart)) (n : x ≠ 0) :
  ∃ p, SupportedHeight o p D x := by
  have y : (o.domain ∩ o.chart ⁻¹' D) ∈ 𝓝ˢ fingerAxisSegment := inter_mem
     (i.isOpen_domain.mem_nhdsSet.mpr i.axis_subset_domain)
     (mem_nhdsSet_iff_forall.mpr fun t j => (i.diffeoOn.localDiffeoAt _ (i.axis_subset_domain j)).smoothAt.continuousAt
        (mem_nhdsSet_iff_forall.mp v _ (mem_image_of_mem _ j)))
  obtain ⟨A, W, a, r, b, l, u, _, q⟩ := exists_arc_neighborhood (i.diffeoOn.mono i.axis_subset_domain) y
  obtain ⟨c, h, w, d⟩ := exists_smooth_cutoff (p := fun t => t ∈ W ∧ t ≠ longitudinalAxis x) isCompact_singleton
      (by rintro _ (rfl : _ = (0 : normalThreeSpace)); exact
        (b.eventually_mem u).and (eventually_ne_nhds (Ne.symm (mt longitudinalAxis_eq0.mp n))))
  rw[nhdsSet_singleton] at w
  obtain ⟨T, g, k, p⟩ := heightInterpolation_neg h (a.mem_nhds (l zero_mem_timeInterval))
  obtain ⟨f, K, s, t, j, m, _⟩ := exists_supported_vertical_isotopy a r (l one_mem_timeInterval) g h
        (fun _ i => (d _ i).1)

  have a' (x : normalThreeSpace) : heightInterpolation c T x ∈ A :=
     r.ordConnected.out g (l one_mem_timeInterval) (heightInterpolation_icc h k x)
  obtain ⟨u', _, y', z', _⟩ := j.transfer i.diffeoOn i.isOpen_domain s
      ((t.trans q).trans inter_subset_left)
  obtain ⟨e, j', f'⟩ := y' _ one_mem_timeInterval
  have z (w : normalThreeSpace) (d': heightInterpolation c T w ≠ 1) : w ∈ W ∧ w ≠ longitudinalAxis x :=
     d w (subset_closure (show c w ≠ 0 from
       fun r => d' (by simp [heightInterpolation, r])))
  refine ⟨⟨heightInterpolation c T, e⟩, ⟨⟨⟨heightInterpolation_smoothAt h T,
    fun x => (q (a := (heightInterpolation c T x, 0)) ⟨a' x, u⟩).1.1,
    fun x => (heightInterpolation_icc h k x).2⟩,?_, p, j',?_⟩,
    by_contra fun l => (z _ l).2 rfl,
    fun w _ L => ⟨(q ⟨l one_mem_timeInterval, (z _ L).1⟩).2, (q ⟨a' w, (z _ L).1⟩).2⟩⟩⟩
  · change heightInterpolation c T 0<0
    unfold heightInterpolation
    rw[w.self_of_nhds]
    linarith
  intro v g
  change e _ = o.chart (heightInterpolation _ _ v, v)
  rw[f', z' _ one_mem_timeInterval _ ⟨i.containsUnitInterval one_mem_timeInterval, g⟩, m, one_mul]
  rfl

end DifferentialTopology.Handles

end

end

end OAI
