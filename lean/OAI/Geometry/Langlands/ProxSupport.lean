module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Stationarity of proximal points

Specialized Moreau formula calculations for homogeneous costs on metric
cones. Compare also the general envelope theory in `OAI.NumberTheory.Langlands.Concave.Moreau`.
Here we use explicit supporting functionals directly; the envelope at a
proximal point is just the drop in squared norm divided by twice the time.
No convexity or completeness is required for these formulas. In the
complete and convex homogeneous setting compare also `OAI.NumberTheory.Langlands.EN.GoodCost.CostHN`
(the same support certificate is `IsHN` for the scaled tilted cost).
Keeping this direct low-dependency approach (in particular independent
of general CAT(0) minimization theory) also permits arbitrary universes here.
See P1 calculus:regularization.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.Geometry.Langlands

open NumberTheory.Langlands

variable {X : Type*} [MetricSpace X] [Zero X]

/-- A supporting-functional certificate that `y` is a proximal point:
the functional supports the cost at `y`. -/
structure IsProxSupport (f : X → EReal) (t : ℝ) (x y : X) : Prop where
  le (z : X) : ↑((pairing x z - pairing y z) / t : ℝ) ≤ f z
  eq : f y = ↑((pairing x y - pairing y y) / t : ℝ)

def proxDrop (t : ℝ) (x y : X) : ℝ :=
  (dist x 0 ^ 2 - dist y 0 ^ 2) / (2 * t)

namespace IsProxSupport

variable {f : X → EReal} {t : ℝ} {x x' y y' : X}

lemma sharp (h : IsProxSupport f t x y) :
    f y + ↑(dist x y ^ 2 / (2 * t) : ℝ) = ↑(proxDrop t x y) := by
  rw [h.eq, ← EReal.coe_add, proxDrop, pairing_self, pairing]
  congr 1
  ring

lemma bound (h : IsProxSupport f t x y) (z : X) :
    ↑(proxDrop t x y + dist y z ^ 2 / (2 * t) : ℝ) ≤
      f z + ↑(dist x z ^ 2 / (2 * t) : ℝ) := by
  apply le_trans _ (add_le_add (h.le z) le_rfl)
  rw [← EReal.coe_add, proxDrop, pairing, pairing]
  refine EReal.coe_le_coe_iff.mpr (le_of_eq ?_)
  ring

lemma proxDrop_bound (h : IsProxSupport f t x y) (ht : 0 ≤ t) (z : X) :
    ↑(proxDrop t x y) ≤ f z + ↑(dist x z ^ 2 / (2 * t) : ℝ) :=
  (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right (by positivity))).trans (h.bound z)

lemma optimal (h : IsProxSupport f t x y) (ht : 0 ≤ t) (z : X) :
    f y + ↑(dist x y ^ 2 / (2 * t) : ℝ) ≤ f z + ↑(dist x z ^ 2 / (2 * t) : ℝ) :=
  h.sharp.le.trans (h.proxDrop_bound ht z)

lemma eq_of_le (h : IsProxSupport f t x y) (ht : 0 < t)
    (h' : f y' + ↑(dist x y' ^ 2 / (2 * t) : ℝ) ≤ f y + ↑(dist x y ^ 2 / (2 * t) : ℝ)) :
    y' = y := by
  by_contra hn
  have hd := dist_pos.mpr (Ne.symm hn)
  exact (lt_add_of_pos_right (proxDrop t x y) (div_pos (pow_pos hd 2)
    (mul_pos zero_lt_two ht))).not_ge
    (EReal.coe_le_coe_iff.mp ((h.bound y').trans (h'.trans h.sharp.le)))

lemma unique (h : IsProxSupport f t x y) (h' : IsProxSupport f t x y') (ht : 0 < t) :
    y = y' :=
  h'.eq_of_le ht (h.optimal ht.le y')

lemma proxDrop_le (h : IsProxSupport f t x y) (ht : 0 ≤ t) :
    ↑(proxDrop t x y) ≤ f x := by
  simpa using h.proxDrop_bound ht x

lemma le_proxDrop (h : IsProxSupport f t x y) (ht : 0 ≤ t) :
    f y ≤ ↑(proxDrop t x y) := by
  rw [← h.sharp]
  exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity))

lemma dist_le [CAT0 X] (h : IsProxSupport f t x y)
    (h' : IsProxSupport f t x' y') (ht : 0 < t) :
    dist y y' ≤ dist x x' := by
  have p := (div_le_div_iff_of_pos_right ht).mp
    (EReal.coe_le_coe_iff.mp ((h.le y').trans h'.eq.le))
  have q := (div_le_div_iff_of_pos_right ht).mp
    (EReal.coe_le_coe_iff.mp ((h'.le y).trans h.eq.le))
  rcases le_or_gt (dist y y') 0 with hd|hd
  · exact hd.trans dist_nonneg
  apply le_of_mul_le_mul_right _ hd
  rw [← sq, dist_sq_eq, ← pairing_self, ← pairing_self]
  linear_combination p + q + pairing_comm y' y +
    (le_abs_self _).trans (pairing_quadrilateral x x' y y')

lemma ne_top (h : IsProxSupport f t x y) : f y ≠ ⊤ :=
  h.eq ▸ EReal.coe_ne_top _

lemma scale [CAT0Cone X] (h : IsProxSupport f t x y) {a : ℝ} (ha : 0 < a)
    (hf : f (dilate a y) = ↑a * f y) :
    IsProxSupport f (a * t) (dilate a x) (dilate a y) where
  le z := by
    rw [pairing_dilate _ _ ha.le, pairing_dilate _ _ ha.le,
      ← mul_sub, mul_div_mul_left _ _ ha.ne']
    exact h.le z
  eq := by
    rw [pairing_dilate _ _ ha.le, pairing_dilate _ _ ha.le,
      ← mul_sub, mul_div_mul_left _ _ ha.ne', pairing_dilate_right _ _ ha.le,
      pairing_dilate_right _ _ ha.le, hf, h.eq, ← EReal.coe_mul, ← mul_div_assoc, ← mul_sub]

private lemma speed {s : ℝ}
    (h : IsProxSupport f t x y) (h' : IsProxSupport f s x y') (ht : 0 < t) :
    proxDrop t x y + dist x y' ^ 2 / (2 * s) ≤
    proxDrop s x y' + dist x y' ^ 2 / (2 * t) := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, ← h'.sharp, add_right_comm (f y')]
  exact add_le_add (h.proxDrop_bound ht.le y') le_rfl

lemma antitone {s : ℝ} (h : IsProxSupport f t x y)
    (h' : IsProxSupport f s x y') (hs : 0 < s) (hst : s ≤ t) :
    proxDrop t x y ≤ proxDrop s x y' := by
  have hd : dist x y' ^ 2 / (2 * t) ≤ dist x y' ^ 2 / (2 * s) := by gcongr
  linear_combination h.speed h' (hs.trans_le hst) + hd

variable {u : ℝ → X}

lemma tendsto_of_bound (h : ∀ t, 0 < t → IsProxSupport f t x (u t)) {a : ℝ}
    (ha : ∀ t, 0 < t → proxDrop t x (u t) ≤ a) :
    Tendsto u (𝓝[>] 0) (𝓝 x) := by
  have hq : Tendsto (fun t ↦ dist x (u t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hk : Tendsto (fun t ↦ t * (4 * (a - proxDrop 1 x (u 1)))) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [zero_mul] using h0.mul_const (4 * (a - proxDrop 1 x (u 1)))
    refine squeeze_zero' (.of_forall fun t ↦ sq_nonneg _) ?_ hk
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num)] with t ht
    have ht0 := ht.1
    have hp := (h 1 zero_lt_one).speed (h t ht.1) zero_lt_one
    have hb := mul_le_mul_of_nonneg_right ht.2 (sq_nonneg (dist x (u t)))

    have he := mul_div_cancel₀ (dist x (u t) ^ 2) (mul_ne_zero two_ne_zero ht0.ne')
    linear_combination 4*t * hp + 4*t * ha t ht.1 + 2 * hb - 2 * he
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Real.sqrt_sq dist_nonneg, dist_comm x] using hq.sqrt

lemma tendsto_of_finite (h : ∀ t, 0 < t → IsProxSupport f t x (u t))
    (hx : f x ≠ ⊤) : Tendsto u (𝓝[>] 0) (𝓝 x) := by
  obtain ⟨a, ha, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hx)
  exact tendsto_of_bound h (a := a) fun t ht ↦
    EReal.coe_le_coe_iff.mp (((h t ht).proxDrop_le ht.le).trans ha.le)

theorem tendsto_proxDrop (h : ∀ t, 0 < t → IsProxSupport f t x (u t))
    (hf : LowerSemicontinuous f) :
    Tendsto (fun t ↦ (proxDrop t x (u t) : EReal)) (𝓝[>] 0) (𝓝 (f x)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, hax⟩ := EReal.exists_between_coe_real hb
    obtain ⟨t, ht, hta⟩ : ∃ t, 0 < t ∧ a < proxDrop t x (u t) := by
      by_contra! hn
      apply hax.not_ge
      refine (hf.isClosed_preimage a).mem_of_tendsto (tendsto_of_bound h hn) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((h t ht).le_proxDrop (le_of_lt ht)).trans (EReal.coe_le_coe_iff.mpr (hn t ht))
    filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    exact ha.trans_le (EReal.coe_le_coe_iff.mpr
      (hta.le.trans ((h t ht).antitone (h s hs.1) hs.1 hs.2)))

  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact lt_of_le_of_lt ((h t ht).proxDrop_le (le_of_lt ht)) hb

theorem tendsto_of_dense [CAT0 X] {p : ℝ → X → X}
    (h : ∀ t, 0 < t → ∀ x, IsProxSupport f t x (p t x))
    (hd : Dense {x | f x ≠ ⊤}) (x : X) :
    Tendsto (fun t ↦ p t x) (𝓝[>] 0) (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x) _ he
  have ht := tendsto_of_finite (fun t ht ↦ h t ht y) hy
  filter_upwards [Metric.tendsto_nhds.mp ht _ he, self_mem_nhdsWithin] with t hty ht
  exact (dist_triangle _ (p t y) _).trans_lt
    ((add_le_add ((h t ht x).dist_le (h t ht y) ht) (dist_triangle _ y _)).trans_lt
      (by rw [dist_comm y]; linarith))

end IsProxSupport
end OAI.Geometry.Langlands
