module

public import OAI.NumberTheory.Langlands.BTMetric
public import OAI.NumberTheory.Langlands.Poles

/-!
# Split rays from rectangle predicates in BT spaces

Suppose an endomorphism ring acts in window categories
(one window for each width) in such a way that image and kernel
subobjects give predicates in a BT space.
We give sufficient conditions on the predicates to obtain actual
`SplitRay`s. They hold typically because of complementarity and
compatibility with translating/subdividing windows.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]

namespace BTMetric
variable {x y z o : X} {t : ℝ}

/-- Distance estimate across two ordered points in a window. -/
lemma ordered_sq (h : x ≤ y) (k : y ≤ shift x t) : dist x y ^ 2 ≤ t * (rk y - rk x) := by
  have q := dist_sup_add_dist_inf x y (shift x t) y
  rw [sup_eq_right.mpr h, inf_eq_left.mpr h, sup_eq_left.mpr k, inf_eq_right.mpr k,
    dist_shift_right_sq, dist_shift_right_sq, dist_comm y, dist_self, dist_self] at q
  linarith only [q]

/-- A lower bound for pairings (written as distance upper bound)
if points share a lower or upper cut. -/
lemma lower_upper_sq (h : (z ≤ x ∧ z ≤ y) ∨ (x ≤ z ∧ y ≤ z)) :
    dist x y ^ 2 ≤ dist x z ^ 2 + dist y z ^ 2 := by
  rw [dist_sq, dist_sq, dist_sq]
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [sqGap_of_le hx, sqGap_of_le hy, add_zero, add_zero]
    exact add_le_add (sqGap_anti_right hy x) (sqGap_anti_right hx y)
  · rw [sqGap_of_le hx, sqGap_of_le hy, zero_add, zero_add, add_comm (sqGap z x)]
    exact add_le_add (sqGap_mono_left hx y) (sqGap_mono_left hy x)

/-- Maximal norm in this bound because there's a complement. -/
lemma comp_sq (h : x ⊓ y = o) (k : x ⊔ y = shift o t) :
    dist x o ^ 2 = t * (rk x - rk o) := by
  have ox : o ≤ x := h ▸ inf_le_left
  have oy : o ≤ y := h ▸ inf_le_right
  have xo : x ≤ shift o t := k ▸ le_sup_left
  have yo : y ≤ shift o t := k ▸ le_sup_right
  have q := lower_upper_sq (.inl ⟨ox, oy⟩)
  rw [← dist_sup_inf, k, h, dist_shift_left_sq, dist_self, dist_comm y] at q
  have e := rk_sup_add_rk_inf x y
  rw [k, h, rk_shift] at e
  refine le_antisymm ((dist_comm x o) ▸ ordered_sq ox xo) ?_
  linarith only [q, congrArg (t * ·) e, ordered_sq oy yo]

end BTMetric

variable [Zero X]
open BTMetric

/-- A rectangle predicate: cuts of width `t` at every `t ≥ 0`.
We require a complement within each interval; both cut and
complement have maximal squared distance at their rank. -/
structure IsBTBeam (x : ℝ → X) (w : ℝ) : Prop where
  rank {t} (ht : 0 ≤ t) : rk (x t) = rk (0 : X) + t * w
  span {t u} (ht : 0 ≤ t) (h : t ≤ u) :
    x t ≤ x u ∧ x u ≤ shift (x t) (u - t)
  complement {t} (ht : 0 ≤ t) : ∃ y, x t ⊓ y = 0 ∧ x t ⊔ y = shift 0 t

namespace IsBTBeam

variable {x y : ℝ → X} {w v : ℝ} (h : IsBTBeam x w)
variable {t u : ℝ}

include h

omit [MetricSpace X] [BTMetric X] in
lemma mem (ht : 0 ≤ t) : x t ∈ Set.Icc 0 (shift 0 t) := by
  obtain ⟨_, h₁, h₂⟩ := h.complement ht
  exact ⟨h₁ ▸ inf_le_left, h₂ ▸ le_sup_left⟩

lemma norm (ht : 0 ≤ t) : dist (x t) 0 ^ 2 = t ^ 2 * w := by
  obtain ⟨_, h₁, h₂⟩ := h.complement ht
  rw [comp_sq h₁ h₂, h.rank ht]; ring

lemma neg_norm (ht : 0 ≤ t) : dist (shift (x t) (-t)) 0 ^ 2 = t ^ 2 * (BT.mass X - w) := by
  rw [dist_shift_left_sq, h.norm ht, h.rank ht]; ring

lemma speed (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (x t) (x u) ^ 2 = (t - u) ^ 2 * w := by
  wlog k : t ≤ u generalizing t u
  · rw [dist_comm, sub_sq_comm t u]; exact this hu ht (le_of_not_ge k)
  obtain ⟨a, b⟩ := h.span ht k
  have q := ordered_sq a b
  rw [h.rank ht, h.rank hu] at q
  refine le_antisymm (q.trans_eq (by ring)) ?_
  have norm1 : dist (x 1) 0 ^ 2 = w := by simpa using h.norm zero_le_one
  have norm {r} (hr : 0 ≤ r) : dist (x r) 0 = r * dist (x 1) 0 :=
    (sq_eq_sq₀ dist_nonneg (mul_nonneg hr dist_nonneg)).mp
      (by rw [h.norm hr, mul_pow, norm1])
  rw [sub_sq_comm t u, ← norm1, ← mul_pow, sub_mul, ← norm hu, ← norm ht, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by rw [dist_comm (x t) (x u)]; exact abs_dist_sub_le ..) _

lemma neg_speed (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (shift (x t) (-t)) (shift (x u) (-u)) ^ 2 = (t - u) ^ 2 * (BT.mass X - w) := by
  rw [dist_shift_left_sq, dist_shift_right_sq, h.speed ht hu,
    rk_shift, h.rank ht, h.rank hu]
  ring

lemma dist_le (k : IsBTBeam y v) (ht : 0 ≤ t) (hxy : x t ≤ y t) :
    dist (x t) (y t) ^ 2 ≤ t ^ 2 * (v - w) := by
  have q := ordered_sq hxy ((k.mem ht).2.trans (shift_mono (h.mem ht).1 le_rfl))
  rw [h.rank ht, k.rank ht] at q
  exact q.trans_eq (by ring)

lemma cross_pair (k : IsBTBeam y v) (ht : 0 ≤ t) (hxy : x t ≤ y t) :
    0 ≤ pairing (x t) (shift (y t) (-t)) := by
  rw [pairing, h.norm ht, k.neg_norm ht, dist_shift_right_sq, h.rank ht, k.rank ht]
  linarith only [h.dist_le k ht hxy]

lemma dual_pair (k : IsBTBeam y v) (ht : 0 ≤ t)
    (h₁ : x t ⊓ y t = 0) (h₂ : x t ⊔ y t = shift 0 t) :
    t ^ 2 * w + t ^ 2 * (BT.mass X - v) +
      2 * pairing (x t) (shift (y t) (-t)) = 0 := by
  rw [pairing, h.norm ht, k.neg_norm ht, dist_shift_right_sq, h.rank ht, k.rank ht,
    ← dist_sup_inf, h₁, h₂, dist_shift_left_sq, dist_self]
  ring

variable {z : ℝ → X} {c : ℝ}

lemma pos_le_pair (k : IsBTBeam y v) (l : IsBTBeam z c) (ht : 0 ≤ t)
    (hx : z t ≤ x t) (hy : z t ≤ y t) :
    t ^ 2 * c ≤ pairing (x t) (y t) := by
  have q := lower_upper_sq (.inl ⟨hx, hy⟩)
  rw [dist_comm (x t) (z t), dist_comm (y t) (z t)] at q
  rw [pairing, h.norm ht, k.norm ht]
  linarith only [q, l.dist_le h ht hx, l.dist_le k ht hy]

lemma neg_le_pair (k : IsBTBeam y v) (l : IsBTBeam z c) (ht : 0 ≤ t)
    (hx : x t ≤ z t) (hy : y t ≤ z t) :
    t ^ 2 * (BT.mass X - c) ≤ pairing (shift (x t) (-t)) (shift (y t) (-t)) := by
  have q := lower_upper_sq (.inr ⟨hx, hy⟩)
  rw [pairing, h.neg_norm ht, k.neg_norm ht, dist_shift_shift]
  linarith only [q, h.dist_le l ht hx, k.dist_le l ht hy]

end IsBTBeam

namespace SplitRay
variable {R : Type*}

/-- Positive = image, negative = shifted kernel. -/
def beams (i k : R → ℝ → X) (w : R → ℝ) : SplitRay R X where
  pt
    | .pos => i
    | .neg => fun f t => shift (k f t) (-t)
  weight := w

variable [NonUnitalRing R]

lemma beams_valid {i k : R → ℝ → X} {w : R → ℝ}
    (images : ∀ {f}, VReg f → IsBTBeam (i f) (w f))
    (kernels : ∀ {f}, VReg f → IsBTBeam (k f) (BT.mass X - w f))
    (add : ∀ {p q}, IsIdempotentElem p → IsIdempotentElem q →
      p * q = 0 → q * p = 0 → w (p + q) = w p + w q)
    (dual : ∀ {f g t}, f * g * f = f → g * f * g = g → 0 ≤ t →
      i f t ⊓ k g t = 0 ∧ i f t ⊔ k g t = shift 0 t)
    (cross : ∀ {f g t}, g * f = 0 → 0 ≤ t → i f t ≤ k g t)
    (image : ∀ {f g t}, (∃ a, g * a = f) → 0 ≤ t → i f t ≤ i g t)
    (kernel : ∀ {f g t}, (∃ a, a * g = f) → 0 ≤ t → k g t ≤ k f t) :
    (beams i k w).Valid where
  speed a {_} hf _ _ ht hu := by
    cases a
    · exact (images hf).speed ht hu
    · simpa only [beams, sub_sub_cancel] using (kernels hf).neg_speed ht hu
  slice ht := {
    norm a {_} hf := by
      cases a
      · exact (images hf).norm ht
      · simpa only [beams, slice, sub_sub_cancel] using (kernels hf).neg_norm ht
    rk_add hp hq pq qp := by simp only [slice, beams, add hp hq pq qp, mul_add]
    dual_pair h h' := by
      obtain ⟨u, v⟩ := dual h h' ht
      simpa only [beams, slice, sub_sub_cancel] using
        (images ⟨_, h⟩).dual_pair (kernels ⟨_, h'⟩) ht u v
    disj_pair hf hg h := (images hf).cross_pair (kernels hg) ht (cross h ht)
    pos_le_pair hf hg hc pf pg :=
      (images hf).pos_le_pair (images hg) (images hc) ht (image pf ht) (image pg ht)
    neg_le_pair hf hg hc pf pg := by
      simpa only [beams, slice, sub_sub_cancel] using
        (kernels hf).neg_le_pair (kernels hg) (kernels hc) ht (kernel pf ht) (kernel pg ht)
  }

end SplitRay

private lemma rate_force {a b c A B t v : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hv : 0 ≤ v) (x : a ^ 2 ≤ t * A) (y : b ^ 2 ≤ v * B)
    (z : c ^ 2 = (t + v) * (A + B)) (hc : 0 ≤ c) (h : c ≤ a + b) :
    v * A = t * B := by
  have k : v * A + t * B ≤ 2 * a * b := by
    linarith only [pow_le_pow_left₀ hc h 2, x, y, z]
  apply sub_eq_zero.mp
  rw [← sq_eq_zero_iff]
  refine le_antisymm ?_ (sq_nonneg _)
  linarith only [pow_le_pow_left₀ (by positivity) k 2,
    mul_le_mul x y (sq_nonneg _) (mul_nonneg ht hA)]

/-- The beam's linear rank needn't be assumed. Saturation of the ordered
square bound at `u` forces linear growth on the portion `[0,u]`. -/
lemma IsBTBeam.of_span_complement (x : ℝ → X) (w : ℝ)
    (hw : rk (x 1) = rk (0 : X) + w)
    (hs : ∀ {t u}, 0 ≤ t → t ≤ u → x t ≤ x u ∧ x u ≤ shift (x t) (u - t))
    (hc : ∀ {t}, 0 ≤ t → ∃ y, x t ⊓ y = 0 ∧ x t ⊔ y = shift 0 t) :
    IsBTBeam x w := by
  have rate {t u} (ht : 0 ≤ t) (h : t ≤ u) :
      u * (rk (x t) - rk (0 : X)) = t * (rk (x u) - rk (0 : X)) := by
    obtain ⟨h₁, h₂⟩ := hs ht h
    obtain ⟨_, k, l⟩ := hc ht
    obtain ⟨_, q, r⟩ := hc (ht.trans h)
    have hx : 0 ≤ x t := k ▸ inf_le_left
    have hy : x t ≤ shift 0 t := l ▸ le_sup_left
    have e := rate_force (sub_nonneg.mpr (rk_mono hx)) (sub_nonneg.mpr (rk_mono h₁))
      ht (sub_nonneg.mpr h) (ordered_sq hx hy) (ordered_sq h₁ h₂)
      (by rw [dist_comm, comp_sq q r]; ring) dist_nonneg (dist_triangle 0 (x t) (x u))
    linarith only [e]
  refine ⟨fun {t} ht => ?_, hs, hc⟩
  rcases le_total t 1 with k | k
  · have := rate ht k; rw [hw] at this; linarith
  · have := rate zero_le_one k; rw [hw] at this; linarith

end OAI.NumberTheory.Langlands
