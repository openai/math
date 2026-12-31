module

public import OAI.NumberTheory.Langlands.BTMetric
public import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Ordered ray criterion

Suppose a linearly bounded path `f` in a complete BT space is radially
ordered:
`f s ≤ interp o (f t) (s/t)` for `0 < s ≤ t`
(or the reverse throughout). Then it is sublinearly tracked by a Tits
direction.

Indeed there is a signed squared-energy potential based at `o` — upward
minus downward energy. It's homogeneous of degree two along segments
from `o`, and monotone with gain controlling squared distance along order.
Thus the normalized potential converges and the rescaled distance discrepancy
vanishes.
-/

namespace OAI.NumberTheory.Langlands.BT

open _root_.Filter Topology
variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
  [CompleteSpace X] [CAT0 X] (o : X)

private noncomputable def signed (x : X) : ℝ := sqGap x o - sqGap o x

omit [CompleteSpace X] [CAT0 X] in
private theorem abs_signed_le (x : X) : |signed o x| ≤ dist x o ^ 2 := by
  rw [signed, BTMetric.dist_sq, abs_le]
  constructor <;> linarith [sqGap_nonneg x o, sqGap_nonneg o x]

private theorem signed_gain {x y : X} (h : x ≤ y) :
    dist x y ^ 2 ≤ 2 * (signed o y - signed o x) := by
  have := BTMetric.rankCC X
  let m := interp x y (1/2)
  have hlo : x ≤ m := by simpa [m] using interp_mono (le_refl x) h (1/2)
  have hhi : m ≤ y := by simpa [m] using interp_mono h (le_refl y) (1/2)
  have hv := dist_interp_sq_le x y o (t := 1/2) (by norm_num) (by norm_num)
  rw [BTMetric.dist_sq, BTMetric.dist_sq x o, BTMetric.dist_sq y o] at hv
  unfold signed
  linarith [sqGap_mono_left hlo o, sqGap_anti_right hhi o]

private theorem signed_interp (x : X) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    signed o (interp o x r) = r ^ 2 * signed o x := by
  have := BTMetric.rankCC X
  have h₁ : sqGap (interp o x r) o ≤ r ^ 2 * sqGap x o := by
    refine (sqGap_mono_left
      (interp_mono (le_refl o) (show x ≤ x ⊔ o from le_sup_left) r) o).trans ?_
    refine (sqGap_le_d₂_sq ..).trans_eq ?_
    rw [← dist_eq_d₂, dist_interp_left _ _ hr hr', mul_pow, dist_comm, dist_eq_d₂, d₂_sup_sq]
  have h₂ : sqGap o (interp o x r) ≤ r ^ 2 * sqGap o x := by
    refine (sqGap_anti_right
      (interp_mono (le_refl o) (show x ⊓ o ≤ x from inf_le_left) r) o).trans ?_
    refine (sqGap_le_d₂_sq ..).trans_eq ?_
    rw [← dist_eq_d₂, dist_comm, dist_interp_left _ _ hr hr', mul_pow,
      dist_comm, dist_eq_d₂, d₂_inf_sq]
  have h := BTMetric.dist_sq (interp o x r) o
  rw [dist_interp_left _ _ hr hr', mul_pow, BTMetric.dist_sq] at h
  unfold signed
  linarith

omit [Lattice X] [Ranked X] [BT X] [BTMetric X] [CAT0 X] [CompleteSpace X] in
private theorem of_potential (f : ℝ → X) (C : ℝ) (hC : ∀ s, 0 < s → dist (f s) o ≤ s * C)
    (E : X → ℝ)
    (hle : ∀ x, E x ≤ dist x o ^ 2)
    (hom : ∀ x r, 0 ≤ r → r ≤ 1 → E (interp o x r) = r ^ 2 * E x)
    (h : ∀ s t, 0 < s → s ≤ t →
      dist (f s) (interp o (f t) (s/t)) ^ 2 ≤ 2 * (E (interp o (f t) (s/t)) - E (f s))) :
    RayCoherent o f := by
  let p (s : ℝ) := E (f s) / s ^ 2
  have h' (s t : ℝ) (hs : 0 < s) (ht : s ≤ t) :
      (dist (f s) (interp o (f t) (s/t)) / s) ^ 2 ≤ 2 * (p t - p s) := by
    have k := hs.trans_le ht
    rw [div_pow]
    refine (div_le_div_of_nonneg_right (h s t hs ht) (sq_nonneg s)).trans_eq ?_
    rw [hom _ _ (by positivity) ((div_le_one k).mpr ht)]
    dsimp [p]
    field_simp
  have bd : BddAbove (p '' Set.Ioi 0) := by
    use C ^ 2
    rintro _ ⟨s, (hs : 0 < s), rfl⟩
    apply (div_le_iff₀' (by positivity : 0 < s ^ 2)).mpr
    rw [← mul_pow]
    exact (hle _).trans (pow_le_pow_left₀ dist_nonneg (hC s hs) _)
  intro ε hε
  obtain ⟨_, ⟨a, ha, rfl⟩, hap⟩ := exists_lt_of_lt_csSup
    ((Set.nonempty_Ioi : (Set.Ioi (0 : ℝ)).Nonempty).image p)
    (sub_lt_self _ (by positivity : 0 < ε^2/2))
  change 0 < a at ha
  filter_upwards [eventually_ge_atTop a] with s hs t ht
  have k := ha.trans_le hs
  apply (div_le_iff₀' k).mp
  refine (sq_le_sq₀ (div_nonneg dist_nonneg k.le) hε.le).mp ((h' s t k ht).trans ?_)
  linarith [(sq_nonneg _).trans (h' a s ha hs),
    le_csSup bd (Set.mem_image_of_mem p (Set.mem_Ioi.mpr (k.trans_le ht)))]

public theorem tracked_of_lower (f : ℝ → X) (C : ℝ)
    (hC : ∀ s, 0 < s → dist (f s) o ≤ s * C)
    (h : ∀ s t, 0 < s → s ≤ t → f s ≤ interp o (f t) (s/t)) :
    ∃ ξ, Tits.Tracks ξ f :=
  (of_potential o f C hC (signed o)
    (fun x => (le_abs_self _).trans (abs_signed_le o x))
    (fun x _ => signed_interp o x)
    (fun _ _ hs ht => signed_gain o (h _ _ hs ht))).tracked

public theorem tracked_of_upper (f : ℝ → X) (C : ℝ)
    (hC : ∀ s, 0 < s → dist (f s) o ≤ s * C)
    (h : ∀ s t, 0 < s → s ≤ t → interp o (f t) (s/t) ≤ f s) :
    ∃ ξ, Tits.Tracks ξ f := by
  apply RayCoherent.tracked (o := o)
  apply of_potential o f C hC (fun x => - signed o x)
  · exact fun x => (neg_le_abs _).trans (abs_signed_le o x)
  · intro x r hr hr'; rw [signed_interp o x hr hr', mul_neg]
  · intro s t hs ht; rw [dist_comm, neg_sub_neg]; exact signed_gain o (h _ _ hs ht)

end OAI.NumberTheory.Langlands.BT
