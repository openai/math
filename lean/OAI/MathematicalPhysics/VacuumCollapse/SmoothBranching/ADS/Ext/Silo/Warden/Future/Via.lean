module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Future.Future

/-!
# Stability at price zero

Health is coercivity at price zero. The spatial lower bound against
all not-too-small covectors can be tested on covectors of exact price zero;
extend by homogeneity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Future

set_option autoImplicit false

noncomputable section

open ZoomCalc

open scoped Matrix
open OpticK (root)

variable [Zoom] {g g' : KMat 4 4} {p : KV 3}

lemma spatial_all (h : ∀ p, ExactPrice 0 p → 0 < C g p ∧ Low 0 (C g p)) (hp : p ≠ 0) :
    0 < C g p ∧ (Low 0 p →Low 0 (C g p)) := by
  obtain ⟨r, hr⟩ := exists_exact hp
  let q := (mon r)⁻¹ • p
  have hq : ExactPrice 0 q := by
    simpa only [neg_add_cancel] using ((ExactPrice.mon r).inv.smul hr)
  obtain ⟨pos, low⟩ := h q hq
  have hc : C g p = mon r ^ 2 * C g q := by
    rw [← C_smul, smul_inv_smul₀ (mon_pos r).ne']
  rw [hc]
  refine ⟨mul_pos (pow_pos (mon_pos _) _) pos, fun hl => ?_⟩
  have lm : Low 0 (mon r) := (ExactPrice.mon r).low.mono (hr.low_iff.mp hl)
  simpa using (lm.pow 2).mul low

lemma health (hs : g.IsSymm) (h : Price 0 g) (hi : Price 0 g⁻¹)
    (hd : g.det < 0 ∧ Low 0 g.det) (ht : A g < 0 ∧ Low 0 (A g))
    (hc : ∀ p, ExactPrice 0 p → 0 < C g p ∧ Low 0 (C g p)) : Healthy g :=
  ⟨hs, h, hi, hd.1, hd.2, ht.1, ht.2, fun _ hp => (spatial_all hc hp).1,
    fun _ hp => (spatial_all hc hp.ne_zero).2 hp⟩

lemma spatial_coercive (hp : Low 0 p) : 0 < p ⬝ᵥ p ∧ Low 0 (p ⬝ᵥ p) := by
  obtain ⟨i, hi⟩ : ∃ i, Low 0 (p i) := not_forall.mp (fun h => hp (high_pi_iff.mpr h))
  have hsq : p i * p i ≤ p ⬝ᵥ p :=
    Finset.single_le_sum (f := fun i => p i * p i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  refine ⟨(mul_self_pos.mpr hi.ne_zero).trans_le hsq, ?_⟩
  have low : Low 0 (p i * p i) := by simpa using hi.mul hi
  apply low.of_abs_le
  rw [abs_of_nonneg (mul_self_nonneg _)]
  exact hsq.trans (le_abs_self _)

public theorem wholesome {c : K} (hg : Wholesome c g) (hc : 0 < c) (hl : Low 0 c) : Healthy g := by
  have hi : Price 0 c⁻¹ := by simpa using hl.inv
  have neg {x : K} (hx : x ≤ -c) : x < 0 ∧ Low 0 x :=
    ⟨by linarith, hl.of_abs_le (by rw [abs_of_pos hc]; linarith [neg_le_abs x])⟩
  refine health hg.symm ?_ ?_ (neg hg.det) (neg hg.time) ?_
  · exact fun i j => hi.of_abs_le ((hg.size i j).trans (le_abs_self _))
  · exact fun i j => hi.of_abs_le ((hg.inv_size i j).trans (le_abs_self _))
  · intro p hp
    obtain ⟨pos, low⟩ := spatial_coercive hp.low
    refine ⟨(mul_pos hc pos).trans_le (hg.spatial p), ?_⟩
    have l := hl.mul low
    rw [zero_add] at l
    exact l.of_abs_le (by rw [abs_of_pos (mul_pos hc pos)]; exact (hg.spatial p).trans (le_abs_self _))

variable {r : ℝ}

lemma C_lip (hi : Price r (g'⁻¹ - g⁻¹)) (hp : Price 0 p) : Price r (C g' p - C g p) := by
  rw [C, C, quadForm, quadForm, ← dotProduct_sub, ← Matrix.sub_mulVec]
  exact quad_price hi hp

lemma via_neg {x y : K} (hx : x < 0) (hl : Low 0 x) (hy : High 0 (y - x)) : y < 0 ∧ Low 0 y := by
  have lt := hy.abs_lt hl
  rw [abs_of_neg hx, abs_lt] at lt
  exact ⟨by linarith, by simpa using hl.add hy⟩

lemma via_pos {x y : K} (hx : 0 < x) (hl : Low 0 x) (hy : High 0 (y - x)) : 0 < y ∧ Low 0 y := by
  have lt := hy.abs_lt hl
  rw [abs_of_pos hx, abs_lt] at lt
  exact ⟨by linarith, by simpa using hl.add hy⟩

public theorem via (h : Healthy g) (hs : g'.IsSymm)
    (pg : Price 0 g') (pi : Price 0 g'⁻¹)
    (hd : High 0 (g'.det - g.det)) (hi : High 0 (g'⁻¹ - g⁻¹)) : Healthy g' := by
  refine health hs pg pi (via_neg h.det_neg h.det_low hd)
    (via_neg h.time_neg h.time_low (hi.entry 0 0)) ?_
  intro p hp
  obtain ⟨_, lt, pr⟩ := hi
  exact via_pos (C_pos h hp.ne_zero) (C_exact h hp).low ((C_lip pr hp.price).high lt)

lemma sqrt_lip {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (low : Low 0 (K.sqrt x))
    (h : Price r (y - x)) : Price r (K.sqrt y - K.sqrt x) := by
  have hl : Low 0 (K.sqrt y + K.sqrt x) := by
    apply low.of_abs_le
    rw [abs_of_nonneg (K.sqrt_nonneg x)]
    exact (le_add_of_nonneg_left (K.sqrt_nonneg y)).trans (le_abs_self _)
  have eq : K.sqrt y - K.sqrt x = (y - x) / (K.sqrt y + K.sqrt x) := by
    rw [eq_div_iff hl.ne_zero]
    linear_combination K.sq_sqrt hy - K.sq_sqrt hx
  rw [eq]
  simpa only [sub_zero] using h.div hl

public theorem lip (h : Healthy g) (h' : Healthy g') (hp : ExactPrice 0 p)
    (hi : Price r (g'⁻¹ - g⁻¹)) : Price r (root g' p - root g p) := by
  have ha : Price r (A g' - A g) := hi.entry 0 0
  have hb : Price r (B g' p - B g p) := by
    simpa only [B, add_zero, Matrix.sub_mulVec, Pi.sub_apply] using
      (hi.mulVec (Price.zero.ktx hp.price)).apply 0
  have hc := C_lip hi hp.price
  have hd : Price r (D g' p - D g p) := by
    rw [show D g' p - D g p = (B g' p - B g p) * (B g' p + B g p)
      -(A g' - A g) * C g' p - (C g' p - C g p) * A g by unfold D; ring]
    rw [← add_zero r]
    exact ((hb.mul ((B_price h' hp).add (B_price h hp))).sub (ha.mul (C_exact h' hp).price)).sub
      (hc.mul (A_exact h).price)
  have hs := sqrt_lip (D_nonneg h) (D_nonneg h') (sqrt_exact h hp).low hd
  have hm := ha.mul (root_exact h hp).price
  rw [add_zero] at hm
  rw [show root g' p - root g p =
    ((B g' p - B g p) - (K.sqrt (D g' p) - K.sqrt (D g p)) - (A g' - A g) * root g p) / A g' by
      rw [eq_div_iff (A_neg h').ne]
      linear_combination root_A h' (p := p) - root_A h (p := p)]
  simpa only [sub_zero] using ((hb.sub hs).sub hm).div (A_exact h').low

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Future
