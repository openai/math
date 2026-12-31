module

public import OAI.NumberTheory.Langlands.Degree.CompatEnergy
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Degree.LovaszUSC

/-!
# Symmetry of compatibility

We give an energy increment criterion and use it to transpose compatibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

open _root_.Filter Topology
open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {D E : Degree L} {c : ℝ} (hd : D.hn.L2) (he : E.hn.L2)
include hd he

theorem energy_add_smul_lower (h : (c : EReal) ≤ E.lovasz D.hn2) (t : ℝ≥0) :
    D.energy.toReal + 2 * t * c ≤ (D + t • E).energy.toReal := by
  have hte := E.hn_l2_smul he t
  have le :=
    (add_le_add (le_refl (D.lovasz D.hn2))
      (mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr t.coe_nonneg)))
  rw [← lovasz_smul, ← D.lovasz_add_l2 hd hte, D.lovasz_hn2 hd,
    ← EReal.coe_mul, ← EReal.coe_add] at le
  have le := EReal.coe_le_coe_iff.mp (le.trans
    ((D + t • E).lovasz_quadratic_gap (D.hn_l2_add hd hte) _))
  rw [D.energy_toReal_dist hd]
  linarith [sq_nonneg (dist (D + t • E).hn2 D.hn2)]

private theorem hn_slope_upper {t : ℝ≥0}
    (h : D.energy.toReal + 2 * t * c ≤ (D + t • E).energy.toReal)
    {b : ℝ} (hb : E.lovasz (D + t • E).hn2 ≤ (b : EReal)) :
    dist (D + t • E).hn2 D.hn2 ^ 2 ≤ 2 * t * (b - c) := by
  have hte := E.hn_l2_smul he t
  have hsum := D.hn_l2_add hd hte
  have le := add_le_add (D.lovasz_quadratic_gap hd (D + t • E).hn2)
    (mul_le_mul_of_nonneg_left hb (EReal.coe_nonneg.mpr t.coe_nonneg))
  rw [← lovasz_smul, ← D.lovasz_add_l2 hd hte, lovasz_hn2 _ hsum,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at le
  rw [energy_toReal_dist _ hsum] at h
  rw [dist_comm]
  linarith

theorem le_lovasz_hn2_add_smul {t : ℝ≥0} (ht : 0 < t)
    (h : D.energy.toReal + 2 * t * c ≤ (D + t • E).energy.toReal) :
    (c : EReal) ≤ E.lovasz (D + t • E).hn2 := by
  by_contra! h'
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h'
  exact (sq_nonneg _).not_gt ((hn_slope_upper hd he h hb.le).trans_lt
    (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (EReal.coe_lt_coe_iff.mp hb'))))

omit hd in
private theorem crude_upper (X Y : Score2 L) :
    E.lovasz Y ≤ ↑(E.energy.toReal / 2 + dist X 0 ^ 2 + dist Y X ^ 2 : ℝ) := by
  refine (E.lovasz_quadratic_gap he Y).trans (EReal.coe_le_coe_iff.mpr ?_)
  have h := sq_le_sq' (show - (dist Y X + dist X 0) ≤ dist Y 0 by
    exact (neg_nonpos.mpr (by positivity)).trans dist_nonneg) (dist_triangle Y X 0)
  linarith [sq_nonneg (dist Y X - dist X 0), sq_nonneg (dist E.hn2 Y)]

omit hd he in
private theorem close_slope {x y : ℝ} {t : ℝ≥0} (ht : (t : ℝ) ≤ 1 / 4)
    (h : x^2 ≤ 2 * t * (y + x^2 - c)) :
    x^2 ≤ 4 * t * (y - c) := by
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg x)]

theorem tendsto_hn2_add_smul
    (h : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0,
      D.energy.toReal + 2 * t * c ≤ (D + t • E).energy.toReal) :
    Tendsto (fun t : ℝ≥0 => (D + t • E).hn2) (𝓝[>] 0) (𝓝 D.hn2) := by
  let B := E.energy.toReal / 2 + dist D.hn2 0 ^ 2 - c
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have lim : Tendsto (fun t : ℝ≥0 => √(4 * t * B)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((ht.const_mul 4).mul_const B).sqrt)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [h, ht.eventually (gt_mem_nhds (show 0 < (1 : ℝ)/4 by norm_num))] with t h ht
  exact Real.le_sqrt_of_sq_le (close_slope ht.le (hn_slope_upper hd he h (crude_upper he ..)))

theorem le_lovasz_of_energy
    (h : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0,
      D.energy.toReal + 2 * t * c ≤ (D + t • E).energy.toReal) :
    ↑c ≤ E.lovasz D.hn2 := by
  apply ((E.upperSemicontinuous_lovasz he).isClosed_preimage c).mem_of_tendsto
    (tendsto_hn2_add_smul hd he h)
  filter_upwards [self_mem_nhdsWithin, h] with _ ht he'
  exact le_lovasz_hn2_add_smul hd he ht he'

theorem lovasz_prox_of_energy (X : Score2 L)
    (h : ∀ b : ℝ, ↑b ≤ E.lovasz X → ∀ᶠ t : ℝ≥0 in 𝓝[>] 0,
      (D + X.degree).energy.toReal + 2 * t * (b + c) ≤
        (D + X.degree + t • E).energy.toReal) :
    E.lovasz X + ↑c ≤ E.lovasz (D.prox X) := by
  by_cases hx : E.lovasz X = ⊥
  · rw [hx]; simp
  have eq := EReal.coe_toReal (E.admissible_of_l2 he X.l2).lovasz_ne_top hx
  rw [← eq, ← EReal.coe_add]
  exact le_lovasz_of_energy (D.tilt_l2 hd _) he (h _ eq.le)

theorem Compat.symm (h : D.Compat E c) : E.Compat D c := by
  intro X
  refine lovasz_prox_of_energy he hd X fun b hb => .of_forall fun t => ?_
  have h' := ((h.add_right (D.compat_pairing hd X hb) he
    (pairing_degree_l2 X)).smul_left hd t).energy_add (D.hn_l2_smul hd t) (E.tilt_l2 he X)
  rw [add_comm (_ + _) (t • D)]
  have hn : 0 ≤ (t • D).energy.toReal := ENNReal.toReal_nonneg
  linarith

theorem Compat.add_left {F : Degree L} {c' : ℝ} (hf : F.hn.L2)
    (h : D.Compat E c) (h' : F.Compat E c') :
    (D + F).Compat E (c + c') :=
  ((h.symm hd he).add_right (h'.symm hf he) hd hf).symm he (D.hn_l2_add hd hf)

omit he in
theorem lovasz_prox_lower (X : Score2 L) :
    D.lovasz X + ↑(dist (D.prox X) X ^ 2 : ℝ) ≤ D.lovasz (D.prox X) := by
  rw [D.lovasz_prox hd]
  have h := D.prox_ineq hd X X
  rw [pairing_self, ← EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _)), ← EReal.coe_sub] at h
  refine (add_le_add h le_rfl).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, dist_sq_eq (D.prox X) X, pairing_comm X]
  exact le_of_eq (by ring)

omit he in
theorem compat_self : D.Compat D D.energy.toReal := by
  intro X
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (D.energy_le_dist_sq_prox hd X)
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr h)).trans (lovasz_prox_lower hd X)

omit hd he in
theorem hn2_pairing_degree (X : Score2 L) : X.degree.hn2 = X := by
  apply Score2.toScore_injective
  rw [hn2_eq _ (pairing_degree_l2 X), Score.hn_degree X.l2.l1]

omit he in
theorem tendsto_prox_smul {X : Score2 L} (hx : D.lovasz X ≠ ⊥) :
    Tendsto (fun t : ℝ≥0 => (t • D).prox X) (𝓝[>] 0) (𝓝 X) := by
  simp_rw [prox, add_comm (_ • D)]
  conv_rhs => rw [← hn2_pairing_degree X]
  have hc : ↑(D.lovasz X).toReal ≤ D.lovasz X.degree.hn2 := by
    rw [hn2_pairing_degree, EReal.coe_toReal (D.admissible_of_l2 hd X.l2).lovasz_ne_top hx]
  exact tendsto_hn2_add_smul (pairing_degree_l2 X) hd
    (.of_forall <| energy_add_smul_lower (pairing_degree_l2 X) hd hc)

omit he in
theorem lovasz_le_prox_smul (X : Score2 L) {t : ℝ≥0} (ht : 0 < t) :
    D.lovasz X ≤ D.lovasz ((t • D).prox X) := by
  by_contra! h
  obtain ⟨b, hb, hx⟩ := EReal.exists_between_coe_real h
  rw [prox, add_comm] at hb
  have h0 := pairing_degree_l2 X
  rw [← hn2_pairing_degree X] at hx
  exact hb.not_ge (le_lovasz_hn2_add_smul h0 hd ht (energy_add_smul_lower h0 hd hx.le t))

theorem compat_of_prox_smul
    (h : ∀ (X : Score2 L) (t : ℝ≥0), 0 < t →
      let Y := (t • E).prox X
      E.lovasz Y + ↑c ≤ E.lovasz (D.prox Y)) :
    D.Compat E c := by
  intro X
  by_cases hx : E.lovasz X = ⊥
  · simp [hx]
  apply ((E.upperSemicontinuous_lovasz he).isClosed_preimage
    (E.lovasz X + ↑c)).mem_of_tendsto
    (((D.continuous_prox hd).tendsto X).comp (tendsto_prox_smul he hx))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (add_le_add (lovasz_le_prox_smul he X ht) le_rfl).trans (h X t ht)

end OAI.NumberTheory.Langlands.Degree
