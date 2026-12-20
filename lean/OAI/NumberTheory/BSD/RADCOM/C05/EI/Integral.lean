module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Routing

/-!
Integral and indicator criteria for EI, with or without closedness.

* `IndicatorBound.ei`: immediate from `EGrowth.dense_indicator`.
* `IntegralBound.ei`: single-block case with κ=1. Suppose the optimizer
  inequality at integral probes with balanced (rank-one) indicator
  coefficients with integral offset. This is exactly the formula in
  `IntegralBound` by expanding payments (`paid`). At fixed first probe,
  extend to real second probe and real offset by homogeneity and continuity.
  This gives the optimizer inequality at arbitrary indicator coefficients
  by optimizer support. Thus the criterion of `EGrowth.dense_indicator`
  applies, since scaled-down integral first probes are dense.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy Filter Topology

variable {B : Blocks} {v : Dims B} {L : Type*} [RankLat L]
variable {d : Deg L (Form v)} {e : Euler v}

theorem IndicatorBound.ei (h : d.IndicatorBound e) (hd : d.EGrowth) (he : e.IsSymm) : d.EI e :=
  hd.dense_indicator he fun _ _ => subset_closure (fun q {_} _ {_} hA _ _ _ c => h hA _ q c)

variable {J : Type*} [Fintype J] {f : J → F L} {u : F L}

theorem adjust_le_mono_right (hd : d.EGrowth) (hf : ∀ j, d.Adm (f j))
    {a z : Side v J} {Y : Form v} {b b' : J → ℝ} {k : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ b') (hu : d.Adm u) (ho : (d.side f a).IsOpt u)
    (h : d.adjust e f a (Y,b) z k ≤ (d.side f (Y,b)).fd u) :
    d.adjust e f a (Y,b') z k ≤ (d.side f (Y,b')).fd u := by
  have h0 : ∀ j, (d.side f a).fd (f j) ≤ pair (f j) u := by
    intro j
    have fin := hd.side f ha
    rw [pair_comm, ← fin.opt_eq ho]
    exact fin.support ((hf j).side _ _)
  have h1 : (∑ j, b' j * (d.side f a).fd (f j)) - ∑ j, b j * (d.side f a).fd (f j) ≤
      (∑ j, pair (f j) u * b' j) - ∑ j, pair (f j) u * b j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => by
      rw [← sub_mul, ← mul_sub, mul_comm]
      exact mul_le_mul_of_nonneg_right (h0 j) (sub_nonneg.mpr (hb j))
  rw [adjust, cross_fd_right _ _ _ _ _ hf, hu.fd_side] at h ⊢
  dsimp only at h ⊢
  linarith only [h, h1]

private theorem isOpt_scale {g : Deg L ℝ} (hg : g.EFin) (h : g.IsOpt u)
    {t : ℝ} (ht : 0 ≤ t) : (t • g).IsOpt (dil t u) := by
  refine (hg.smul ht).isOpt_of_le ((hg.adm_dil h.adm t).smul _) ?_
  rw [hg.s_smul ht, ← h.obj_eq]
  rw [obj, obj, fd_smul, hg.fd_dil ht, size_dil ht, smul_eq_mul, smul_eq_mul]
  exact le_of_eq (by ring)

theorem ProbeAt.smul (hd : d.EGrowth) (he : e.IsSymm) {p q : Probe v}
    (h : d.ProbeAt e f p q) {t : ℝ} (ht : 0 < t) :
    d.ProbeAt e f (t • p) q := by
  intro a b z c
  let a' := (t⁻¹)^2 • a
  let z' := t⁻¹ • z
  have c' : Coeff a' b z' := by
    simpa only [Real.sqrt_sq (inv_nonneg.mpr ht.le)] using
      (c.symm.scale_right (sq_nonneg t⁻¹)).symm
  obtain ⟨u,hu,ho,hle⟩ := h c'
  have ha : a = t^2 • a' := by
    simp only [a', inv_pow, smul_inv_smul₀ (pow_ne_zero 2 ht.ne')]
  have hz : z = t • z' := (smul_inv_smul₀ ht.ne' _).symm
  rw [ha, hz, Probe.sq_smul, Probe.smul_xy, Probe.smul_k, ← Prod.smul_mk, ← Prod.smul_mk]
  refine ⟨_, hd.adm_dil hu (t^2), ?_, ?_⟩
  · rw [side_smul]
    exact isOpt_scale (hd.side f (a := (p.sq,a')) ⟨p.sq_nonneg, c'.left⟩) ho (sq_nonneg _)
  · have heq := d.adjust_scale_right e f (q.sq,b) (p.sq,a') (p.xy q,z') (p.k q) (sq_nonneg t)
    rw [Real.sqrt_sq ht.le] at heq
    rw [adjust_comm _ _ _ _ _ _ he, heq, adjust_comm _ _ _ _ _ _ he,
      (hd.side f (show 0 ≤ (q.sq,b) from ⟨q.sq_nonneg,c.right⟩)).fd_dil (sq_nonneg t),
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

namespace IntegralBound

/-- Rank-one backward coefficient and cross coefficient with offset r. -/
private def back (a r : J → ℝ) : J → ℝ := fun j => a j * r j ^ 2

private def mix (a r : J → ℝ) : J → ℝ := fun j => -(a j * r j)

omit [Fintype J] in
private theorem exists_mix {a b z : J → ℝ} (c : Coeff a b z) :
    ∃ r, mix a r = z ∧ back a r ≤ b := by
  have aux j : ∃ r : ℝ, -(a j * r) = z j ∧ a j * r ^ 2 ≤ b j := by
    have haz : 0 ≤ a j := c.left j
    have hbz : 0 ≤ b j := c.right j
    have h := c.sq j
    rcases haz.eq_or_lt with ha|ha
    · rw [← ha, zero_mul] at h
      have hz : z j = 0 := sq_eq_zero_iff.mp (h.antisymm (sq_nonneg _))
      exact ⟨0, by simp [hz], by simpa⟩
    · let r := -(z j) / a j
      have he : -(a j * r) = z j := by unfold r; field_simp
      rw [← he, neg_sq, mul_pow, pow_two (a j), mul_assoc] at h
      exact ⟨r, he, le_of_mul_le_mul_left h ha⟩
  choose r he hle using aux
  exact ⟨r, funext he, hle⟩

private theorem offset_eq (a r : J → ℝ) (g : J → J → ℝ) (hg : ∀ i j, g i j = g j i) :
    (∑ i, ∑ j, a i * back a r j * g i j) -
      (∑ i, ∑ j, mix a r i * mix a r j * g i j) =
    (∑ i, ∑ j, a i * a j * (r i - r j)^2 * g i j) / 2 := by
  let m := fun i j => a i * back a r j * g i j - mix a r i * mix a r j * g i j
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  change (∑ i, ∑ j, m i j) = _
  rw [eq_div_iff (by norm_num), mul_two]
  conv => lhs; rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold m mix back
  rw [hg j i]
  ring

variable {i : B}

private theorem paid (e : Euler v) (g : J → J → ℝ) (hg : ∀ i j, g i j = g j i)
    (m : J → Form v) (x y : v i → ℝ) (a r : J → ℝ) :
    let X := Form.sq v i x
    let Y := Form.sq v i y
    let Z := Form.xy v i x y
    let z := (Z,mix a r)
    payment e m g (X,a) (Y,back a r) - payment 0 m g z z =
      e X Y + (∑ j, a j * (Form.sq v i (y + r j • x)).dot (m j)) +
        (∑ j, ∑ k, a j * a k * (r j - r k)^2 * g j k) / 2 := by
  dsimp only [payment_apply]
  have h j : a j * (Form.sq v i (y + r j • x)).dot (m j) =
      a j * (Form.sq v i y).dot (m j) + back a r j * (Form.sq v i x).dot (m j) -
        2 * (mix a r j * (Form.xy v i x y).dot (m j)) := by
    rw [Form.sq_add_smul, Form.xy_comm i y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      back, mix]
    ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← offset_eq _ _ _ hg]
  rw [show ∀ X Y, (0 : Euler v) X Y = 0 from fun _ _ => rfl]
  ring

private def castZ {S : Type*} (r : S → ℤ) : S → ℝ := fun j => r j

private def grid {S : Type*} (x : S → ℝ) (t : ℝ) : S → ℝ :=
  t⁻¹ • castZ (fun j => ⌊t * x j⌋)

private theorem tendsto_grid {S : Type*} (x : S → ℝ) : Tendsto (grid x) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  have hlo : Tendsto (fun t : ℝ => x j - t⁻¹) atTop (𝓝 (x j)) := by
    simpa using (tendsto_const_nhds (x := x j)).sub tendsto_inv_atTop_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change x j - t⁻¹ ≤ t⁻¹ * ⌊t * x j⌋
    rw [le_inv_mul_iff₀ ht, mul_sub, mul_inv_cancel₀ ht.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change t⁻¹ * ⌊t * x j⌋ ≤ x j
    exact (inv_mul_le_iff₀ ht).mpr (Int.floor_le _)

variable {a : J → ℝ} {x : v i → ℝ}

private def Bound (d : Deg L (Form v)) (e : Euler v) (f : J → F L) (u : F L)
    (x : v i → ℝ) (a : J → ℝ) (y : v i → ℝ) (r : J → ℝ) : Prop :=
  d.adjust e f (Form.sq v i x,a) (Form.sq v i y,back a r) (Form.xy v i x y,mix a r) 1 ≤
    (d.side f (Form.sq v i y,back a r)).fd u

private theorem Bound.smul {y : v i → ℝ} {r : J → ℝ} (h : Bound d e f u x a y r)
    {t : ℝ} (ht : 0 ≤ t) : Bound d e f u x a (t • y) (t • r) := by
  have hb : back a (t • r) = t^2 • back a r := by
    ext; simp only [back, Pi.smul_apply, smul_eq_mul]; ring
  have hm : mix a (t • r) = t • mix a r := by
    ext; simp only [mix, Pi.smul_apply, smul_eq_mul]; ring
  have heq := d.adjust_scale_right e f (Form.sq v i x,a) (Form.sq v i y,back a r)
    (Form.xy v i x y,mix a r) 1 (sq_nonneg t)
  rw [Real.sqrt_sq ht] at heq
  rw [Bound, Form.sq_smul, map_smul, hb, hm, ← Prod.smul_mk, ← Prod.smul_mk,
    heq, fd_side_smul]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

private theorem Bound.extend (hu : d.Adm u)
    (h : ∀ y r, Bound d e f u x a (castZ y) (castZ r))
    (y : v i → ℝ) (r : J → ℝ) : Bound d e f u x a y r := by
  have hb : Tendsto (fun t => (Form.sq v i (grid y t),back a (grid r t))) atTop
      (𝓝 (Form.sq v i y,back a r)) := by
    apply ((Form.continuous_sq v i).continuousAt.tendsto.comp (tendsto_grid y)).prodMk_nhds
    exact tendsto_pi_nhds.mpr fun j =>
      tendsto_const_nhds.mul ((tendsto_pi_nhds.mp (tendsto_grid r) j).pow 2)
  have hz : Tendsto (fun t => (Form.xy v i x (grid y t),mix a (grid r t))) atTop
      (𝓝 (Form.xy v i x y,mix a r)) := by
    apply ((Form.xy v i x).continuous_of_finiteDimensional.continuousAt.tendsto.comp
      (tendsto_grid y)).prodMk_nhds
    exact tendsto_pi_nhds.mpr fun j =>
      (tendsto_const_nhds.mul (tendsto_pi_nhds.mp (tendsto_grid r) j)).neg
  have tc (E : Euler v) {A C : ℝ → Side v J} {b c}
      (ha : Tendsto A atTop (𝓝 b)) (hc : Tendsto C atTop (𝓝 c)) :
      Tendsto (fun t => d.cross E f (A t) (C t)) atTop (𝓝 (d.cross E f b c)) :=
    tendsto_payment tendsto_const_nhds (fun _ => tendsto_const_nhds)
      (fun _ _ => tendsto_const_nhds) ha hc
  unfold Bound adjust
  apply le_of_tendsto_of_tendsto ((tc e tendsto_const_nhds hb).sub
    (tendsto_const_nhds.mul (tc 0 hz hz))) (hu.tendsto_fd_side tendsto_const_nhds hb)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (h _ _).smul (inv_nonneg.mpr ht)

private theorem probe (h : d.IntegralBound e i) (hd : d.EGrowth) (hi : B.κ i = 1)
    (x : v i → ℤ) (y : v i → ℝ)
    {J : Type} [Fintype J] {A : J → L} (hA : ∀ j, d.Reg (A j)) :
    d.ProbeAt e (fun j => indic (A j)) ⟨i,castZ x⟩ ⟨i,y⟩ := by
  intro a b z c
  obtain ⟨u,hu,ho,hub⟩ := h x hA c.left
  let f := fun j => indic (A j)
  change (d.side f ((⟨i,castZ x⟩ : Probe v).sq, a)).IsOpt u at ho
  have hint (y : v i → ℤ) (r : J → ℤ) :
      Bound d e f u (castZ x) a (castZ y) (castZ r) := by
    rw [Bound, adjust, one_mul, hu.fd_side, cross, cross,
      paid e _ (fun _ _ => pair_comm ..)]
    simp only [f, hd.fd_indic, pair_indic]
    have hoff j : castZ y + castZ r j • castZ x =
        fun k => ((y k + r j * x k : ℤ) : ℝ) := by ext; simp [castZ]
    simp_rw [hoff]
    apply (hub y r).trans
    apply add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    exact (mul_comm _ _).le
  obtain ⟨r, rfl, hr⟩ := exists_mix c
  refine ⟨u,hu,ho,?_⟩
  apply adjust_le_mono_right hd (fun j => hd.adm_indic (hA j)) ?_ hr hu ho
  · rw [Probe.mk_xy, Probe.mk_k, hi]
    exact Bound.extend hu hint y r
  · exact ⟨Probe.sq_nonneg _, c.left⟩

/-- Integral-probe criterion. -/
theorem ei [Subsingleton B] (h : d.IntegralBound e i)
    (hd : d.EGrowth) (he : e.IsSymm) (hi : B.κ i = 1) :
    d.EI e := by
  apply hd.dense_indicator he
  intro i'
  obtain rfl : i = i' := Subsingleton.elim ..
  intro x
  apply mem_closure_of_tendsto (tendsto_grid x)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rintro ⟨j,y⟩ J _ A hA
  obtain rfl : i = j := Subsingleton.elim ..
  exact ProbeAt.smul hd he (probe h hd hi (fun k => ⌊t * x k⌋) y hA) (inv_pos.mpr ht)

end IntegralBound
end OAI.NumberTheory.BSD.RADCOM.Deg
