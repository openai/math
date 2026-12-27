module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late.FieldBook

/-!
Late coefficients as moment data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late

open Set Metric Filter
open scoped Topology

open Readout FP

def order (x : ℕ) := 3*x

def predict (n : ℕ) (y : ℕ → ℂ) (w : ℂ) :=
  let ν := fun j => y (n+j)
  cut n y w + w^n * (w⁻¹ * fit (readCount n ν) ν (w⁻¹))

@[fun_prop] lemma fc_fit {α : Type} [Code α] {d : α → ℕ}
    {ν : α → ℕ → ℂ} {z : α → ℂ} (hd : F d)
    (hν : FC (fun x : α × ℕ => ν x.1 x.2)) (hz : FC z) :
    FC (fun x => fit (d x) (ν x) (z x)) := by
  simp only [fit,topPoly,botPoly,eval_pack,Readout.cut]
  with_reducible_and_instances fun_prop

@[fun_prop] lemma fc_predict {α : Type} [Code α] {n : α → ℕ}
    {y : α → ℕ → ℂ} {w : α → ℂ} (hn : F n)
    (hy : FC (fun x : α × ℕ => y x.1 x.2)) (hw : FC w) :
    FC (fun x => predict (n x) (y x) (w x)) := by
  dsimp only [predict,Readout.cut]
  with_reducible_and_instances fun_prop

variable {x a : ℕ} {T : Target}

def Known (F : Album T a) (x : ℕ) (y : ℕ → ℂ) : Prop :=
  ∀ j < 3*order x, ‖y j - F.source j‖ ≤ B x (-16)

lemma twoB (x k : ℕ) : (1/2:ℝ)^(k*x) = B x (-(k:ℤ)) := by
  rw [Nat.mul_comm,pow_mul,B,zpow_neg,zpow_natCast,one_div,inv_pow,inv_pow]

lemma eventual_B (C : ℝ) : ∀ᶠ x in atTop, C ≤ B x 1 := by
  filter_upwards [grows C] with x hx
  exact hx.trans bn

lemma sumB {i j k : ℤ} (hx : 0 < x) (h : max i j < k) : B x i + B x j ≤ B x k := by
  apply (add_le_add (bm (le_max_left ..)) (bm (le_max_right ..))).trans
  rw [← two_mul]
  exact (bt_mul hx).trans (bm (by omega))

lemma per_scale {P : ℕ → Prop} (h : ∀ᶠ x in atTop, P x) :
    ∀ᶠ b in atTop, ∀ t, start b ≤ t → P (bits b t) := by
  obtain ⟨c,hc⟩ := eventually_atTop.mp h
  filter_upwards [tendsto_start.eventually (eventually_ge_atTop c),
    eventually_ge_atTop 2] with b hs hb t ht
  have hl := bits_pos hb (show 0 < 1 by decide)
  rw [bits,mul_one] at hl
  exact hc _ ((hs.trans ht).trans (Nat.le_mul_of_pos_left _ hl))

/-- Faster than any power of b above the minimum scale. -/
private lemma any_power {θ : ℝ} (hp : 0 ≤ θ) (hq : θ < 1) (d : ℕ) (C : ℝ) :
    ∀ᶠ b in atTop, ∀ t, start b ≤ t →
      (b:ℝ)^d * (C*θ^order (bits b t)) ≤ 1 := by
  have h : Tendsto (fun x : ℕ => θ^x) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp hq
  have h1 (L : ℝ) : ∀ᶠ x : ℕ in atTop, L*θ^x ≤ 1 :=
    (h.const_mul L).eventually (ge_mem_nhds (by simp))
  obtain ⟨c,hc⟩ := eventually_atTop.1 (h1 (2^d))
  filter_upwards [per_scale (h1 (max C 0)),
    tendsto_start.eventually (eventually_ge_atTop c), eventually_ge_atTop 2]
    with b hm hs hb t ht
  have hl := bits_pos hb (show 0 < 1 by decide)
  rw [bits,mul_one] at hl
  let x := bits b t
  calc
    _ ≤ (b:ℝ)^d * (max C 0 * θ^(x + t*(b.log2+1))) := by
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul (le_max_left ..) ?_ (by positivity) (le_max_right ..)) (by positivity)
      apply pow_le_pow_of_le_one hp hq.le
      unfold x order bits
      nlinarith
    _ ≤ ((2:ℝ)^(b.log2+1)) ^ d * (max C 0 * θ^(x + t*(b.log2+1))) := by
      gcongr
      exact_mod_cast Nat.lt_log2_self.le
    _ = (2^d * θ^t)^(b.log2+1) * (max C 0 * θ^x) := by
      rw [mul_pow,pow_right_comm (2:ℝ),pow_add θ,pow_mul θ]
      ring
    _ ≤ max C 0 * θ^x := mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by positivity) (hc t (hs.trans ht)))
    _ ≤ 1 := hm t ht

namespace Album

variable (F : Album T a)

private lemma theta0 : 0 ≤ F.θ := (by norm_num : (0:ℝ) ≤ 1/2).trans F.theta.1

def e (n : ℕ) := (1+F.M) * F.θ^n

private lemma precision :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 * F.e n < 1 := by
  filter_upwards [((tendsto_pow_const_mul_const_pow_of_lt_one 2 (theta0 F) F.theta.2).const_mul
    (1+F.M)).eventually (gt_mem_nhds (by simp : (1+F.M)*0 < 1))] with n hn
  rwa [e,mul_left_comm]

private lemma sample {R : ℝ} (hR : ∀ n, Regular (F.mass n) F.l R) :
    ∀ᶠ x in atTop, ∀ y, Known F x y →
      Sample (order x) (fun j => y (order x+j)) (F.mass (order x)) F.l R (F.e (order x)) := by
  have h : Tendsto order atTop atTop :=
    tendsto_atTop_mono (f := id) (fun x => by unfold id order; omega) tendsto_id
  have hM := F.nonneg
  have ht := theta0 F
  filter_upwards [h.eventually (grows (R^6)),h.eventually (precision F)]
    with x ha hp y hy
  refine ⟨hR _,ha,by unfold e; positivity,hp,?_⟩
  intro j hj
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F.source (order x+j)) _).trans
  rw [e,add_mul,one_mul]
  refine add_le_add ((hy _ (by omega)).trans ?_) ?_
  · apply (bm (by decide : (-16:ℤ) ≤ -(3:ℕ))).trans
    rw [← twoB]
    exact pow_le_pow_left₀ (by norm_num) F.theta.1 _
  rw [shifted,add_sub_cancel_right]
  exact (F.coeff _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht F.theta.2.le (Nat.le_add_right ..)) hM)

private lemma allowance {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∀ᶠ b in atTop, ∀ t, start b ≤ t →
      R^13 * F.e (order (bits b t)) ≤ (r/(b:ℝ))^(F.d+1) := by
  filter_upwards [any_power (theta0 F) F.theta.2 (F.d+1)
    (R^13*(1+F.M)/r^(F.d+1)), eventually_gt_atTop 0] with b h hb t ht
  have := h t ht
  rw [div_mul_eq_mul_div,mul_div_assoc',div_le_one (by positivity)] at this
  rw [div_pow,le_div_iff₀ (by positivity),e]
  exact le_trans (le_of_eq (by ring)) this

private lemma cost {x : ℕ} (hx : 0 < x)
    (hM : 32 ≤ B x 1) (hM' : F.M ≤ B x 1)
    (y : ℕ → ℂ) (hy : Known F x y) (w : ℂ)
    (h0 : w ≠ 0) (hw : ‖w‖ ≤ 1/8) (hw' : ‖w⁻¹‖ ≤ 32)
    (hq : world a w ∉ T.poles)
    (hf : let ν := fun j => y (order x+j)
          ‖fit (readCount (order x) ν) ν w⁻¹ - principal (F.mass (order x)) F.l w⁻¹‖ ≤ 1) :
    ‖predict (order x) y w - T.Q (world a w)‖ ≤ B x (-4) := by
  let n := order x
  have h1 := hw.trans (by norm_num : (1:ℝ)/8 ≤ 1)
  have h2 : ‖w‖^n ≤ B x (-9) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hw n).trans
    rw [show (1:ℝ)/8 = (1/2)^3 by norm_num, ← pow_mul,
      show 3*n = 9*x by unfold n order; ring,twoB]
    exact le_rfl
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cut n F.source w + F.rest n w) _).trans
  refine (add_le_add (show _ ≤ B x (-7) from ?_)
    (show _ ≤ B x (-8) from (F.departure n hq h1).trans
      ((mul_le_mul hM' h2 (by positivity) bp.le).trans_eq ba.symm))).trans
        (sumB hx (by decide))
  dsimp only [predict]
  rw [rest_eq F _ h0,add_sub_add_comm, ← mul_sub, ← mul_sub]
  apply (norm_add_le ..).trans
  refine (add_le_add (show _ ≤ B x (-14) from ?_)
    (show _ ≤ B x (-8) from ?_)).trans (sumB hx (by decide))
  · have hn : (order x : ℝ) ≤ B x 2 := by
      rw [order,Nat.cast_mul]
      norm_num
      exact (mul_le_mul (le_trans (by norm_num) hM) bn (by positivity) bp.le).trans_eq ba.symm
    exact (cut_bound (fun j hj => hy j (by omega)) h1).trans
      ((mul_le_mul_of_nonneg_right hn bp.le).trans_eq ba.symm)
  · rw [norm_mul,norm_pow,norm_mul]
    exact (mul_le_mul h2 ((mul_le_of_le_one_right (norm_nonneg _) hf).trans (hw'.trans hM))
      (by positivity) bp.le).trans_eq ba.symm

private lemma separation {w : ℂ} (h0 : w ≠ 0) (hw : ‖w‖ ≤ 1/8)
    {b : ℕ} {C : ℝ} (ha : 0 < (a:ℝ)) (hq : Clear T C b (world a w)) (i) :
    (1/(32*a))/(b:ℝ) ≤ ‖w⁻¹ - F.l i‖ := by
  have hl := F.low i
  have hl0 := one_pos.trans_le hl
  have hh : 1/(2*(b:ℝ)) ≤ (16*a) * ‖w⁻¹ - F.l i‖ := by
    apply (hq.dist _ (F.poles i)).trans
    have : F.l i ≠ 0 := norm_pos_iff.mp hl0
    rw [world,world,add_sub_add_left_eq_sub,← mul_sub,norm_mul,
      show ‖(16:ℂ)*a‖ = 16*a by simp]
    gcongr
    rw [show w - (F.l i)⁻¹ = (-w/F.l i) * (w⁻¹ - F.l i) by field,norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [norm_div,norm_neg,div_le_one hl0]
    linarith
  rw [div_div,show 32*a*b = (2*(b:ℝ)) * (16*a) by ring,
    ← div_div,div_le_iff₀ (by positivity),mul_comm _ (16*(a:ℝ))]
  exact hh

lemma accurate (ha : (100:ℝ) ≤ a) (C : ℝ) :
    ∀ᶠ b in atTop, ∀ t, start b ≤ t →
      ∀ y, Known F (bits b t) y →
        ∀ w, ‖w‖ ∈ Icc (1/32) (1/8) → Clear T C b (world a w) →
          ‖predict (order (bits b t)) y w - T.Q (world a w)‖ ≤ B (bits b t) (-4) := by
  obtain ⟨R,hR,hr⟩ := F.regular
  have ha0 : 0 < (a:ℝ) := by linarith
  let c := 1/(32*(a:ℝ))
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [per_scale (sample F hr), per_scale (eventual_B 32),
    per_scale (eventual_B F.M), per_scale (eventually_gt_atTop 0),
    allowance F hc R, grows c] with b hs hM hM' hx hf hb t ht y hy w hw hq
  have hb0 := hc.trans_le hb
  have h0 := (by norm_num : (0:ℝ) < 1/32).trans_le hw.1
  have hw' : ‖w⁻¹‖ ≤ 32 := by
    rw [norm_inv,← one_div,div_le_iff₀ h0]
    linarith [hw.1]
  have hw0 := norm_pos_iff.mp h0
  apply cost F (hx t ht) (hM t ht) (hM' t ht) y hy w hw0 hw.2 hw'
  · intro h
    have := hq.dist _ h
    rw [sub_self,norm_zero] at this
    exact (not_lt_of_ge this) (by positivity)
  have h := hs t ht y hy
  have hδ := div_pos hc hb0
  have hδ' := (div_le_one hb0).mpr hb
  obtain ⟨_,he⟩ := h.accuracy ((pow_le_pow_left₀ (norm_nonneg _) hw' _).trans hR)
    hδ hδ' (separation F hw0 hw.2 ha0 hq)
    ((hf t ht).trans (pow_le_pow_of_le_one hδ.le hδ' (by omega)))
  dsimp only
  rw [h.count]
  exact le_of_mul_le_mul_right ((he.trans (hf t ht)).trans_eq (one_mul _).symm)
    (pow_pos hδ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Pade.Late.Album
