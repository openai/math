module

public import OAI.NumberTheory.Beal.Bose.Conservation
public import OAI.NumberTheory.Beal.Bose.Recovery

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Real Topology Seed

variable [Costs] (L : LocalModel B p) (I : Sector) {h s : ℝ}
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B) (n : ℕ)

abbrev teichLabel (i : ι B) (z : Fin (q p n)) : L.R i :=
  L.red i (emb (teich A z))

abbrev slotLabel (i : ι B) (z : Fin (q p n)) : L.R i :=
  L.red i (emb (slot A z))

private theorem teich_aux (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - boseCost h (q p n * s) ≤
      testPrice L I (teichLabel L emb n) h s + boseCost h (-log (L.av p.val)) := by
  obtain ⟨e, he⟩ := L.teich_extn emb n
  have ha := testPrice_gap L I (fun i => (e i).f) (x := teichLabel L emb n)
    (he.mono fun _ hi => hi.1)
    (eventually_sep L (L.teich_mem emb n) (L.teich_sep emb n)) (NeZero.pos _) hh hs
  refine (sub_le_comm.mp ha).trans ?_
  rw [testPrice_equiv (fun i => (e i).equiv) (.of_forall fun _ _ => rfl)]
  refine testPrice_noise hs (neg_pos.mpr (log_neg L.av_p_pos L.av_p_lt))
    (fun i z => (e i).noise z.2) (natCast_mem L.O p.val)
    (by rw [neg_neg, exp_log L.av_p_pos]) ?_
  filter_upwards [he] with i hi z
  rw [red_natCast]
  exact hi.2 z.1 z.2

/-- Sharp gap bound for the Teichmüller letter. -/
theorem teich_bound (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - boseCost h (q p n * s) ≤ testPrice L I (teichLabel L emb n) h s := by
  let k := -log (L.av p.val)
  have hk : 0 < k := neg_pos.mpr (log_neg L.av_p_pos L.av_p_lt)
  rw [← add_zero (testPrice ..)]
  apply ge_of_tendsto (tendsto_const_nhds.add (boseCost_tendsto_atTop h))
  filter_upwards [eventually_ge_atTop k] with r hr
  let t := k / r
  have ht : 0 < t := div_pos hk (hk.trans_le hr)
  have ht1 : t ≤ 1 := (div_le_one (hk.trans_le hr)).mpr hr
  have ha := teich_aux L I emb n (mul_pos ht hh) (mul_pos ht hs)
  have ht' : t*r = -log (L.av p.val) := div_mul_cancel₀ _ (hk.trans_le hr).ne'
  rw [pot_scale _ _ _ hs ht, mul_left_comm (q p n : ℝ) t, ← ht',
    boseCost_scale ht.le, boseCost_scale ht.le] at ha
  rw [← mul_le_mul_iff_of_pos_left ht, mul_sub, mul_add]
  exact ha.trans (add_le_add (testPrice_scale_le _ _ _ _ hs ht ht1) le_rfl)

section Bit

omit [Costs]
variable {m : ℕ} [NeZero m]

private def bit (z : Fin m) : Bool := decide (z = 0)

private def fee (m : ℕ) (b : Bool) : ℝ :=
  if b then log m else 1 / ((m : ℝ) - 1)

omit [NeZero m] in
private theorem fee_budget (hm : 1 < m) (a : Finset Bool) :
    ∑ b ∈ a, exp (-fee m b) ≤ 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ a)
    (fun _ _ _ => (exp_pos _).le)).trans ?_
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by positivity
  have hb : exp (-(1 / ((m : ℝ) - 1))) ≤ ((m : ℝ) - 1) / m := by
    rw [exp_neg, inv_le_comm₀ (by positivity) (div_pos (by linarith) hm0), inv_div]
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_add_one (by linarith)]
    gcongr
    linarith
  rw [Fintype.sum_bool]
  change exp (-log m) + exp (-(1 / ((m : ℝ)-1))) ≤ 1
  rw [exp_neg, exp_log hm0, ← one_div]
  refine (add_le_add le_rfl hb).trans ?_
  rw [← add_div, div_le_one hm0]
  linarith

open Finset

private theorem fee_sum (hm : 1 < m) :
    ∑' (z : Fin m), fee m (bit z) = log m + 1 := by
  rw [tsum_fintype, ← add_sum_erase _ _ (mem_univ 0)]
  refine congrArg₂ (· + ·) (by simp [bit, fee]) ?_
  rw [sum_congr (g := fun _ => 1 / ((m : ℝ)-1)) rfl
      (fun i hi => by simp [fee, bit, (mem_erase.mp hi).1]),
    sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hm.le, Nat.cast_one, one_div,
    mul_inv_cancel₀ (sub_pos.mpr (by exact_mod_cast hm : 1 < (m : ℝ))).ne']

theorem bitFee_nonneg (m : ℕ) (hm : 1 ≤ m) : 0 ≤ bitFee m := by
  have hl : 0 ≤ log m := log_nonneg (by exact_mod_cast hm)
  unfold bitFee
  positivity

private theorem fee_bound (hm : 1 < m) (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => bit) : Test L.series I (fun _ => Fin m)).Bound ⊥
      (Asymptotic.const (U B) (h * bitFee m)) := by
  have ha := Read.tap_bound (L := L.series) (I := I) (f := fun _ => bit (m := m))
    (up h) 0 etype (fun _ => fee m)
    (.of_forall fun _ a _ => fee_budget hm a)
  simp only [Read.tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hh, Sector.width_const,
    fee_sum hm, Nat.card_fin, Asymptotic.mk_const] at ha
  exact ha.weaken (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hh I.mass_le_one) (bitFee_nonneg m hm.le)))

end Bit

private theorem recovers_teich (hs : 0 ≤ s) :
    request L I (teichLabel L emb n) h s ≤
      request L I (slotLabel L emb n) h s ⊔ Read.tap (up h) (fun _ => bit) := by
  let mask (i) (b : Bool) : L.R i := if b then 0 else 1
  have hr := request_mul (I := I) (h := h) (slotLabel L emb n)
    (fun i z => mask i (bit z)) hs (le_refl 0)
  have eq (i z) : slotLabel L emb n i z * mask i (bit z) = teichLabel L emb n i z := by
    by_cases hz : z = 0 <;> simp [slotLabel, teichLabel, teich, mask, bit, hz]
  simp_rw [eq, add_zero] at hr
  exact hr.trans (sup_le_sup le_rfl (request_le_tap (fun _ => bit) mask le_rfl))

/-- Gap bound for the slot with a duplicate unit. -/
theorem slot_bound (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s ≤ testPrice L I (slotLabel L emb n) h s +
      (boseCost h (q p n * s) + h * bitFee (q p n)) := by
  rw [add_comm (boseCost ..), ← add_assoc, ← sub_le_iff_le_add]
  refine (teich_bound L I emb n hh hs).trans ?_
  have hb := (((fee_bound L I (one_lt_q p n) hh.le).sup_left _).mono
    (recovers_teich L I emb n hs.le) le_rfl).cost
  rwa [sup_bot_eq, cost_request _ _ _ _ hs, cost_request _ _ _ _ hs, ← map_add,
    Asymptotic.const_le] at hb

omit [Costs] in
theorem tends_bitFee : Tendsto bitFee atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => (log x + 1) / x) atTop (𝓝 0) := by
    simpa only [add_div, zero_add, id] using isLittleO_log_id_atTop.tendsto_div_nhds_zero.add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id)
  exact ht.comp tendsto_natCast_atTop_atTop

theorem tends_slot (hh : 0 < h) (hs : 0 < s) :
    Tendsto (fun n => testPrice L I (slotLabel L emb n) h s) atTop (𝓝 (L.pot I h s)) := by
  have ht : Tendsto (fun n => L.pot I h s - (boseCost h (q p n * s) + h * bitFee (q p n)))
      atTop (𝓝 (L.pot I h s)) := by
    simpa only [mul_zero, zero_add, sub_zero, Function.comp_def] using
      (tendsto_const_nhds (x := L.pot I h s)).sub
        ((tends_tail p h hs).add ((tends_bitFee.comp (tends_q p)).const_mul h))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (slot_bound _ _ emb n hh hs))
    (fun _ => testPrice_le _ _ _ _ hs)

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
