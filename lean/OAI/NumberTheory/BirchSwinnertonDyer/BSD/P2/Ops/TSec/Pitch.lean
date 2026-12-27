module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Norm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.TSec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.HMon
import Mathlib.Analysis.Subadditive


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.TSec

open Filter Topology Real Mixed

variable {K : Type} {P : K → Pencil}

def loud (σ : TSec P) := {r | ∃ (m : MMon P) (v : AbsPlace),
    v.IsArch ∧ v.abs (σ.s.coeff m) = r}

def peak (σ : TSec P) := log (sSup σ.loud)

variable [Finite K]

def height (σ : TSec P) := limUnder atTop fun n : ℕ => (σ^n).peak / n

section Peak

variable (σ : TSec P)

lemma loud_bdd : BddAbove σ.loud := by
  use exp (mass σ.s)
  rintro _ ⟨m,v,hv,rfl⟩
  exact (coeff_le_norm ..).trans (norm_le_mass hv _)

omit [Finite K] in
private lemma exists_loud_pos : ∃ r ∈ σ.loud, 0 < r := by
  obtain ⟨v,hv⟩ := AbsPlace.surjective_base (.infinite ratInf)
  obtain ⟨m,hm⟩ := Sec.exists_coeff_ne_zero σ.ne
  exact ⟨_, ⟨m,v,hv,rfl⟩, v.abs.pos_iff.mpr hm⟩

lemma peak_le_iff (t) : σ.peak ≤ t ↔
    ∀ (m) (v : AbsPlace), v.IsArch → v.abs (σ.s.coeff m) ≤ exp t := by
  obtain ⟨r,hr,hpos⟩ := σ.exists_loud_pos
  rw [peak,log_le_iff_le_exp (hpos.trans_le (le_csSup σ.loud_bdd hr)),
    csSup_le_iff σ.loud_bdd ⟨_,hr⟩]
  refine ⟨fun h m v hv => h _ ⟨m,v,hv,rfl⟩, ?_⟩
  rintro h _ ⟨m,v,hv,rfl⟩
  exact h m v hv

lemma coeff_le_peak (m) {v : AbsPlace} (hv : v.IsArch) :
    v.abs (σ.s.coeff m) ≤ exp σ.peak :=
  (σ.peak_le_iff _).mp le_rfl m v hv

lemma peak_nonneg : 0 ≤ σ.peak := by
  obtain ⟨m,hm⟩ := Sec.exists_coeff_ne_zero σ.ne
  have : (σ.peak • Pole.H).Fits (σ.s.coeff m) := by
    intro v
    rw [Pole.smul_apply,Pole.H_inl]
    split
    · rw [mul_one]; exact σ.coeff_le_peak m ‹_›
    · rw [mul_zero,exp_zero]; exact AbsPlace.abs_le_one ‹_› (σ.entire m)
  simpa [Pole.pin_smul, Pole.isPin_H.pin_eq] using this.width_nonneg hm

lemma peak_le_mass : σ.peak ≤ mass σ.s :=
  (σ.peak_le_iff _).mpr fun _ _ hv => (coeff_le_norm ..).trans (norm_le_mass hv _)

omit [Finite K] in
lemma log_card_nonneg : 0 ≤ log (σ.s.support.card : ℝ) :=
  Real.log_nonneg (by exact_mod_cast σ.card_pos)

lemma mass_le_peak :
    mass σ.s ≤ log σ.s.support.card + (σ.peak + log (cap P)) := by
  refine (mass_le_iff _ _).mpr
    ⟨add_nonneg σ.log_card_nonneg (add_nonneg σ.peak_nonneg
      (Real.log_nonneg (one_le_cap P))), fun v hv => ?_⟩
  rw [exp_add, exp_add, exp_log (by exact_mod_cast σ.card_pos), exp_log (cap_pos P)]
  exact norm_le_count (by rfl) (fun m => σ.coeff_le_peak m hv)

end Peak

variable (σ : TSec P)

lemma polynomial_bound :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      (σ^n).s.support.card ≤ n ^ Nat.card K * c := by
  classical
  let := Fintype.ofFinite K
  let c := ∏ i, (σ.weight i + 1) * (P i).deg
  have hc : 0 < c := Finset.prod_pos fun i _ => Nat.mul_pos (by omega) (P i).deg_pos
  refine ⟨c,hc,fun n hn => ?_⟩
  rw [Nat.card_eq_fintype_card]
  let W := (σ^n).weight
  let f (m : (σ^n).s.support) (i : K) : (P i).HMon (W i) :=
    ⟨m.1 i, congrFun ((σ^n).pure _ (coeff_ne_zero m.2)) i⟩
  have hf : Function.Injective f :=
    fun _ _ e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  rw [← Fintype.card_coe]
  apply (Fintype.card_le_of_injective _ hf).trans
  rw [Fintype.card_pi]
  unfold c
  rw [show n ^ Fintype.card K = ∏ _ : K, n by simp, ← Finset.prod_mul_distrib]
  gcongr with i
  apply ((P i).card_hMon_upper (W i)).trans
  rw [← mul_assoc, mul_add, mul_one]
  exact Nat.mul_le_mul_right _ (by simp [W]; omega)

lemma card_slow :
    Tendsto (fun n : ℕ => log (σ^n).s.support.card / n) atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := σ.polynomial_bound
  have lower : ∀ (n : ℕ), 0 ≤ log (σ^n).s.support.card / n :=
    fun n => div_nonneg (log_card_nonneg _) (by positivity)
  have upper : Tendsto (fun n : ℕ =>
      (Nat.card K : ℝ) * (log n / n) + log c / n) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h.const_mul (Nat.card K : ℝ)).add
      (tendsto_const_nhds (x := log c) |>.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds upper (.of_forall lower) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_div_assoc, ← add_div, ← Real.log_pow,
    ← Real.log_mul (by positivity) (by positivity)]
  have := (σ^n).card_pos
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.log_le_log (by positivity)
  norm_cast
  exact h n hn

private lemma converge :
    Tendsto (fun n : ℕ => mass (σ^n).s / n) atTop (𝓝 σ.height) ∧
    Tendsto (fun n : ℕ => (σ^n).peak / n) atTop (𝓝 σ.height) ∧
    σ.height ≤ mass σ.s := by
  have h : Subadditive (fun n : ℕ => mass (σ^n).s) := by
    intro i j; beta_reduce; rw [pow_add,s_mul]; exact mass_mul ..
  have hb : BddBelow (Set.range (fun n : ℕ => mass (σ^n).s / n)) := by
    use 0; rintro _ ⟨_,rfl⟩; exact div_nonneg (mass_nonneg _) (by positivity)
  have lower := ((h.tendsto_lim hb).sub σ.card_slow).sub
    (tendsto_const_nhds (x := log (cap P)) |>.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero, sub_zero] at lower
  have also : Tendsto (fun n : ℕ => (σ^n).peak / n) atTop (𝓝 h.lim) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower (h.tendsto_lim hb) (fun n => ?_)
      (fun n => div_le_div_of_nonneg_right (peak_le_mass _) (by positivity))
    rw [← sub_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(σ^n).mass_le_peak]) (by positivity)
  rw [height, also.limUnder_eq]
  exact ⟨h.tendsto_lim hb, also, by simpa using h.lim_le_div hb one_ne_zero⟩

lemma height_le_mass : σ.height ≤ mass σ.s := σ.converge.2.2

lemma tendsto_peak : Tendsto (fun n : ℕ => (σ^n).peak / n) atTop (𝓝 σ.height) :=
  σ.converge.2.1

lemma tendsto_mass : Tendsto (fun n : ℕ => mass (σ^n).s / n) atTop (𝓝 σ.height) :=
  σ.converge.1

lemma height_nonneg : 0 ≤ σ.height :=
  ge_of_tendsto' σ.tendsto_peak fun n => div_nonneg (peak_nonneg _) (by positivity)

lemma height_mul (τ : TSec P) : (σ*τ).height ≤ σ.height + τ.height := by
  apply le_of_tendsto_of_tendsto' (σ*τ).tendsto_mass (σ.tendsto_mass.add τ.tendsto_mass)
  intro n
  rw [mul_pow,s_mul, ← add_div]
  exact div_le_div_of_nonneg_right (mass_mul ..) (by positivity)

lemma exponential {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ v : AbsPlace, v.IsArch →
      Mixed.norm v (σ.s^n) ≤ exp C * exp (σ.height + ε)^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℕ)).and
      (σ.tendsto_mass.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))))
  obtain ⟨C,hC⟩ := ((Set.finite_Iio N).image (fun n => mass (σ^n).s)).bddAbove
  use max C 0, le_max_right _ _
  intro n v hv
  rw [← exp_nat_mul, ← exp_add, ← s_pow]
  refine (norm_le_mass hv _).trans (exp_le_exp.mpr ?_)
  rcases lt_or_ge n N with h|h
  · exact (hC ⟨_,h,rfl⟩).trans ((le_max_left _ _).trans
      (le_add_of_nonneg_right (by have := σ.height_nonneg; positivity)))
  rw [mul_comm]
  apply le_trans _ (le_add_of_nonneg_left (le_max_right ..))
  exact (div_le_iff₀ (by exact_mod_cast (hN n h).1)).mp (hN n h).2

variable {σ}

lemma height_add {υ ν : TSec P} (he : σ.s = υ.s + ν.s) :
    σ.height ≤ lse υ.height ν.height := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  rw [← lse_translate]
  obtain ⟨C,hC,hu⟩ := υ.exponential hε
  obtain ⟨D,hD,hv⟩ := ν.exponential hε
  let H := lse (υ.height+ε) (ν.height+ε)
  have h : 0 ≤ H := (add_nonneg υ.height_nonneg hε.le).trans (left_le_lse ..)
  have upper : Tendsto (fun n : ℕ => (C+D)/n + H) atTop (𝓝 H) := by
    simpa using ((tendsto_const_nhds (x := C+D)).div_atTop
      tendsto_natCast_atTop_atTop).add_const H
  apply le_of_tendsto_of_tendsto σ.tendsto_mass upper
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity),
    mass_le_iff]
  refine ⟨by positivity, fun v ha => ?_⟩
  rw [mul_comm H, exp_add, exp_add, exp_nat_mul, exp_lse, s_pow, he,
    add_pow, add_pow, Finset.mul_sum]
  apply (Mixed.norm_sum ..).trans
  refine Finset.sum_le_sum fun j _ => ?_
  refine (Mixed.norm_mul ..).trans ?_
  rw [← map_natCast (algebraMap Qbar (Sec P)),norm_scalar,
    ha.abs_natCast, ← mul_assoc, mul_mul_mul_comm (exp C) (exp D)]
  exact mul_le_mul_of_nonneg_right ((Mixed.norm_mul ..).trans
    (mul_le_mul (hu j v ha) (hv _ v ha) (Mixed.norm_nonneg ..) (by positivity))) (by positivity)

lemma height_nat {n : ℕ} (hn : 0 < n) (he : σ.s = n) : σ.height ≤ log n :=
  σ.height_le_mass.trans (he.symm ▸ mass_nat hn)

variable (P)

@[simp] lemma height_one : (1 : TSec P).height = 0 :=
  (height_nonneg _).antisymm' (by
    simpa using height_nat (σ := (1 : TSec P)) zero_lt_one (by simp))

@[simp] lemma height_X (j) : (X P j).height = 0 := by
  refine (height_nonneg _).antisymm' ((height_le_mass _).trans
    ((mass_le_iff _ _).mpr ⟨le_rfl, fun v _ => ?_⟩))
  rw [s_X,exp_zero]; exact norm_X ..

@[simp] lemma height_Y (j) : (Y P j).height = 0 := by
  refine (height_nonneg _).antisymm' ((height_le_mass _).trans
    ((mass_le_iff _ _).mpr ⟨le_rfl, fun v _ => ?_⟩))
  rw [s_Y,exp_zero]; exact norm_Y ..

lemma growth_le {a : Qbar} (ha : IsIntegral ℤ a) (h0 : a ≠ 0) :
    Pole.growth a ≤ (scalar P ha h0).height • Pole.H := by
  refine Pole.Fits.growth_le (fun v => ?_)
    (smul_nonneg (height_nonneg _) Pole.H_nonneg)
  rw [Pole.smul_apply,Pole.H_inl]
  split
  case isFalse hv => rw [mul_zero, exp_zero]; exact AbsPlace.abs_le_one hv ha
  have hp := v.abs.pos_iff.mpr h0
  rw [mul_one, ← log_le_iff_le_exp hp]
  refine ge_of_tendsto (tendsto_mass _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := norm_le_mass (v:=v) ‹_› ((scalar P ha h0)^n).s
  rw [s_pow, s_scalar, ← map_pow, norm_scalar, map_pow,
    ← log_le_iff_le_exp (by positivity), log_pow] at this
  rw [le_div_iff₀ (by positivity), mul_comm, s_pow, s_scalar,
    ← map_pow]
  exact this

variable {P}

lemma height_coeff {m} (hm : σ.s.coeff m ≠ 0) :
    (scalar P (σ.entire m) hm).height ≤ σ.peak := by
  apply (height_le_mass _).trans
  exact (mass_le_iff ..).mpr ⟨σ.peak_nonneg, fun v hv => by
    rw [s_scalar,norm_scalar]
    exact σ.coeff_le_peak m hv⟩

lemma peak_part {υ ν : TSec P} (he : σ.s = υ.s + ν.s)
    (hd : Disjoint υ.s.support ν.s.support) : υ.peak ≤ σ.peak := by
  apply (υ.peak_le_iff _).mpr
  intro m v hv
  rcases eq_or_ne (υ.s.coeff m) 0 with h|h
  · rw [h,map_zero]; positivity
  have hm := Finset.disjoint_left.mp hd ((υ.s.mem_support m).mpr h)
  rw [Sec.mem_support, not_not] at hm
  simpa [he, hm] using σ.coeff_le_peak m hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.TSec
