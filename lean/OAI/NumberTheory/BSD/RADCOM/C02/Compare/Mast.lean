module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Form
import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Grid

/-!
# Angular grids and scales for comparison

There is one angular grid per weight plan; serves all X-caption
requests with all horizons, with an absolute geometric loss constant.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.CT.Mast

open Fan Filter Topology
open Tape (limFilter)

variable (M : Tape.WeightPlan)

/-- One angular grid sequence sufficiently fine. -/
structure Fine (C : ℝ) (g : ℕ → Grid) : Prop where
  ge : 1 ≤ C
  small : Tendsto (fun n => Real.log (g n).n / Tape.n n) limFilter (𝓝 0)
  aperture {e k : ℝ} : e ∈ Set.Ioc (0:ℝ) (1/4) → 0 < k →
    ∃ a : ℕ → Ap,
      (∀ n, (a n).eps = e) ∧
      Tendsto (fun n => (a n).v) limFilter (𝓝 0) ∧
      (∀ᶠ n in limFilter, (a n).v = Tape.n n / U M n * k) ∧
      (∀ᶠ n in limFilter, (g n).Fits C (a n))

private lemma grows :
    Tendsto (fun n => Real.sqrt (Tape.n n * M.val n * (N n : ℝ) / 2))
      limFilter atTop := by
  refine Real.tendsto_sqrt_atTop.comp <|
    Tendsto.atTop_div_const (by norm_num : (0:ℝ)<2) <|
      tendsto_atTop_mono ?_ Tape.tendsto_n_real
  intro n
  rw [mul_assoc]
  exact le_mul_of_one_le_right (Tape.n_pos_real n).le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast M.pos n) (by exact_mod_cast N_pos n))

lemma grows_U : Tendsto (U M) limFilter atTop :=
  Tape.tendsto_n_real.atTop_mul_atTop₀ (grows M)

lemma tiny : Tendsto (fun n => Tape.n n / U M n) limFilter (𝓝 0) :=
  (grows M).inv_tendsto_atTop.congr fun n => by
    rw [Pi.inv_apply, U, ← div_div, div_self (Tape.n_pos_real n).ne', one_div]

lemma log_U : Tendsto (fun n => Real.log (U M n) / Tape.n n) limFilter (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Tape.tendsto_n_real
  simp only [Function.comp_def, id_eq] at h
  have h' := h.add (((((h.add M.subexp).add (h.const_mul 10)).sub
    (Tape.tendsto_const_div_n (Real.log 2))).div_const 2))
  simp only [mul_zero, add_zero, sub_zero, zero_div] at h'
  refine h'.congr fun n => ?_
  have := Tape.n_pos_real n
  have := M.pos_real n
  have := N_pos n
  rw [U, Real.log_mul, Real.log_sqrt, Real.log_div, Real.log_mul, Real.log_mul,
    N, Nat.cast_pow, Real.log_pow]
  · push_cast
    ring
  all_goals positivity

lemma exists_fine : ∃ C : ℝ, 1 ≤ C ∧ ∀ M : Tape.WeightPlan, ∃ g, Fine M C g := by
  obtain ⟨C,hC,f⟩ := Fan.exists_grid
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨C,hC,fun M => ?_⟩
  have pos : (0:ℝ) < 1/100 := by norm_num
  choose g small fit using fun n => f (min (U M n)⁻¹ (1/100))
    ⟨lt_min (inv_pos.mpr (U_pos ..)) pos, min_le_right ..⟩
  refine ⟨g,hC,?_,?_⟩
  · have h := (Tape.tendsto_const_div_n (Real.log C)).add ((log_U M).const_mul 2)
    rw [mul_zero, add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun n => div_nonneg
        (Real.log_nonneg (by exact_mod_cast (g n).pos)) (Tape.n_pos_real n).le) ?_
    filter_upwards [(grows_U M).inv_tendsto_atTop.eventually (ge_mem_nhds pos)] with n hn
    have hx : ((g n).n : ℝ) ≤ C * U M n ^ 2 := by
      simpa only [min_eq_left (show (U M n)⁻¹ ≤ _ from hn), inv_pow, div_inv_eq_mul]
        using small n
    rw [← mul_div_assoc, ← add_div, ← Real.log_rpow (U_pos ..), Real.rpow_two,
      ← Real.log_mul cp.ne' (pow_ne_zero _ (U_pos ..).ne')]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (g n).pos) hx) (Tape.n_pos_real n).le
  · intro e k he hk
    let a (n : ℕ) : Ap := ⟨min (Tape.n n / U M n * k) (1/100), e, lt_min
      (mul_pos (div_pos (Tape.n_pos_real n) (U_pos ..)) hk) pos,
      he.1, min_le_right .., he.2⟩
    have h := (tiny M).mul_const k
    rw [zero_mul] at h
    have ha : ∀ᶠ n in limFilter, (a n).v = Tape.n n / U M n * k :=
      (h.eventually (ge_mem_nhds pos)).mono fun _ hv => min_eq_left hv
    refine ⟨a,fun _ => rfl,h.congr' (ha.mono fun _ => Eq.symm),ha,?_⟩
    filter_upwards [ha, (Tape.tendsto_n_real.atTop_mul_const hk).eventually
      (eventually_ge_atTop 1)] with n hv hn
    refine fit n _ ((min_le_left ..).trans ?_)
    rw [hv, div_mul_eq_mul_div, ← one_div]
    exact div_le_div_of_nonneg_right hn (U_pos ..).le

lemma modulus (B : OAI.NumberTheory.BSD.RADCOM.Box) (A : Finset Nat.Primes) (w : ℝ) :
    ∃ W : Tape.Modulus, w ≤ W.width ∧ ∀ p ∈ A, ∀ n, p.val ^ layers B n ∣ W.val n := by
  let b : ℕ := 2 * ∏ p ∈ A, p.val
  have hb : 1 < b := Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun p _ => p.prop.pos))
  have hl : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  obtain ⟨k,hk⟩ := exists_nat_gt (max B.h (w / Real.log b))
  obtain ⟨hkh,hkw⟩ := max_lt_iff.mp hk
  have eq (n : ℕ) :
      Real.log ((b ^ (Tape.n n * k) : ℕ) : ℝ) / Tape.n n = k * Real.log b := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, mul_assoc,
      mul_div_cancel_left₀ _ (Tape.n_pos_real n).ne']
  let W : Tape.Modulus := ⟨fun n => b ^ (Tape.n n * k), fun _ => pow_pos
    (lt_trans Nat.zero_lt_one hb) _, _, .of_forall fun n => (eq n).le⟩
  refine ⟨W, ge_of_tendsto' W.tendsto_width (fun n => ?_), fun p hp n => ?_⟩
  · exact ((div_lt_iff₀ hl).mp hkw).le.trans_eq (eq n).symm
  · have hp' : p.val ∣ b := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _
    refine (pow_dvd_pow_of_dvd hp' _).trans (pow_dvd_pow _ (Nat.ceil_le.mpr ?_))
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hkh.le (Tape.n_pos_real _).le

open Rostrum OAI.NumberTheory.RankCircuits

lemma ratio_match (i n : ℕ) (t : ℝ) {H : ℝ} (hH : 0 < H) :
    Tape.n n / U M n * (t/H) * (roomUnit M i n * H) = Tape.n n * (t / rate i) := by
  unfold roomUnit unit
  field_simp [(U_pos M n).ne']

lemma layers_lim (B : OAI.NumberTheory.BSD.RADCOM.Box) :
    Tendsto (fun n => layers B n / (Tape.n n : ℝ)) limFilter (𝓝 B.h) := by
  have h := (Tape.tendsto_const_div_n 1).const_add B.h
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => ?_) (fun n => ?_)
  · rw [le_div_iff₀ (Tape.n_pos_real n), mul_comm]
    exact Nat.le_ceil _
  · rw [div_le_iff₀ (Tape.n_pos_real n), add_mul,
      div_mul_cancel₀ _ (Tape.n_pos_real n).ne', mul_comm]
    exact (Nat.ceil_lt_add_one (mul_nonneg (Tape.n_pos_real n).le B.h_nonneg)).le

private lemma sqU (n : ℕ) :
    U M n ^ 2 = (Tape.n n : ℝ)^2 * (Tape.n n * M.val n * (N n : ℝ) / 2) := by
  rw [U, mul_pow, Real.sq_sqrt (by positivity)]

variable {M} {F : NF} (R : Tape.Request F M) (W : Tape.Modulus)

lemma ceiling_bound {C e : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e) (w : ℝ) :
    R.d.ratio * ceiling R.K C R.B e w ≤ (1+3*e) * R.budget C w := by
  have h : 0 ≤ rdLog R.K + Real.log (2/R.B.ell) :=
    add_nonneg (rdLog_nonneg _) (Real.log_nonneg ((one_le_div R.B.ell_pos).mpr
      (R.B.ell_le.trans (by norm_num))))
  rw [ceiling, Tape.Request.budget, Tape.Request.slope, mul_left_comm (1+3*e),
    ← mul_assoc R.d.ratio]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg R.d.ratio_nonneg R.B.vol_nonneg)
  rw [mul_add (1+3*e)]
  exact add_le_add le_rfl (le_mul_of_one_le_left
    (mul_nonneg (mul_nonneg hC R.B.h_nonneg) h) (by linarith))

def pounds (i n : ℕ) : ℝ := N n * Fintype.card (R.d.idx n) / roomUnit M i n

lemma pound_scale (i n : ℕ) (k : ℝ) :
    pounds R i n * ((Tape.n n : ℝ)^2 * (Tape.n n / U M n * k) / 2) =
      rate i * k * (Fintype.card (R.d.idx n) / (M.val n : ℝ)) := by
  unfold pounds roomUnit unit
  field_simp [(U_pos M n).ne', (rate_pos i).ne', (M.pos_real n).ne']
  rw [sqU]
  ring

variable (ψ : ℕ → Profile R.B.band)

/-- The single slide to repeat in each box row. -/
def slide (i : ℕ) (t H : ℝ) (n : ℕ) (u : ℝ) (a : Ap) (g : Grid) (j : Fin g.n) : Slide where
  tilt := g.tilt j
  ap := a
  d := roomUnit M i n * H
  T := Tape.n n * (t/rate i)
  u := u
  band := R.B.band
  psi := ψ n
  m := layers R.B n
  side := W.val n
  wide := pad g (W.val n)

lemma slide_valid (i : ℕ) {t H z : ℝ} (hH : 0 < H) (hz : t/rate i ≤ z)
    (n : ℕ) {a : Ap} (ha : a.v = Tape.n n / U M n * (t/H)) (g : Grid) (j : Fin g.n) :
    (slide R W ψ i t H n (z * Tape.n n) a g j).Valid where
  slant := g.slanted j
  d := mul_pos (roomUnit_pos ..) hH
  ratio := by dsimp [slide]; rw [ha, ratio_match M i n t hH]
  cap := by dsimp [slide]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right hz (by positivity)
  cover := pad_ge ..
  dvd := pad_dvd ..

/-- Angle payment for clearing, covering all rows. -/
def pay (m : ℝ) (i : ℕ) (t H : ℝ) (n : ℕ) (u : ℝ) (a : Ap) (g : Grid) (j : Fin g.n)
    (o : Offer) : ℝ :=
  pounds R i n * (slide R W ψ i t H n u a g j).fee R.K m o

/-- Upper bound on angular-average payment. -/
def invoice (m C : ℝ) (i : ℕ) (e t H z : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  rate i * (t/H) * (Fintype.card (R.d.idx n) / (M.val n : ℝ)) *
    ((ceiling R.K C R.B e W.width + δ) / m + 256 * z * δ +
      4 * (layers R.B n / (Tape.n n : ℝ)) * (t/rate i) * |(ψ n).error|)

lemma invoice_event {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (hψ : Tendsto (fun n => (ψ n).error) limFilter (𝓝 0))
    {δ : ℕ → ℝ} (hδ : Tendsto δ limFilter (𝓝 0))
    (i : ℕ) {e t H : ℝ} (he : 0 < e) (ht : 0 < t) (hH : 0 < H) (z : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in limFilter,
      invoice R W ψ m C i e t H z n (δ n) ≤
        rate i / m * (t/H) * ((1 + 3*e) * R.budget C W.width) + ε := by
  let b := ceiling R.K C R.B e W.width
  have h := (R.d.tendsto_ratio.const_mul (rate i * (t/H))).mul
    ((((hδ.const_add b).div_const m).add (hδ.const_mul (256*z))).add
      ((((layers_lim R.B).const_mul 4).mul_const (t/rate i)).mul hψ.abs))
  simp only [abs_zero,mul_zero,add_zero] at h
  refine h.eventually (ge_mem_nhds (lt_of_le_of_lt ?_ (lt_add_of_pos_right _ hε)))
  calc
    _ = rate i / m * (t/H) * (R.d.ratio * b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ceiling_bound R hC he.le _)
      (by have := rate_pos i; positivity)

private lemma angle_estimate {k : ℕ} (hk : 0 < k)
    {n v m z b δ : ℝ} (hn : 0 < n) (hm : 0 < m) (hz : 0 < z) (r τ w : ℝ)
    {h d : Fin k → ℝ} (hh : (∑ i, h i) / k ≤ n^2 * v / 2 * (b + δ))
    (hd : (∑ i, d i) / k ≤ n * v * δ) :
    (∑ i, (h i / m + 2 * runup (z*n) * d i + 2 * (r*(n*τ)*v*w))) / k ≤
      n^2 * v / 2 * ((b+δ)/m + 256*z*δ + 4*(r/n)*τ*w) := by
  rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hk).ne',
    Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, add_div, div_right_comm,
    mul_div_assoc (2 * _)]
  unfold runup
  refine (add_le_add (add_le_add (div_le_div_of_nonneg_right hh hm.le)
    (mul_le_mul_of_nonneg_left hd (by positivity))) le_rfl).trans_eq ?_
  rw [mul_add _ (_ + _), mul_add _ (_/m), mul_div_assoc _ _ m]
  congr 1
  · ring
  · field_simp
    ring

lemma pay_estimate {A : Finset Nat.Primes} {c : Camp F M A} {G : Gala c}
    {m C δ : ℝ} (hm : 0 < m)
    (i : ℕ) (t H : ℝ) {z : ℝ} (hz : 0 < z)
    {n : ℕ} {a : Ap} (ha : a.v = Tape.n n / U M n * (t/H))
    {g : Grid} {o : Fin g.n → Offer}
    (terms : Terms G.prizes C δ R.σ R.B W.width (Tape.n n) (layers R.B n) (W.val n) a g o) :
    (∑ j, pay R W ψ m i t H n (z * Tape.n n) a g j (o j)) / g.n ≤
      invoice R W ψ m C i a.eps t H z n δ := by
  unfold pay invoice
  rw [← Finset.mul_sum, mul_div_assoc, ← pound_scale, ← ha, mul_assoc (pounds ..)]
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · exact angle_estimate g.pos (Tape.n_pos_real n) hm hz
      (layers R.B n) (t/rate i) |(ψ n).error| terms.height terms.entropy
  · exact div_nonneg (by positivity) (roomUnit_pos ..).le

end OAI.NumberTheory.BSD.RADCOM.CT.Mast
