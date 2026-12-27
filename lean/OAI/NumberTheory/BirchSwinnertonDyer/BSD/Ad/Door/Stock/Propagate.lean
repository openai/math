module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Case
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius.Root

/-!
# Propagating arithmetic radius in a tower

Put together:
* Euler weights: the coefficients of branch jets
* Stock quadratic propagation
* Dyadic radius via Gauss norms
* Arithmetic at each level (and initializing the propagation)

`budget`: total slope cost log-linear in tower size, measured in
base units (ramification-normalized).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock
open Filter _root_.Topology Topology Laurent Radius

variable {B : Latch} {t : Tip B.U} (S : Stock B t) (V : Visit B t)

private lemma eventually_analytic :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ s, AnalyticAt ℂ (S.verse V s) z := by
  cases V with
  | city p =>
    exact ((S.page_bud p).eventually.filter_mono nhdsWithin_le_nhds).mono
      fun _ h => h.analytic
  | cusp =>
    have h : ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖^(S.size:ℕ) < t.radius :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (by simpa using t.radius_pos)
    filter_upwards [eventually_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds]
      with z hn hz s using S.verse_cusp_analytic s hn hz

private lemma euler_verse (s) :
    let e := (S.ram V : ℕ)
    euler (S.verse V s) =ᶠ[𝓝[≠] 0]
      (e:ℂ) • shift e (S.verse V (S.X.D s)) := by
  intro e
  have hz : deriv (S.verse V S.X.z) =ᶠ[𝓝[≠] 0]
      deriv (fun z => V.center + z^e) := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr (S.page_z V),
      eventually_mem_nhdsWithin] with z hz hn
    rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hn)] at hz
    exact EventuallyEq.deriv_eq hz
  filter_upwards [hz,S.eventually_analytic V] with z hz ha
  have h := S.X.deriv_lift (S.page V) z (fun s => (ha s).differentiableAt)
    (by intro; simp only [S.page_C,deriv_const]) s
  rw [euler,shift,zpow_one]
  change deriv (S.verse V s) z = S.verse V (S.X.D s) z * deriv (S.verse V S.X.z) z at h
  rw [h,hz,deriv_const_add,(hasDerivAt_pow e z).deriv,
    Pi.smul_apply,smul_eq_mul,shift,zpow_natCast,
    show z^e = z*z^(e-1) by rw [← pow_succ', Nat.sub_add_cancel (S.ram V).pos]]
  ring

private lemma coeff_D (s) (n : ℤ) :
    let e := (S.ram V:ℕ)
    coeff (n-e) (S.verse V (S.X.D s)) =
      ((n:ℂ)/e) * coeff n (S.verse V s) := by
  intro e
  have h := coeff_congr n (S.euler_verse V s)
  rw [coeff_euler (S.verse_mero ..), map_smul, coeff_shift', smul_eq_mul] at h
  have he : (e:ℂ) ≠ 0 := by exact_mod_cast (S.ram V).ne_zero
  rw [div_mul_eq_mul_div,eq_div_iff he,mul_comm]
  exact h.symm

lemma coeff_staff (s) (j : ℕ) (n : ℤ) :
    let e := (S.ram V:ℕ)
    coeff (n-e*j) (S.staff V s j) =
      Ring.choose ((n:ℂ)/e) j * coeff n (S.verse V s) := by
  intro e
  induction j with
  | zero => simp [S.staff_zero]
  | succ j ih =>
    rw [S.staff_eq,map_smul,smul_eq_mul] at ih ⊢
    rw [Function.iterate_succ_apply',Int.natCast_succ,mul_add,mul_one,
      ← sub_sub,S.coeff_D]
    have he : (e:ℂ) ≠ 0 := by exact_mod_cast (S.ram V).ne_zero
    rw [Nat.factorial_succ]; push_cast
    have hj : (j:ℂ)+1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
    rw [mul_inv, mul_assoc, inv_mul_eq_iff_eq_mul₀ hj,
      mul_left_comm, ih, ← mul_assoc _ (Ring.choose _ (j+1)), choose_next,
      sub_div, mul_div_cancel_left₀ _ he]
    ring

lemma H_staff (s j) :
    let e := (S.ram V:ℕ)
    H e j (S.verse V s) =ᶠ[𝓝[≠] 0] shift (e*j) (S.staff V s j) := by
  intro e
  refine coeff_ext (mero_H (S.verse_mero ..) ..) (mero_shift (S.staff_mero ..) _) fun n => ?_
  rw [coeff_H (S.verse_mero ..), coeff_shift', S.coeff_staff]

private lemma primitive_one {q : ℕ} (hq : 0 < q) :
    IsPrimitiveRoot (qexp ((q:ℂ)⁻¹)) q := by
  have h : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · rw [← qexp_nat_mul, mul_inv_cancel₀ h,qexp_one]
  · intro l hl
    rw [← qexp_nat_mul, ← qexp_zero, qexp_eq] at hl
    obtain ⟨n,hn⟩ := hl
    rw [zero_add, ← div_eq_mul_inv,div_eq_iff h,mul_comm] at hn
    have h' : (q:ℤ) ∣ (l:ℤ) := ⟨n,by exact_mod_cast hn⟩
    exact_mod_cast h'

variable {S} {T : Stock B t} {q : ℕ}

private lemma rotate (he : (S.ram V:ℕ) = (T.ram V:ℕ)*q) (hq : 0 < q) (s) (i : ℕ) :
    ∃ m : ℕ, S.verse V (S.deck (S.whirl T^m) s) =ᶠ[𝓝[≠] 0]
      fun z => S.verse V s (z * qexp ((q:ℂ)⁻¹)^i) := by
  cases V with
  | city =>
    simp [ram] at he
    subst q
    exact ⟨0,by simp [S.deck_one]⟩
  | cusp =>
    simp only [ram] at he
    refine ⟨i,?_⟩
    have h := S.verse_turn s (i * (q:ℂ)⁻¹) ((T.size:ℕ)*i) (by
      have : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      rw [he]; push_cast; field_simp)
    rw [zpow_mul,zpow_natCast,zpow_natCast, ← inv_pow,qexp_nat_mul] at h
    exact h.symm

open Real

lemma Over.ram_dvd (h : S.Over T) :
    (T.ram V:ℕ) ∣ (S.ram V:ℕ) := by
  cases V
  · exact dvd_refl _
  · exact h.dvd

private lemma push {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v)
    (h : S.Over T) (a : ℝ)
    (ht : ∀ y, Bounded v (a / (T.ram V:ℕ)) (T.verse V y))
    (s) :
    Bounded v ((a + log S.size.val * ((T.ram V:ℕ) * loss v / log 2)) / (S.ram V:ℕ))
      (S.verse V s) := by
  obtain ⟨q,he⟩ := h.ram_dvd V
  have hq : 0 < q := Nat.pos_of_mul_pos_left (he ▸ (S.ram V).pos)
  have hl : 0 < log 2 := log_pos (by norm_num)
  let rate b := (a + b * ((T.ram V:ℕ) * loss v / log 2)) / (S.ram V:ℕ)
  refine h.propagate (fun b s => Bounded v (rate b) (S.verse V s)) ?_ ?_ ?_ ?_ s
  · intro a b _ hab s hs
    refine hs.mono ?_
    have := loss_nonneg hv
    unfold rate; gcongr
  · intro b _ s w hp hm
    refine (((hp.add hv hm).smul (2:ℂ)⁻¹).congr ?_)
    rw [← S.verse_add,show s+w+(s-w) = s+s by abel, S.verse_add,
      ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · intro s y h
    rw [show rate 0 = a / (T.ram V:ℕ) / q by simp [rate,he,div_div]]
    exact ((ht y).comp_pow hq).congr (S.verse_of_eval V T s y h q he).symm
  · intro b _ s h
    rw [show rate (b + log 2) = rate b + loss v / q by
      unfold rate; rw [he, Nat.cast_mul]; field_simp; ring]
    choose m hm using rotate V he hq s
    let r i := S.deck (S.whirl T ^ m i) s
    refine dyadic hv (S.verse_mero ..) hq (primitive_one hq) (S.ram V).pos
      (fun i => S.verse V (r i)) hm (fun i j k => ?_)
    suffices Bounded v (rate b)
        (S.verse V (r i) * shift ((S.ram V:ℕ)*j) (S.staff V (r k) j)) from
      this.congr (EventuallyEq.rfl.mul (S.H_staff V (r k) j).symm)
    rw [mul_shift,S.staff_eq,mul_smul_comm, ← S.verse_mul]
    exact ((h j (m i) (m k)).smul _).shift _

abbrev weight (S : Stock B t) := 1 + log S.size.val

lemma log_nonneg_size (S : Stock B t) : 0 ≤ log S.size.val :=
  Real.log_nonneg (by exact_mod_cast S.size.pos)

lemma weight_one (S : Stock B t) : 1 ≤ S.weight := le_add_of_nonneg_right S.log_nonneg_size

/-- Arithmetic coefficient bounds for all regular functions on all
levels, with slope in base units linear in log level size, and intercept
depending on level and function. -/
lemma budget (T : Stock B t) :
    ∀ᶠ b : Bill in atTop, ∀ (S : Stock B t), S.Over T →
    ∀ a ≥ S.weight • b, ∀ s,
      ∃ c, 0 ≤ c ∧ Paid (((S.ram V:ℕ):ℝ)⁻¹ • a) c (S.verse V s) := by
  obtain ⟨w,hw,harch⟩ := arch_budget V
  obtain ⟨u,ht⟩ := (T.verse_funded V).exists
  let d : ℝ := (T.ram V:ℕ)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_ge_atTop (w • spike),
    eventually_ge_atTop (d • u),
    eventually_ge_atTop ((d*2/log 2) • duty 2)] with b hb hu' hl S h a ha s
  obtain ⟨_,hs⟩ := (S.verse_funded V).exists
  refine paid_of_bounded (hs s) ((S.hush_verse V).mono fun _ h => h s) fun v g => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  have hav : b v + log S.size.val * b v ≤ a v := by
    simpa [weight,add_mul] using ha v
  cases v with
  | infinite v =>
    have hb' : w ≤ b (.infinite v) := by simpa using hb (.infinite v)
    have hwa := (hb'.trans <| le_add_of_nonneg_right (mul_nonneg S.log_nonneg_size
      (hw.trans hb'))).trans hav
    exact (harch S s v g).mono (by gcongr)
  | finite v =>
    have hy y : Bounded (cash (.finite v) g) (b (.finite v) / d) (T.verse V y) :=
      ((ht y).bounded v g).mono ((le_div_iff₀' hd).mpr (hu' (.finite v)))
    have hrate : d * loss (cash (.finite v) g) / log 2 ≤ b (.finite v) := by
      refine le_trans ?_ (hl (.finite v))
      rw [Finsupp.smul_apply,smul_eq_mul,duty_fin _ _ g,loss,Nat.cast_ofNat]
      exact le_of_eq (by ring)
    refine (push V (cash_nonarch v g) h _ hy s).mono ?_
    refine div_le_div_of_nonneg_right (le_trans ?_ hav) (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrate S.log_nonneg_size)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock
