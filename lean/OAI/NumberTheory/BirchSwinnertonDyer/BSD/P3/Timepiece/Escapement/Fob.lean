module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Duration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.Unfold


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory
open scoped ENNReal

namespace BSD.P3.Timepiece.Escapement
open P2
variable {p : Nat.Primes}

open Phase WeilGroup

@[ext]
structure Fob (p : Nat.Primes) where
  a : ℝ
  g : WeilGroup p

namespace Fob

def base (p : Nat.Primes) : Fob p := ⟨0,1⟩

instance : Inhabited (Fob p) := ⟨base p⟩

variable (X Y : Fob p)

def shift (w : WeilGroup p) : Fob p := ⟨X.a, X.g * w⟩

def rot (α : ℝ) : Fob p := ⟨X.a-α, X.g⟩

/-- Phase representative in chart X. -/
def rep (φ : Phase p) : TimeAxis :=
  (⟨X.a,1⟩ : TimeAxis) * ((⟨-X.a,1⟩ : TimeAxis) • φ).rep * deck X.g

@[fun_prop] lemma measurable_rep : Measurable X.rep := by
  unfold rep
  fun_prop

@[simp] lemma of_rep (φ : Phase p) : of p (X.rep φ) = φ := by
  rw [rep, of_mul_deck, ← smul_of, Phase.of_rep, ← mul_smul]
  have : (⟨X.a,1⟩ : TimeAxis) * ⟨-X.a,1⟩ = 1 := by ext <;> simp
  rw [this, one_smul]

/-- Lower time endpoint. -/
def start : ℝ := X.a + X.g.deg * period p

lemma rep_t_mem (φ : Phase p) :
    (X.rep φ).t ∈ Ico X.start (X.start + period p) := by
  obtain ⟨h,k⟩ := time_mem ((⟨-X.a,1⟩ : TimeAxis) • φ)
  simp [rep, start]
  constructor <;> linarith

lemma rep_t (φ : Phase p) : (X.rep φ).t = timeFrom X.start φ := by
  simpa using (timeFrom_of_eq (X.rep_t_mem φ)).symm

lemma rep_base (φ : Phase p) : (base p).rep φ = φ.rep := by
  have : (⟨0,1⟩ : TimeAxis) = 1 := rfl
  simp [base, rep, this]

lemma rep_shift (w : WeilGroup p) (φ : Phase p) :
    (X.shift w).rep φ = X.rep φ * deck w := by
  simp [shift, rep, mul_assoc]

lemma wind_smul (φ ψ : Phase p) (w : WeilGroup p) :
    (X.rep φ * deck w / Y.rep ψ) • ψ = φ := by
  conv_lhs => rhs; rw [← Y.of_rep ψ]
  rw [smul_of, div_mul_cancel, of_mul_deck, of_rep]

lemma smul_eq_iff (φ ψ : Phase p) (z : TimeAxis) :
    z • ψ = φ ↔ ∃ w : WeilGroup p, z = X.rep φ * deck w / Y.rep ψ := by
  conv_lhs => rw [eq_comm, ← X.of_rep φ, ← Y.of_rep ψ, smul_of, of_eq]
  exact exists_congr fun _ => by rw [div_eq_mul_inv, eq_mul_inv_iff_mul_eq]

lemma passage (ψ : Phase p) {H : TimeAxis → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H z =
      ENNReal.ofReal (period p) * ∫⁻ φ, ∫⁻ w : WeilGroup p, H (X.rep φ * deck w / Y.rep ψ) := by
  rw [← lintegral_mul_right_eq_self H (Y.rep ψ)⁻¹,
    ← lintegral_unfold p (f := fun z => H (z * (Y.rep ψ)⁻¹)) (hH.comp (measurable_id.mul_const (Y.rep ψ)⁻¹)),
    scaled, lintegral_smul_measure, smul_eq_mul]
  refine congrArg (_ * ·) (lintegral_congr fun φ => ?_)
  obtain ⟨v,e⟩ := of_eq.mp ((Phase.of_rep φ).trans (X.of_rep φ).symm)
  rw [← lintegral_mul_left_eq_self _ v]
  simp [e, mul_assoc, div_eq_mul_inv]

/-- Pointwise rate. -/
def dot (φ : Phase p) : ℝ := period p / (X.rep φ).R

@[fun_prop] lemma measurable_dot : Measurable X.dot := by
  unfold dot TimeType.R
  fun_prop

lemma dot_pos (φ : Phase p) : 0 < X.dot φ :=
  div_pos (period_pos p) (X.rep φ).R_pos

lemma dot_mem (φ : Phase p) :
    X.dot φ ∈ Ioc (period p / Real.exp (X.start + period p)) (period p / Real.exp X.start) :=
  ⟨div_lt_div_of_pos_left (period_pos p) (Real.exp_pos _) (Real.exp_lt_exp.mpr (X.rep_t_mem φ).2),
   div_le_div_of_nonneg_left (period_pos p).le (Real.exp_pos _)
     (Real.exp_le_exp.mpr (X.rep_t_mem φ).1)⟩

lemma dot_memLp : MemLp X.dot ∞ volume :=
  MemLp.of_bound X.measurable_dot.aestronglyMeasurable _ (ae_of_all _ fun φ =>
    (Real.norm_of_nonneg (X.dot_pos φ).le).trans_le (X.dot_mem φ).2)

/-- Rate: duration corresponding to unit width in this chart. -/
def rate : Duration p := X.dot_memLp.toLp X.dot

lemma rate_ae : X.rate =ᵐ[volume] X.dot := X.dot_memLp.coeFn_toLp

lemma rate_nonneg : 0 ≤ X.rate :=
  Duration.nonneg_iff.mpr (X.rate_ae.mono fun φ e => e.symm ▸ (X.dot_pos φ).le)

/-- Total duration of unit width. -/
def weight : ℝ := ∫ φ, X.dot φ

lemma weight_pos : 0 < X.weight :=
  integral_pos_iff_support_of_nonneg (fun φ => (X.dot_pos φ).le) (X.dot_memLp.integrable le_top)
    |>.mpr (by
        have : Function.support X.dot = univ := eq_univ_of_forall fun φ => (X.dot_pos φ).ne'
        rw [this]
        simp)

@[simp] lemma mass_rate : mass X.rate = X.weight := integral_congr_ae X.rate_ae

lemma deck_R (w : WeilGroup p) : (deck w).R = (p : ℝ) ^ w.deg := by
  rw [TimeType.R, deck_t, period, ← Real.log_zpow, Real.exp_log]
  exact zpow_pos (by exact_mod_cast p.2.pos) _

lemma dot_shift (w : WeilGroup p) (φ : Phase p) :
    (X.shift w).dot φ = X.dot φ / (p : ℝ) ^ w.deg := by
  rw [dot, rep_shift, TimeType.mul_R, deck_R, dot, div_div]

lemma rate_shift (w : WeilGroup p) :
    (X.shift w).rate = ((p : ℝ) ^ w.deg)⁻¹ • X.rate := by
  apply Lp.ext
  filter_upwards [(X.shift w).rate_ae, X.rate_ae, Lp.coeFn_smul (((p : ℝ)^w.deg)⁻¹) X.rate]
    with φ h k e
  rw [h,e,Pi.smul_apply,k,dot_shift,smul_eq_mul,div_eq_inv_mul]

lemma weight_shift (w : WeilGroup p) :
    (X.shift w).weight = X.weight / (p : ℝ)^w.deg := by
  rw [← mass_rate, rate_shift, Duration.mass_smul, mass_rate, div_eq_inv_mul]

lemma dot_base (φ : Phase p) :
    (base p).dot φ = period p * Real.exp (-φ.time) := by
  rw [dot, rep_base, TimeType.R, Phase.rep_t, div_eq_mul_inv, Real.exp_neg]

lemma weight_base (p : Nat.Primes) :
    (base p).weight = 1 - (p : ℝ)⁻¹ := by
  rw [weight]
  simp_rw [dot_base]
  rw [integral_const_mul, ← integral_map measurable_time.aemeasurable
      (f := fun t => Real.exp (-t)) (by fun_prop),
    measurePreserving_time.map_eq, uniform, integral_smul_measure, zero_add,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (period_pos p).le,
    smul_eq_mul, mul_inv_cancel_left₀ (period_pos p).ne',
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (period_pos p).le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -Real.exp (-t))]
  · have hp : 0 < (p : ℝ) := by exact_mod_cast p.2.pos
    simp [Real.exp_neg,period,Real.exp_log hp,sub_eq_add_neg,add_comm]
  · intro x _
    simpa using! ((hasDerivAt_id' x).neg.exp.neg)
  · exact (Real.continuous_exp.comp continuous_id.neg).intervalIntegrable _ _

@[simp] lemma base_a (p : Nat.Primes) : (base p).a = 0 := rfl
@[simp] lemma base_g (p : Nat.Primes) : (base p).g = 1 := rfl

@[simp] lemma shift_a (w : WeilGroup p) : (X.shift w).a = X.a := rfl
@[simp] lemma shift_g (w : WeilGroup p) : (X.shift w).g = X.g*w := rfl
@[simp] lemma rot_a (α : ℝ) : (X.rot α).a = X.a - α := rfl
@[simp] lemma rot_g (α : ℝ) : (X.rot α).g = X.g := rfl

lemma shift_shift (w v : WeilGroup p) : (X.shift w).shift v = X.shift (w*v) :=
  Fob.ext rfl (mul_assoc ..)

lemma rot_rot (α β : ℝ) : (X.rot α).rot β = X.rot (α+β) :=
  Fob.ext (sub_sub ..) rfl

@[simp] lemma shift_one : X.shift 1 = X := Fob.ext rfl (mul_one _)

@[simp] lemma rot_zero : X.rot 0 = X := Fob.ext (sub_zero _) rfl

lemma shift_rot (α : ℝ) (w : WeilGroup p) :
    (X.rot α).shift w = (X.shift w).rot α := rfl

lemma mass_cut_rate {U : Set (Phase p)} (hU : MeasurableSet U) :
    mass (Duration.cut U X.rate) = ∫ φ in U, X.dot φ := by
  rw [Duration.mass_eq, ← integral_indicator hU]
  exact integral_congr_ae ((Duration.cut_ae hU X.rate).trans X.rate_ae.indicator)

end Fob

variable (X Y : Fob p)

/-- Thickness in first-chart absolute units on arrow from ψ to φ,
wind labeled by w. -/
def strength (E : Seam) (φ ψ : Phase p) (w : WeilGroup p) : ℝ :=
  (X.rep φ).R * E (X.rep φ * deck w / Y.rep ψ)

lemma strength_transpose (E : Seam) (φ ψ : Phase p) (w : WeilGroup p) :
    strength Y X E.transpose ψ φ w⁻¹ =
      (p : ℝ)^w.deg * strength X Y E φ ψ w := by
  have inv : Y.rep ψ * deck w⁻¹ / X.rep φ = (X.rep φ * deck w / Y.rep ψ)⁻¹ := by
    simp [div_eq_mul_inv, mul_assoc]
  rw [strength, strength, inv, Seam.toProfile_transpose, Profile.transpose_inv,
    TimeType.div_R, TimeType.mul_R, Fob.deck_R,
    ← mul_assoc, mul_div_cancel₀ _ (Y.rep ψ).R_ne_zero]
  ring

lemma strength_shift (u v : WeilGroup p) (E : Seam) (φ ψ : Phase p) (w : WeilGroup p) :
    strength (X.shift u) (Y.shift v) E φ ψ w =
      (p : ℝ)^u.deg * strength X Y E φ ψ (u*w/v) := by
  rw [strength, strength, Fob.rep_shift, Fob.rep_shift, TimeType.mul_R, Fob.deck_R,
    mul_comm (X.rep φ).R]
  simp [div_eq_mul_inv,mul_assoc]

lemma strength_mono {E F : Seam} (h : E ≤ F) (φ ψ : Phase p) (w : WeilGroup p) :
    strength X Y E φ ψ w ≤ strength X Y F φ ψ w :=
  mul_le_mul_of_nonneg_left (h _) (TimeType.R_pos _).le

@[simp] lemma strength_zero (φ ψ : Phase p) (w : WeilGroup p) :
    strength X Y 0 φ ψ w = 0 := mul_zero _

@[simp] lemma strength_add (E F : Seam) (φ ψ : Phase p) (w : WeilGroup p) :
    strength X Y (E+F) φ ψ w = strength X Y E φ ψ w + strength X Y F φ ψ w :=
  mul_add ..

@[simp] lemma strength_smul (a : ℝ) (E : Seam) (φ ψ : Phase p) (w : WeilGroup p) :
    strength X Y (a • E) φ ψ w = a * strength X Y E φ ψ w :=
  mul_left_comm ..

lemma strength_nonneg {E : Seam} (h : 0 ≤ E) (φ ψ : Phase p) (w : WeilGroup p) :
    0 ≤ strength X Y E φ ψ w := by simpa using strength_mono X Y h φ ψ w

/-- Thickness comparison on all arrows between two phases. -/
lemma strength_le_iff (E F : Seam) (φ ψ : Phase p) :
    (∀ w, strength X Y E φ ψ w ≤ strength X Y F φ ψ w) ↔
      ∀ z : TimeAxis, z • ψ = φ → E z ≤ F z := by
  simp_rw [strength, mul_le_mul_iff_right₀ (X.rep φ).R_pos]
  constructor
  · intro h z hz
    obtain ⟨w,rfl⟩ := (X.smul_eq_iff Y φ ψ z).mp hz
    exact h _
  · exact fun h w => h _ (X.wind_smul Y φ ψ w)

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
