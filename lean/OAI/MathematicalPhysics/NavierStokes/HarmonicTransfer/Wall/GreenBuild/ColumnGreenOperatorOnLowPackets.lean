module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.KeyComponentsOfSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Heat.DuhamelOperatorOnEmissionSlab
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Column Green operator on low packets at either width

Paper II A12. We apply the scalar Green operators label by label,
including at angular frequencies of either sign. For exact reality
we choose conjugate operators at opposite frequencies. An improved
earlier-time spatial rate is propagated by an elementary bootstrap
using the equation itself.

This gives `lower`, `lower_response` and `lower_eq` for use in
`GreenBuild`: for one world or normalized difference (`Input`)
we project to the width-dependent low labels and solve the column
equation exactly there. We also set up `mass`, the diagonal
normalization by the reference wall area on the mean and the
angular multiplier on the rest (i.e., inverse inertia).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wall.GreenBuild

open Analysis.AsymptoticField Packet Heat Set
open scoped FastPack

@[expose] public section

variable [Scale]

abbrev Region := Set (𝓡 × 𝓡)
abbrev Bound (x : Skt) (s : Region) (r : ℝ) := WOver x tWeight s (.const r)

structure Input (w : Width) (f : Skt) : Prop where
  good : Good w f
  size : Bound f univ (hrad 0.02)
  mid : Bound f Mid (hrad (-0.05))
  far : Bound f Far (prad (-0.01))

def lowProj (w : Width) : Skt →L[𝓒] Skt := Pack.partL _ (fun i => w.κ i = 0)

/-- Estimates shared by low and high responses. -/
structure Response (w : Width) (x : Skt) : Prop where
  good : Good w x
  size : Bound x univ (hrad (-0.04))
  m0 : Bound (w0 x) univ (hrad (-1.04))
  m1 : Bound (dz (w0 x)) univ (hrad (-2.04))
  m2 : Bound (dz (dz (w0 x))) univ (hrad (-3.04))
  pane_dry : w = .narrow → Bound (pane x) univ (hrad (-3.97))
  pane1 : Bound (dz (pane x)) univ (hrad (-2.04))

/-! ## Normalization -/

open BankPopBounds
variable [KPop] [DPop]

abbrev coeff : 𝓡 := S / (2 * MW)

def symbol (i : Label) : 𝓒 :=
  if Label.m i = 0 then MW else -(algebraMap 𝓡 𝓒 (1 / 2) * Label.am i)

lemma star_symbol (i : Label) : symbol (-i) = star (symbol i) := by
  by_cases hi : Label.m i = 0 <;> simp [symbol, hi]

variable [BankPopBounds]

lemma MW_ne : MW ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_MW]; exact one_ne_zero)
lemma norm_coeff : ‖coeff‖ = ‖S‖ := by
  rw [coeff, norm_div, norm_mul, norm_MW]
  tfast

lemma coeff_ne : coeff ≠ 0 := div_ne_zero (cpowN_pos _).ne' (mul_ne_zero (by norm_num) MW_ne)

lemma norm_symbol (i : Label) : ‖symbol i‖ = 1 := by
  unfold symbol
  split
  · simpa using norm_MW
  · rw [norm_neg, norm_mul, norm_algebraMap', Label.norm_am_eq ‹_›]
    tfast

def mass : Skt →L[𝓒] Skt := Pack.scale symbol (fun i => (norm_symbol i).le)

def imass : Skt →L[𝓒] Skt := Pack.scale (fun i => (symbol i)⁻¹)
  (fun i => by simp [norm_symbol] : ∀ i, ‖(symbol i)⁻¹‖ ≤ 1)

lemma mass_apply (x : Skt) (i) : mass x i = symbol i • x i := rfl

end

namespace Low

variable [Scale] {w : Width} {f x : Skt}

def Pure (w : Width) (f : Skt) : Prop := ∀ i, w.κ i ≠ 0 → f i = 0

structure Given (w : Width) (f : Skt) : Prop extends Input w f where
  low : Pure w f

lemma given (h : Input w f) : Given w (lowProj w f) where
  good := h.good.part (by simp)
  low i hi := by
    classical
    change f.part (fun i => w.κ i = 0) i = 0
    simp [hi]
  size := h.size.part _
  mid := h.mid.part _
  far := h.far.part _

lemma low_label {i : Label} (hi : w.κ i = 0) : i.low :=
  Label.ω_eq_zero.mp (norm_le_zero_iff.mp ((w.norm_ω_le_κ i).trans (by simp [hi])))

lemma bound_low (h : Pure w x) {r : ℝ} (hx : ‖x‖ ≤ r) : Bound x univ r := by
  intro a ha _
  refine WAt.of_no_K hx fun i hi => ?_
  rw [h i (fun h => (low_label h).not_isK hi), TrigonometricField.zero_apply]

lemma low_dz (h : Pure w x) : Pure w (dz x) := fun i hi => by rw [dz, pd_apply, h i hi, map_zero]

lemma low_mean (h : Pure w x) : Pure w (mean x) := fun i hi => by simp [mean_apply, h i hi]
lemma low_pane (h : Pure w x) : Pure w (pane x) := fun i hi => by simp [pane_apply, h i hi]

lemma pane_narrow (h : Pure .narrow x) : pane x = 0 := by
  refine Pack.ext fun i => ?_
  by_cases hi : i = 0
  · simp [hi, pane_apply]
  · simp [pane_apply, h i (by simpa)]

lemma w0_eq (h : Pure w x) : w0 x = dz (mean x) := by
  refine Pack.ext fun i => ?_
  rw [w0, mean_apply, red_apply, dz, pd_apply, mean_apply]
  by_cases hi : w.κ i = 0
  · rw [(low_label hi).cr_eq, inv_one]
    split <;> simp [TrigonometricField.dz]
  · simp [h i hi]

/-! ## Choosing the heat model and applying Second.solve -/

def d (i : Label) : ℕ := if Label.m i = 0 then 2 else 1

omit [Scale] in
lemma d_cases (i) : d i = 2 ∨ d i = 1 := by unfold d; split <;> simp

omit [Scale] in
lemma pos (i) : 0 < d i := by have := d_cases i; omega

def wv (i : Label) : ℝ :=
  if d i = 2 then ‖H‖⁻¹ else ‖H‖⁻¹ ^ 2

lemma wp (i) : 0 < wv i := by unfold wv; split <;> tfast

lemma slow_in (hf : Given w f) (i : Label) : slow w.tRate (f i) := by
  refine ⟨Time.le_sig.trans w.sig_le_tRate,
    lt_of_lt_of_le (b := ‖Om‖⁻¹) (by tfast) (inv_anti₀ w.tRate_pos w.tRate_le), ?_⟩
  by_cases hi : w.κ i = 0
  · simpa [Frame.et_base, TrigonometricField.tenv_zero_freq
      (low_label hi).ω_eq] using (hf.good.macro.t i).rate
  · rw [hf.low i hi]
    exact TrigonometricField.Rate.zero

open HarmonicTransfer.Frame

lemma mom_z (u : TrigonometricField slab) (j) :
    mom j u = ((-cI) ^ j) • TrigonometricField.pdn ez j u := by
  rw [ez_base, mom_def]
  rfl

variable [KPop] [DPop]

/-- Absolute mass factor; times `coeff` this gives squared speed. -/
def μ (i : Label) : 𝓡 :=
  if Label.m i = 0 then MW else (1 / 2) * ((|Label.m i| : ℤ) : 𝓡)

lemma mass_sign (i : Label) :
    symbol i = if Label.m i = 0 then (μ i : 𝓒) else -(μ i : 𝓒) := by
  unfold μ symbol
  split
  · rfl
  · rw [map_mul, map_intCast]; rfl

def c (i : Label) :=
  if Label.m i < 0 then -csqrt (μ i * coeff) else csqrt (μ i * coeff)

lemma c_neg (i : Label) : c (-i) = c i * (-1) ^ d i := by
  simp only [c, d, μ, map_neg, abs_neg, neg_eq_zero, neg_lt_zero]
  split_ifs <;> (first | omega | simp)

open BankPopBounds
variable [BankPopBounds]

lemma c_sq (i : Label) : c i ^ 2 = μ i * coeff := by
  have hm : 0 < MW := by
    rw [← sub_lt_self_iff (1/2)]
    apply col_lt (by norm_num)
    rw [norm_sub_rev]
    exact MW_le.trans_lt (by tfast)
  have hc : 0 ≤ coeff := div_nonneg (cpowN_pos _).le (by positivity)
  have hu : 0 ≤ μ i := by unfold μ; split <;> positivity
  unfold c
  split
  · rw [neg_sq, sq_csqrt (mul_nonneg hu hc)]
  · exact sq_csqrt (mul_nonneg hu hc)

lemma norm_c (i) : ‖c i‖ ^ 2 = ‖S‖ := by
  have n := norm_symbol i
  rw [mass_sign] at n
  have hu : ‖μ i‖ = 1 := by split at n <;> simpa using n
  rw [← norm_pow, c_sq, norm_mul, hu, norm_coeff, one_mul]

lemma speed (i) : 1 ≤ ‖emissionTimescale‖ * ‖c i‖ * wv i ^ d i := by
  rw [← Real.sqrt_sq (norm_nonneg (c i)), norm_c]
  unfold wv
  rcases d_cases i with h | h <;> rw [h] <;> tfast

/-- Diagonal CLM even on arbitrary packets (the equation solved will use
the low-frequency restriction). -/
def act : Skt →L[𝓒] Skt :=
  Pack.diag (fun i => Second.solve (pos i) (c i)) (sq_nonneg ‖emissionTimescale‖) (fun i f => by
    simpa [mom_zero] using
      Second.estimate (pos i) (wp i) (speed i) le_rfl f
        (Q := ‖f‖) (by simp) (fun _ _ _ _ => TrigonometricField.norm_apply_le ..)
        0 (by have := pos i; omega))

lemma act_apply (f : Skt) (i : Label) :
    act f i = Second.solve (pos i) (c i) (f i) := rfl

lemma zero (hf : Given w f) :
    Pure w (act f) := fun i hi => by rw [act_apply, hf.low i hi, map_zero]

lemma slow_out (hf : Given w f) (i : Label) :
    slow w.tRate (act f i) :=
  Second.rate_time (pos i) _ (slow_in hf i)

lemma bound (hf : Given w f)
    (i : Label) (j) (hj : j < 2 * d i) :
    ‖TrigonometricField.pdn ez j (act f i)‖ ≤ hrad (-0.04) * wv i ^ j := by
  suffices h : ‖mom j (act f i)‖ ≤ _ by simpa [mom_z, norm_smul] using h
  rw [act_apply]
  refine (Second.estimate (pos i) (wp i) (speed i)
    (show 0 ≤ hrad 0.25 from (Real.exp_pos _).le) (f i)
    (Q := hrad (-0.05)) ?_ ?_ j hj).trans ?_
  · refine (mul_le_mul_of_nonneg_left ((Pack.norm_apply_le ..).trans hf.size.norm_const)
      (mul_nonneg (Real.exp_pos _).le (wp i).le)).trans ?_
    unfold wv; split <;> tfast
  · intro t ht z hz
    have h : (t, z) ∈ Mid := by simpa [Mid, z_base] using hz
    simpa only [Cost.eval_const] using hf.mid.plain (t, z) ⟨ht, trivial⟩ h i
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by tfast) (pow_nonneg (wp i).le _)

lemma pde (hf : Given w f) (i : Label) :
    TrigonometricField.pdn et 2 (act f i) - c i ^ 2 • mom (2 * d i) (act f i) = f i := by
  rw [TrigonometricField.pdn_succ, TrigonometricField.pdn_one, et_base]
  exact Second.pde (pos i) _ (slow_in hf i)

/-- Local rate bootstrap in z. Recovers the stronger spatial rate in the era
without requiring an extension or a cutoff at this boundary. -/
lemma era (hf : Given w f)
    (i : Label) (hi : w.κ i = 0) :
    TrigonometricField.Rate ez (fun x => eraRate w (t x)) (act f i) := by
  set X := act f i
  have ht : TrigonometricField.Rate et (fun _ => w.tRate) X := by
    rw [et_base]
    exact (slow_out hf i).2.2
  refine ⟨hrad 0.02, fun x hx j => ?_⟩
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    rcases lt_or_ge j (2 * d i) with hj | hj
    · refine ((TrigonometricField.norm_apply_le ..).trans (bound hf i j hj)).trans ?_
      refine mul_le_mul (by tfast) (pow_le_pow_left₀ (wp i).le
        (le_trans ?_ (eraRate_lower ..)) _) (pow_nonneg (wp i).le _)
        (Real.exp_pos _).le
      unfold wv; split <;> tfast
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 * d i := ⟨_, (Nat.sub_add_cancel hj).symm⟩
    set A := hrad 0.02 * eraRate w (t x) ^ k
    have hA : 0 ≤ A :=
      mul_nonneg (Real.exp_pos _).le (pow_nonneg (eraRate_pos ..).le _)
    -- Interpolate in t on the lower-order spatial derivative.
    have hk : TrigonometricField.RateAt et w.tRate (TrigonometricField.pdn ez k X) x A := by
      refine (ht.pdn (Panel.rate_tRate w) ez k).promote (Panel.rate_tRate w) hx ?_
      intro a ha hy
      have e : eraRate w (t (x + a • et)) = eraRate w (t x) := by
        refine eraRate_shift w ?_
        have h : w.tRate⁻¹ ≤ ‖emissionTimescale‖ := by
          cases w <;> tfast
        simpa using ha.trans_le h
      simpa only [e] using ih k (by have := pos i; omega) _ hy
    have hfz : ‖TrigonometricField.pdn ez k (f i) x‖ ≤ A := by
      have hz := (hf.good.macro.z i).era
      rw [TrigonometricField.zenv_zero_freq hi] at hz
      exact (hz.rateAt (Panel.rate_eraRate w) hx k).trans (mul_le_mul_of_nonneg_right
        ((Pack.norm_apply_le ..).trans hf.size.norm_const) (pow_nonneg (eraRate_pos ..).le _))

    apply le_of_mul_le_mul_left _ (show 0 < ‖S‖ by tfast)
    calc
      _ ≤ A := by
        have e : TrigonometricField.pdn ez k (c i ^ 2 • mom (2 * d i) X) =
            TrigonometricField.pdn et 2 (TrigonometricField.pdn ez k X) -
              TrigonometricField.pdn ez k (f i) := by
          rw [← TrigonometricField.pdn_comm, ← map_sub]
          rw [← pde hf i, show act f i = X from rfl, sub_sub_cancel]
        have g : ‖TrigonometricField.pdn ez k (c i ^ 2 • mom (2 * d i) X) x‖ ≤ A := by
          rw [e, TrigonometricField.sub_apply]
          rw [sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
          rw [norm_neg]
          exact max_le ((hk 2).trans
            (mul_le_of_le_one_right hA (pow_le_one₀ w.tRate_pos.le w.tRate_lt_one.le))) hfz
        rwa [mom_z, ContinuousLinearMap.map_smul_of_tower, map_smul, ← TrigonometricField.pdn_add,
          TrigonometricField.smul_apply, TrigonometricField.smul_apply,
            norm_smul, norm_smul, norm_pow, norm_pow,
          norm_neg, norm_cI, one_pow, one_mul, norm_c] at g
      _ ≤ _ := by
        rw [pow_add, ← mul_assoc (hrad _), mul_left_comm]
        refine le_mul_of_one_le_right hA ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (eraRate_lower ..) _) (norm_nonneg _))
        rcases d_cases i with e | e <;> rw [e] <;> tfast

lemma good (hf : Given w f) :
    Good w (act f) where
  «macro» := by
    constructor
    · intro i
      by_cases hi : w.κ i = 0
      · rw [TrigonometricField.TSlow, TrigonometricField.tenv_zero_freq (low_label hi).ω_eq, et_base]
        exact (slow_out hf i).2.2
      · rw [zero hf i hi]
        exact TrigonometricField.TSlow.zero
    · intro i
      by_cases hi : w.κ i = 0
      · apply TrigonometricField.ZSlow.merge
        · have := (hf.good.macro.z i).rate
          simp only [TrigonometricField.zenv_zero_freq hi, ez_base, z_base] at this ⊢
          exact Second.rate (pos i) _ _ (zRate_pos w)
            (fun z y h => (zRate_shift w h.le).le) this
        · rw [TrigonometricField.zenv_zero_freq hi]
          exact era hf i hi
      · rw [zero hf i hi]
        exact TrigonometricField.ZSlow.zero
    · intro i x _ h
      have hi : w.κ i = 0 := by
        by_contra hi
        exact h (by simp [zero hf i hi])
      simp [hi, (Real.exp_pos _).le]
  silent i := Second.early (pos i) _ (hf.good.silent i)
  real := by
    refine Pack.ext fun i => ?_
    have e : f i = star (f (-i)) := by rw [← Pack.star_apply, hf.good.real]
    have dneg : d (-i) = d i := by simp [d]
    rw [Pack.star_apply, act_apply, act_apply, e, Second.conj, ← c_neg]
    simp only [dneg]

/-- On a low label, mass times the bending term is exactly
the spatial part of the column model. -/
lemma mass_bend (h : Pure w x) (i) :
    mass (bend x) i = c i ^ 2 • mom (2 * d i) (x i) := by
  rw [mass_apply, mass_sign, bend, Pack.smul_apply, c_sq]
  simp only [red_apply, dz, pd_apply]
  by_cases hi : w.κ i = 0
  · rw [(low_label hi).cr_eq, inv_one, d]
    split
    · rw [one_smul, one_smul, algebraMap_smul, smul_smul,
        show 2 * 2 = 4 from rfl, mom_four]
      simp only [TrigonometricField.dz, ez_base]
      rfl
    · rw [neg_smul, algebraMap_smul, smul_smul, mul_one, mom_two, smul_neg, ez_base]
      rfl
  · simp [h i hi]

lemma solves (hf : Given w f) :
    mass (bend (act f)) = dt (dt (act f)) - f := by
  refine Pack.ext fun i => ?_
  rw [mass_bend (zero hf), Pack.sub_apply, dt, pd_apply, pd_apply]
  have e := pde hf i
  rw [TrigonometricField.pdn_succ, TrigonometricField.pdn_one] at e
  rw [← e, sub_sub_cancel]

lemma solution (hf : Given w f) :
    Response w (act f) := by
  have mean_bound (j : ℕ) (hj : j < 4) (i : Label) :
      ‖TrigonometricField.pdn ez j (mean (act f) i)‖ ≤ hrad (-0.04) * ‖H‖⁻¹ ^ j := by
    rw [mean_apply]
    split
    · rename_i hi
      have hd : d i = 2 := ite_eq_left hi
      simpa only [wv, ite_eq_left hd] using bound hf i j (by rwa [hd])
    · rw [map_zero, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (by positivity)
  have h₀ := zero hf
  have hm₀ : Pure w (w0 (act f)) := by rw [w0_eq h₀]; exact low_dz (low_mean h₀)
  refine ⟨good hf, bound_low h₀ (Pack.norm_le fun i => ?_),
    bound_low hm₀ (Pack.norm_le fun i => ?_),
    bound_low (low_dz hm₀) (Pack.norm_le fun i => ?_),
    bound_low (low_dz (low_dz hm₀)) (Pack.norm_le fun i => ?_), ?_,
    bound_low (low_dz (low_pane h₀)) (Pack.norm_le fun i => ?_)⟩
  · simpa only [TrigonometricField.pdn_zero, pow_zero, mul_one] using
      bound hf i 0 (by have := pos i; omega)
  · have h := mean_bound 1 (by decide) i
    rw [TrigonometricField.pdn_one] at h
    rw [w0_eq h₀, dz, pd_apply]
    exact h.trans (by tfast)
  · have h := mean_bound 2 (by decide) i
    rw [TrigonometricField.pdn_succ, TrigonometricField.pdn_one] at h
    simp only [w0_eq h₀, dz, pd_apply]
    exact h.trans (by tfast)
  · have h := mean_bound 3 (by decide) i
    rw [TrigonometricField.pdn_succ, TrigonometricField.pdn_succ, TrigonometricField.pdn_one] at h
    simp only [w0_eq h₀, dz, pd_apply]
    exact h.trans (by tfast)
  · rintro rfl
    refine bound_low (low_pane h₀) ?_
    rw [pane_narrow h₀, norm_zero]
    exact (Real.exp_pos _).le
  · rw [dz, pd_apply, pane_apply]
    split
    · rw [map_zero, norm_zero]
      exact (Real.exp_pos _).le
    · rename_i hi
      have hd : d i = 1 := ite_eq_right hi
      have h := bound hf i 1 (by omega)
      rw [TrigonometricField.pdn_one, wv, ite_eq_right (by omega)] at h
      exact h.trans (by tfast)

end Low

variable [Scale] [KPop] [DPop] [BankPopBounds] {w : Width} {f : Skt}

/-- Exact low response to the column forcing, at either width. -/
public def lower (w : Width) : Skt →L[𝓒] Skt := Low.act.comp (lowProj w)

public lemma lower_response (hf : Input w f) : Response w (lower w f) :=
  Low.solution (Low.given hf)

public lemma lower_eq (hf : Input w f) :
    mass (bend (lower w f)) = dt (dt (lower w f)) - lowProj w f :=
  Low.solves (Low.given hf)

end HarmonicTransfer.Wall.GreenBuild

end

end OAI.MathematicalPhysics.NavierStokes
