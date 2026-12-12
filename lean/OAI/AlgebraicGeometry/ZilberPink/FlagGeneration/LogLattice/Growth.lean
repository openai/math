module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Meridian

/-!
# Growth on a principal turn
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open Filter _root_.Topology Coefficients PurePeriod Function.Periodic
open scoped Matrix.Norms.Operator

def iq := invQParam 1

def turn := Filter.map iq (𝓝[≠] 0)

def cost (z : ℂ) : ℝ := ‖q z‖⁻¹

lemma turn_le_high : turn ≤ high := invQParam_tendsto zero_lt_one

lemma q_param : q = qParam 1 := by
  change qParam (↑(1 : ℕ)) = _
  rw [Nat.cast_one]

lemma q_iq {w : ℂ} (hw : w ≠ 0) : q (iq w) = w :=
  q_param ▸ qParam_right_inv one_ne_zero hw

lemma qzero : Tendsto q high (𝓝 0) :=
  tendsto_q.mono_right nhdsWithin_le_nhds

lemma high_im : Tendsto Complex.im high atTop := tendsto_comap

lemma cost_growth : Soft high cost Complex.im := by
  refine Soft.self.mono_norm ?_
  filter_upwards [high_im.eventually (eventually_ge_atTop 0)] with z hz
  refine (Real.norm_of_nonneg hz).le.trans (le_trans (b := cost z) ?_ (Real.le_norm_self _))
  rw [cost,q_param,norm_qParam,div_one,neg_mul,neg_mul,Real.exp_neg,inv_inv]
  exact le_trans (le_mul_of_one_le_left hz (by linarith [Real.two_le_pi]))
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))

lemma turn_axis : Soft turn Complex.im (fun z ↦ z) := by
  have b : Soft turn Complex.im Complex.re := by
    refine (Soft.const ((2*Real.pi)⁻¹ * Real.pi) (l := turn) (B := Complex.im)).mono_norm ?_
    change ∀ᶠ w in 𝓝[≠] 0, ‖(iq w).re‖ ≤ ‖(2 * Real.pi)⁻¹ * Real.pi‖
    apply Eventually.of_forall
    intro w
    have : (iq w).re = (2 * Real.pi)⁻¹ * w.arg := by
      unfold iq invQParam
      rw [Complex.ofReal_one,one_div,_root_.mul_inv_rev,Complex.inv_I]
      simp [Complex.log_im]
    rw [this, norm_mul,norm_mul]
    gcongr
    simpa [Real.norm_eq_abs] using (Complex.abs_arg_le_pi w).trans (le_abs_self _)
  exact ((b.norm).add Soft.self.norm).of_le
    (.of_forall fun z => Complex.norm_le_abs_re_add_abs_im z)

lemma ray_axis : Soft imray Complex.im (fun z ↦ z) := by
  refine (Soft.self (l := imray) (B := Complex.im)).mono_norm ?_
  change ∀ᶠ x : ℝ in atTop, ‖(x : ℂ)*Complex.I‖ ≤ ‖((x : ℂ)*Complex.I).im‖
  simp

lemma high_cost : Tendsto cost high atTop := by
  refine (show Tendsto (fun z ↦ ‖q z‖) high (𝓝[>] 0) from ?_).inv_tendsto_nhdsGT_zero
  exact tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using qzero.norm, .of_forall fun z ↦ norm_pos_iff.mpr (q_ne z)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma log_decay {l : Filter ℂ} (hl : l ≤ high) {f : ℂ → E} (hf : Soft l Complex.im f)
    {d : ℝ} (hd : 0 < d) :
    Tendsto (fun z => qParam d z • f z) l (𝓝 0) := by
  have hz := high_im.mono_left hl
  obtain ⟨k,hk⟩ := (Soft.iff (hz.eventually (eventually_ge_atTop 2))).mp hf
  refine squeeze_zero_norm' ?_ ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    k (2 * Real.pi / d) (by positivity)).comp hz)
  filter_upwards [hk] with z h
  rw [norm_smul, norm_qParam, Function.comp_apply, Real.rpow_natCast, mul_comm]
  gcongr
  · exact (norm_nonneg _).trans h
  · exact le_of_eq (by ring)

lemma q_decay {l : Filter ℂ} (hl : l ≤ high) {f : ℂ → E} (hf : Soft l Complex.im f) :
    Tendsto (fun z => q z • f z) l (𝓝 0) :=
  q_param.symm ▸ log_decay hl hf zero_lt_one
