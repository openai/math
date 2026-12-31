module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcDomPow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Stub.SobRKernel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds

-- internal

/-!
# Paraproduct as a microlocal operator

Exact left symbol and representation via the bridge formalism of
`Micro.PDO`. Torus counterpart of V §A4 item 1 on symbols.

1. For one stencil write a separated series (`sepSym`): spatial
   coefficients times dyadic analysis filters. Exponential growth
   of spatial coefficients up to derivative order k ensures the series
   can be differentiated k times. If a particular Cʲ norm costs at
   most frequency-to-the-s, `sep_est` estimates the corresponding
   symbol derivatives (frequency derivatives gain order).
2. Apply to the series for the symbol and for its error versus plain
   multiplication; patch. `op_paraSym` verifies the exact identity
   via Fourier kernel. `paraSym_bound`, `paraSym_error`: quantitative
   symbol estimates.
3. Package as sharp symbol and representative in `rep_paraSym`.
   For converting global symbol bounds to Cᵏ bounds we use `cb_of_sym`
   in `Second.Uniform` (low-level calculus helper).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Price
open scoped ContDiff
open PDO
variable {d : ℕ}

-- begin internal

open Bill

/-! ## Separated series -/

private def left (w : List (Letter d)) := w.filterMap Sum.getLeft?
private def right (w : List (Letter d)) := w.filterMap Sum.getRight?

private theorem left_len (w : List (Letter d)) :
    (left w).length = w.countP Sum.isLeft := by
  rw [left, List.length_filterMap_eq_countP]
  exact congrArg (List.countP · w) (funext fun a => by cases a <;> rfl)

private theorem right_len (w : List (Letter d)) :
    (right w).length = w.countP Sum.isRight := by
  rw [right, List.length_filterMap_eq_countP]
  exact congrArg (List.countP · w) (funext fun a => by cases a <;> rfl)

private theorem len_le (w : List (Letter d)) :
    (left w).length ≤ w.length := List.length_filterMap_le ..

private theorem sep (w : List (Letter d)) {f g : X d → ℂ}
    (hf : ContDiff ℝ w.length f) (hg : ContDiff ℝ w.length g) :
    pds w (fun (z : X d × X d) => f z.1 * g z.2) =
      fun z => pds (left w) f z.1 * pds (right w) g z.2 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hw : (w.length : WithTop ℕ∞) ≤ (i::w).length := by norm_cast; simp
    rw [pds_cons, ih (hf.of_le hw) (hg.of_le hw)]
    funext ⟨x, y⟩
    have hx : CAt 1 (pds (left w) f) x :=
      CAt.pds hf.contDiffAt _ (by rw [add_comm]; exact_mod_cast Nat.succ_le_succ (len_le w))
    have hy : CAt 1 (pds (right w) g) y :=
      CAt.pds hg.contDiffAt _ (by
        have : (right w).length ≤ w.length := List.length_filterMap_le ..
        rw [add_comm]; exact_mod_cast Nat.succ_le_succ this)
    have hd : DifferentiableAt ℝ (fun z => pds (left w) f z.1 * pds (right w) g z.2) (x, y) :=
      (hx.diff1.comp _ differentiableAt_fst).mul (hy.diff1.comp _ differentiableAt_snd)
    cases i with
    | inl j =>
      rw [pd_inl _ hd]
      dsimp only
      rw [pd_mul j hx.diff1 (differentiableAt_const _), pd_const,
        mul_zero, add_zero]
      rfl
    | inr j =>
      rw [pd_inr _ hd]
      dsimp only
      rw [pd_mul j (differentiableAt_const _) hy.diff1, pd_const,
        zero_mul, zero_add]
      rfl

private def sepSeries (a : Stub d) (Xn : ℕ → X d → ℂ) (z : X d × X d) (n : ℕ) :=
  Xn n z.1 * a.anaSym n z.2

private theorem sep_weight (d : ℕ) (s u : ℝ) (w : List (Letter d)) :
    ∃ C : Bill, ∀ (t : Tab) (a : Stub d), a.r⁻¹ ≤ t 0 →
      ∀ ⦃Xn : ℕ → X d → ℂ⦄ ⦃A : ℝ⦄,
      (∀ n, ContDiff ℝ w.length (Xn n)) →
      (∀ n, CBd (left w).length (Xn n) (A * ((2:ℝ)^n)^s)) →
      ∀ z : X d × X d, SumBd
        (fun n => ((2:ℝ)^n)^u • pds w (fun z => sepSeries a Xn z n) z)
        (C t * A * br z.2 ^ (u+s - (right w).length)) := by
  obtain ⟨C, H⟩ := Stub.weighted_ana d (u+s) (right w)
  refine ⟨C, fun t a ha Xn A hr hx z => ?_⟩
  have hA : 0 ≤ A := by simpa using (hx 0).nonneg
  rw [mul_comm _ A, mul_assoc]
  refine (H t a ha z.2).scale hA fun n => ?_
  unfold sepSeries
  rw [sep w (hr n) ((a.smooth_anaSym n).of_le (by exact_mod_cast le_top)),
    norm_smul, norm_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), Real.rpow_add (by positivity)]
  rw [mul_assoc (((2:ℝ)^n)^u) _ ‖_‖, mul_left_comm A, ← mul_assoc A]
  gcongr
  exact (hx n).bound _ le_rfl _

/-- At most exponential growth of `Xn` in Cᵏ. -/
private def Grows (k : ℕ) (Xn : ℕ → X d → ℂ) : Prop :=
  ∃ s A : ℝ, ∀ n, CBd k (Xn n) (A * ((2:ℝ)^n)^s)

variable {Xn : ℕ → X d → ℂ} {k : ℕ}
open Filter Topology

private theorem Grows.env (hx : Grows k Xn) (w : List (Letter d)) (hw : w.length ≤ k)
    (a : Stub d) (ξ : X d) :
    ∃ m : ℕ → ℝ, Summable m ∧ ∀ η ∈ Metric.closedBall ξ 1, ∀ n x,
      ‖pds w (fun z => sepSeries a Xn z n) (x, η)‖ ≤ m n := by
  obtain ⟨s, A, hX⟩ := hx
  obtain ⟨C, H⟩ := sep_weight d s 1 w
  let t := a.tab 0
  let b (η : X d) := C t * A * br η ^ (1+s - (right w).length)
  have hc : Continuous b := continuous_const.mul
    (continuous_br.rpow_const (fun x => Or.inl (br_pos _).ne'))
  obtain ⟨D, hD⟩ := (isCompact_closedBall ξ 1).bddAbove_image hc.continuousOn
  refine ⟨fun n => ((2:ℝ)^n)⁻¹ * D, ?_, ?_⟩
  · simp only [← inv_pow]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  intro η he n x
  dsimp only
  rw [← div_eq_inv_mul, le_div_iff₀' (by positivity)]
  have h := (H t a (le_max_left ..) (fun n => ((hX n).lower hw).reg)
    (fun n => (hX n).lower ((len_le _).trans hw)) (x, η)).each n
  rw [Real.rpow_one, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  exact h.trans (hD ⟨η, he, rfl⟩)

private theorem Grows.jet (hx : Grows k Xn) (a : Stub d) (z : X d × X d) :
    SumJet k (sepSeries a Xn) z := by
  obtain ⟨_, _, r⟩ := show Grows k Xn from hx
  refine sumJet_dominated (continuous_snd.continuousAt.preimage_mem_nhds
    (Metric.closedBall_mem_nhds z.2 one_pos)) ?_ ?_
  · intro n _ _
    exact (((r n).reg.comp contDiff_fst).mul
      (((a.smooth_anaSym n).of_le (by exact_mod_cast le_top)).comp contDiff_snd)).contDiffAt
  · intro w hw
    obtain ⟨m, h, hb⟩ := hx.env w (by exact_mod_cast hw) a z.2
    exact ⟨m, h, fun n x e => hb x.2 e n x.1⟩

private def sepSym (a : Stub d) (Xn : ℕ → X d → ℂ) (z : X d × X d) :=
  ∑' n, sepSeries a Xn z n

private theorem sep_est (d : ℕ) (s : ℝ) (w : List (Letter d)) :
    ∃ C : Bill, ∀ (t : Tab) (a : Stub d), a.r⁻¹ ≤ t 0 →
      ∀ ⦃Xn : ℕ → X d → ℂ⦄ ⦃A : ℝ⦄, Grows w.length Xn →
      (∀ n, CBd (left w).length (Xn n) (A * ((2:ℝ)^n)^s)) →
      ∀ z : X d × X d, ‖pds w (sepSym a Xn) z‖ ≤
        C t * A * br z.2 ^ (s - (right w).length) := by
  obtain ⟨C, H⟩ := sep_weight d s 0 w
  simp only [Real.rpow_zero, one_smul, zero_add] at H
  refine ⟨C, fun t a ha Xn A hx h z => ?_⟩
  obtain ⟨_, _, hr⟩ := show Grows _ Xn from hx
  unfold sepSym
  rw [(hx.jet a z).pds w le_rfl]
  exact (H t a ha (fun n => (hr n).reg) h z).le

/-! Spatial coefficients for general distributions -/

private def raw (a : Stub d) (b : ℕ) (f : D d) (n : ℕ) :=
  syn (a.low (paraIdx b n) f)

private theorem grows_raw {f : D d} (hf : Slow f) (a : Stub d) (b : ℕ) :
    ∀ j, Grows j (raw a b f) := by
  intro j
  obtain ⟨s, A, hA⟩ := hf.reg
  obtain ⟨m, hm⟩ := exists_nat_gt ((j:ℝ) + d / 2 - s)
  obtain ⟨E, hE, HE⟩ := cBd_syn_of_bd d j (s := s + m) (by price only [hm])
  obtain ⟨C, H⟩ := Stub.sym_para d m
  let t := a.tab b
  refine ⟨0.8*m, E*(C t*A), fun n => ?_⟩
  rw [mul_assoc, mul_right_comm (C.val t)]
  apply HE
  apply hA.tor_multiplier
  intro k
  rw [show s - (s + m) = -(m:ℝ) by ring, mul_right_comm]
  exact H t a (le_max_left ..) b (le_max_right ..) n _

private theorem stubSmooth {f : D d} (hf : Slow f) (a : Stub d) (b : ℕ) :
    ContDiff ℝ ∞ (a.paraSym b f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have h : SumJet ⊤ (sepSeries a (raw a b f)) z :=
    SumJet.of_nat (fun j _ => (grows_raw hf a b j).jet a z)
  exact h.reg

private theorem wc (c : ConeCover d) {t} (hc : c.Fits t) (i) (j) :
    CBd j (fun x => (c.weight i x : ℂ)) (t j ^ (j+1)) := by
  rw [← c.syn_weightD i, ← reprD_eq_syn (c.fast_weightD i).summable]
  exact (hc.weightD_cb j i).repr

private theorem cover_est (d : ℕ) (s : ℝ) (w : List (Letter d)) (Q : Bill) :
    ∃ (N : ℕ) (D : ℝ), 0 < D ∧ ∀ (t : Tab) (c : ConeCover d), c.Fits t →
      ∀ ⦃Xn : Fin c.N → ℕ → X d → ℂ⦄ ⦃A : ℝ⦄, 0 ≤ A →
      (∀ i, Grows w.length (Xn i)) →
      (∀ i n, CBd (left w).length (Xn i n) (Q t * A * ((2:ℝ)^n)^s)) →
      ∀ z : X d × X d,
        ‖pds w (fun z => ∑ i, c.weight i z.1 * sepSym (c.stub i) (Xn i) z) z‖ ≤
        D * t N ^ N * A * br z.2 ^ (s - w.countP Sum.isRight) := by
  obtain ⟨C, H⟩ := sep_est d s w
  let j := (left w).length
  let P := charge (show (0:ℝ) < 2^j by positivity) * fee j ^ (j+1)
  obtain ⟨N, D, hD, HD⟩ := (fee 0 * (C * (P*Q))).poly
  refine ⟨N, D, hD, fun t c hc Xn A hA hx h z => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (HD t) hA) (Real.rpow_nonneg (br_pos _).le _))
  let Y i n x := (c.weight i x : ℂ) * Xn i n x
  have he (i) (z : X d × X d) :
      c.weight i z.1 * sepSym (c.stub i) (Xn i) z = sepSym (c.stub i) (Y i) z := by
    simp only [sepSym, sepSeries, Y, mul_assoc, tsum_mul_left]
  have hy (i) : Grows w.length (Y i) := by
    let k := w.length
    obtain ⟨r, B, hB⟩ := hx i
    refine ⟨r, 2^k * t k ^ (k+1) * B, fun n => ?_⟩
    rw [mul_assoc _ B]
    exact (wc c hc i k).mul (hB n)
  simp only [he]
  rw [pds_sum w (fun i _ => (show CAt w.length (sepSym (c.stub i) (Y i)) z from
    ((hy i).jet _ z).reg))]
  have hb (i n) : CBd j (Y i n) (P t * (Q t * A) * ((2:ℝ)^n)^s) := by
    rw [mul_assoc]
    exact (wc c hc i _).mul (h i n)
  apply (norm_sum_le_of_le _ (fun i _ => H t _ (hc.aperture i) (hy i) (hb i) z)).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    right_len, Bill.mul_apply (fee 0), Bill.mul_apply C, Bill.mul_apply P]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_right ((c.N_le_cost 0).trans (hc 0))
  have := C.pos t
  have := P.pos t
  have := Q.pos t
  positivity

/-! ## Ingredients for quantitative estimates -/

private theorem cb_raw (d r j : ℕ) :
    ∃ Q : Bill, ∀ (t : Tab) (a : Stub d), a.r⁻¹ ≤ t 0 →
      ∀ (b : ℕ), 2^b ≤ t 0 → ∀ ⦃f A⦄, CBdD r f A → ∀ n,
      CBd j (raw a b f n)
        (Q t * A * ((2:ℝ)^n)^(0.8 * max ((j:ℝ)-r) 0)) := by
  obtain ⟨C, H⟩ := Stub.para_cb d r j
  refine ⟨C, fun t a ha b hb f A hf n => ?_⟩
  rw [raw, ← reprD_eq_syn (a.fast_low _ hf.has.slow).summable]
  have he : max ((j:ℝ)-r) 0 = ↑(j-r) := by
    rcases le_total j r with h|h
    · rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast h)), Nat.sub_eq_zero_of_le h,
        Nat.cast_zero]
    · rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast h)), Nat.cast_sub h]
  rw [he, mul_comm, Real.rpow_mul_natCast (by positivity)]
  exact (H t a ha b hb hf n j le_rfl).repr

private def err (a : Stub d) (b : ℕ) (f : X d → ℂ) (n : ℕ) :=
  raw a b (fc f) n - f

private theorem cb_err (d r j : ℕ) (hj : j ≤ r) :
    ∃ C > (0:ℝ), ∀ (a : Stub d) (b : ℕ) ⦃f A⦄, Per f → CBd r f A → ∀ n,
      CBd j (err a b f n)
        (C * A * ((2:ℝ)^n)^(0.8 * ((j:ℝ)-r))) := by
  obtain ⟨G, hG, H⟩ := Stub.para_cb_error d r j hj
  refine ⟨G, hG, fun a b f A pf hf n => ?_⟩
  have hfc := CBdD.of_fc pf hf
  have low := a.fast_low (paraIdx b n) hfc.has.slow
  have pe : Per (err a b f n) := by
    intro x k
    simp only [err, raw, Pi.sub_apply, low.test.per x k, pf x k]
  rw [← reprD_fc pe (low.test.continuous.sub hf.reg.continuous)]
  unfold err raw
  rw [show syn _ - f = fun y => syn _ y - f y from rfl, fc_sub low.test.integrable
    (integrable_μ hf.reg.continuous), low.fc_syn, ← neg_sub]
  exact (H a b hfc n).neg.repr

private theorem err_formula {f : X d → ℂ} (hf : Slow (fc f)) (c : ConeCover d) (b : ℕ) :
    (fun z => paraSym c b (fc f) z - f z.1) =
      fun z => ∑ i, c.weight i z.1 * sepSym (c.stub i) (err (c.stub i) b f) z := by
  funext z
  have he (a : Stub d) : sepSym a (err a b f) z = a.paraSym b (fc f) z - f z.1 := by
    have h₁ : HasSum (sepSeries a (raw a b (fc f)) z) (a.paraSym b (fc f) z) :=
      (Summable.of_norm (((grows_raw hf a b 0).jet a z).abs [] le_rfl)).hasSum
    have h₂ := (a.hasSum_anaSym z.2).mul_left (f z.1)
    rw [mul_one] at h₂
    simpa only [sepSym, sepSeries, err, Pi.sub_apply, sub_mul] using (h₁.sub h₂).tsum_eq
  simp_rw [he, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, c.partition,
    Complex.ofReal_one, one_mul]
  rfl

private theorem pstub (a : Stub d) (b : ℕ) (f : D d) (ξ : X d) :
    Per (fun x => a.paraSym b f (x, ξ)) := by
  intro x k
  simp only [Stub.paraSym, per_syn _ x k]

-- end internal

/-! ## Exact symbol identity -/

-- begin internal

open MeasureTheory
section
variable {f u : D d} (hf : Slow f) (hu : Slow u) (a : Stub d) (b : ℕ)
include hf

private theorem stubHat (k l : Z d) :
    kernel 0 (a.paraSym b f) k l = a.pmSum b (k-l) l * f (k-l) := by
  simp only [kernel, hat, zero_smul, add_zero]
  let F (n : ℕ) (x : X d) :=
    wave (-lat (k-l)) x * sepSeries a (raw a b f) (x, lat l) n
  obtain ⟨m, h, hb⟩ := (grows_raw hf a b 0).env [] le_rfl a (lat l)
  have h₁ (n) : Integrable (F n) (μ d) :=
    integrable_μ ((continuous_wave_right _).mul
      ((a.fast_low _ hf).test.continuous.mul (by dsimp only; exact continuous_const)))
  have h₂ : Summable (fun n => ∫ x, ‖F n x‖ ∂μ d) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _ h
    intro n
    simpa using integral_mono (h₁ n).norm (integrable_const (m n)) (fun x => by
      simpa [F, norm_mul] using hb (lat l) (by simp) n x)
  have e := integral_tsum_of_summable_integral_norm h₁ h₂
  unfold F at e
  simp only [tsum_mul_left, sepSeries] at e
  change (∫ x : X d, wave (-lat (k-l)) x * ∑' n, raw a b f n x * a.anaSym n (lat l) ∂μ d) =
    _
  rw [← e, Stub.pmSum, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  simp only [← mul_assoc, integral_mul_const]
  rw [show (∫ x, wave (-lat (k-l)) x * raw a b f n x ∂μ d) = _ from
    congrFun (a.fast_low (paraIdx b n) hf).fc_syn (k-l)]
  simp only [Stub.pm, Stub.low]
  ring

include hu

private theorem stubRow (k : Z d) :
    HasSum (fun l => kernel 0 (a.paraSym b f) k l * u l) (a.para b f u k) :=
  (((Equiv.subLeft k).hasSum_iff).mpr (a.para_kernel b hf hu k)).congr_fun fun l => by
    simp [stubHat hf]

private theorem cross (k : Z d) {w : D d} (hw : Fast w) :
    Summable (Function.uncurry fun j l =>
      w j * (kernel 0 (a.paraSym b f) (k-j) l * u l)) := by
  obtain ⟨s, C, hC, H⟩ := a.pmTerm_sumBd b hf hu
  let p (h : Z d) := C * wt h ^ s
  have hp : Slow (fun h => (p h : ℂ)) :=
    ⟨s, C, hC, fun h => by rw [Complex.norm_real, Real.norm_of_nonneg (by unfold p; positivity)]⟩
  apply (SumBd.bind (SumBd.of_abs (hw.compat hp k).norm) _).summable
  intro j
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold p; positivity)]
  refine ((H (k-j)).tsum.comp (Equiv.subLeft (k-j)).injective).scale (norm_nonneg _) ?_
  intro l
  simp [Function.uncurry, stubHat hf, Stub.pmTerm, tsum_mul_right, Stub.pmSum]

private theorem singlePatch (k : Z d) {w : D d} (hw : Fast w) :
    HasSum (fun l => ∑' j, w j * (kernel 0 (a.paraSym b f) (k-j) l * u l))
      (mulD w (a.para b f u) k) := by
  have h := cross hf hu a b k hw
  apply h.prod_symm.prod.hasSum_iff.mpr
  exact h.tsum_comm.trans (tsum_congr fun j => ((stubRow hf hu a b _).mul_left _).tsum_eq)
end

-- end internal

/-- Exact left symbol. -/
theorem op_paraSym (c : ConeCover d) (b : ℕ) {f u : D d} (hf : Slow f) (hu : Slow u) :
    op 0 (paraSym c b f) u = para c b f u := /-impl-/ by
  funext k
  rw [op, para, Finset.sum_apply]
  refine HasSum.tsum_eq ((hasSum_sum (fun i _ =>
    singlePatch hf hu (c.stub i) b k (c.fast_weightD i))).congr_fun ?_)
  intro l
  have ht (i) : Test (fun x => (c.stub i).paraSym b f (x, lat l)) :=
    ⟨pstub _ _ _ _, (stubSmooth hf _ _).comp (contDiff_id.prodMk contDiff_const)⟩
  simp only [kernel, zero_smul, add_zero, hat, paraSym]
  have hc (i) : Continuous (fun x =>
      c.weight i x * (c.stub i).paraSym b f (x, lat l)) :=
    (c.test_weight i).continuous.mul (ht i).continuous
  rw [fc_sum _ (fun i _ => integrable_μ (hc i)),
    Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fc_mul_test (c.test_weight i).integrable (ht i), mulD, ← tsum_mul_right]
  exact tsum_congr fun j => by rw [mul_assoc, sub_right_comm k]; rfl

theorem contDiff_paraSym (c : ConeCover d) (b : ℕ) {f : D d} (hf : Slow f) :
    ContDiff ℝ ∞ (paraSym c b f) := /-impl-/ by
  exact ContDiff.sum fun i _ =>
    (Complex.ofRealCLM.contDiff.comp ((c.smooth i).comp contDiff_fst)).mul (stubSmooth hf _ b)

theorem per_paraSym (c : ConeCover d) (b : ℕ) (f : D d) (ξ : X d) :
    Per (fun x => paraSym c b f (x, ξ)) := /-impl-/ by
  intro x k
  simp only [paraSym, fun i => c.per i x k, fun i => pstub (c.stub i) b f ξ x k]

/-! ## Quantitative estimates -/

/-- For a coefficient with r bounded derivatives, x-derivatives of order
k ≥ r cost 0.8(k-r); up through order r we estimate the error at improved
order (for total derivative count ≤ r) -0.8(r-k). See also `paraSym_error`. -/
theorem paraSym_bound (d r : ℕ) (w : List (Letter d)) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (c : ConeCover d) (b : ℕ)
      ⦃f A⦄, CBdD r f A → ∀ z : X d × X d,
      ‖pds w (paraSym c b f) z‖ ≤ C * (c.cost N * 2^b)^N * A *
        br z.2 ^ (0.8 * max ((w.countP Sum.isLeft:ℝ) - r) 0 - w.countP Sum.isRight) := /-impl-/ by
  let s := 0.8 * max (((left w).length:ℝ)-r) 0
  obtain ⟨Q, HQ⟩ := cb_raw d r (left w).length
  obtain ⟨N, C, hC, HP⟩ := cover_est d s w Q
  refine ⟨N, C, hC, fun c b f A hf z => ?_⟩
  rw [← left_len]
  have hc := c.fits_tabB b
  exact HP _ _ hc hf.nonneg (fun i => grows_raw hf.has.slow (c.stub i) b _)
    (fun i => HQ _ _ (hc.aperture i) b (c.coarse_tabB b) hf) z

theorem paraSym_error (d r : ℕ) (w : List (Letter d)) (hw : w.length ≤ r) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (c : ConeCover d) (b : ℕ)
      ⦃f : X d → ℂ⦄ ⦃A⦄, Per f → CBd r f A → ∀ z : X d × X d,
      ‖pds w (paraSym c b (fc f)) z - pds w (fun p => f p.1) z‖ ≤
        C * (c.cost N * 2^b)^N * A *
        br z.2 ^ (0.8 * ((w.countP Sum.isLeft:ℝ) - r) - w.countP Sum.isRight) := /-impl-/ by
  let s := 0.8 * (((left w).length:ℝ)-r)
  obtain ⟨Q, hQ, HQ⟩ := cb_err d r (left w).length ((len_le w).trans hw)
  obtain ⟨N, C, hC, HP⟩ := cover_est d s w (charge hQ)
  refine ⟨N, C, hC, fun c b f A pf hf z => ?_⟩
  have h := (CBdD.of_fc pf hf).has.slow
  have h₁ : CAt w.length (paraSym c b (fc f)) z :=
    ((contDiff_paraSym c b h).of_le (by exact_mod_cast le_top)).contDiffAt
  have h₂ : CAt w.length (fun z => f z.1) z := ((hf.lower hw).reg.comp contDiff_fst).contDiffAt
  rw [← pds_sub w h₁ h₂, err_formula h, ← left_len]
  refine HP _ _ (c.fits_tabB b) hf.nonneg ?_
    (fun i => HQ (c.stub i) b pf hf) z
  intro i
  obtain ⟨_, _, HG⟩ := cb_err d r w.length hw
  exact ⟨_, _, HG (c.stub i) b pf hf⟩

/-! ## Bridge -/

-- begin internal

open PDO.RuleAux Gauge

private theorem deg_lo (P : Rates d) (a : ℝ) (ha : ∀ i, a ≤ P.δ i) (w : List (Letter d)) :
    a * w.countP Sum.isLeft - w.countP Sum.isRight ≤ P.deg w := by
  unfold Rates.deg
  induction w with
  | nil => simp
  | cons i w ih =>
    rcases i with i | i <;>
      simp only [Rates.cost, List.countP_cons, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl,
        Sum.isRight_inr, List.map_cons, Sum.elim_inl, Sum.elim_inr, List.sum_cons, Bool.false_eq_true,
        ↓reduceIte] at ih ⊢
    · price [ha i]
    · price [P.rho_le i]

private theorem lift_degree (B : Bridge d) (hδ : ∀ i, 0.8 ≤ B.δ i) (r : ℕ)
    (w : List (Letter d)) (hw : w.length ≤ r) (v : List (Letter d)) :
    0.8 * max (((v++w).countP Sum.isLeft:ℝ) - r) 0 - (v++w).countP Sum.isRight ≤
      0 + B.sharp.deg w + B.deg v := by
  simp only [List.countP_append, Nat.cast_add]
  have hw' : ((w.countP Sum.isLeft):ℝ) ≤ r := by
    rw [← left_len]; exact_mod_cast (len_le w).trans hw
  have hv : (0:ℝ) ≤ v.countP Sum.isLeft := by positivity
  have h₁ := deg_lo B.toRates _ hδ v
  have h₂ := deg_lo B.sharp 0 B.sharp.delta_nn w
  price only [h₁, h₂, hw', hv]

private theorem close_degree (B : Bridge d) (hg : B.gap ≤ 0.8) (r : ℕ)
    (w : List (Letter d)) (hw : w.length ≤ r) :
    0.8 * ((w.countP Sum.isLeft:ℝ) - r) - w.countP Sum.isRight ≤
      0 + B.sharp.deg w - B.gap * (r - (w.length : ℝ)) := by
  have hw' : ((w.countP Sum.isLeft):ℝ) ≤ w.length := by rw [← left_len]; exact_mod_cast len_le w
  have h := mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hw))
  price only [h, hw', deg_lo B.sharp 0 B.sharp.delta_nn w]

private theorem dom_BR (B : Bridge d) (hR : B.g.Dom B.R 1) (ξ : ℋ (X d))
    {m n : ℝ} (hm : m ≤ n) : B.g.Dom (br ξ ^ m) (B.L ξ ^ n) := by
  let P := B.toRates.ord
  have h : B.g.Dom P.R B.R := Dom.of_le <| by
    evt [B.one_le_R] with hh
    simpa [P, Rates.ord] using hh.trans (le_abs_self _)
  have hh := Dom.rpow_comparable (dom_L (P := P) (Q := B.toPlan) h ξ)
    (dom_L (P := B.toPlan) (Q := P) hR ξ)
    (Ev.all (brR_nonneg ..)) (Ev.all (brR_nonneg ..)) m
  exact hh.trans (dom_pow_mono (B.one_le_L ξ) hm)

-- end internal

/-- Paraproduct left symbol represents the raw multiplier. -/
theorem rep_paraSym (B : Bridge d)
    (hR : B.g.Dom B.R 1)
    (hδ : ∀ i, 0.8 ≤ B.δ i)
    (hg : B.gap ≤ 0.8)
    (c : ℋ (ConeCover d)) (hc : ∀ n, B.g.Dom (c.cost n) 1)
    (b : ℋ ℕ) (hb : B.g.Dom ((2 : ℝ)^b) 1)
    (r : ℕ) (f : ℋ (X d → ℂ)) (A : ℋ ℝ) (hf : Ev (Per f))
    (h : ∀ x : ℋ (X d), B.g.Sym r f x (fun _ => 1) A) :
    B.Rep r 0 A (fun z => f z.1) (paraSym c b (fc f)) := /-impl-/ by
  obtain ⟨a, ha, hf'⟩ := cb_of_sym h
  let s : ℋ (Symb d) := paraSym c b (fc f)
  let t : ℋ (Symb d) := fun z => f z.1
  have amp (N : ℕ) (C : ℝ) :
      B.g.Dom (C * (c.cost N * 2^b)^N * a) A := by
    simpa using! ((((hc N).mul_real hb).pow N).const_mul C).mul_real ha
  have hfD : Ev (CBdD r (fc f) a) := by
    evt [hf, hf']
    exact CBdD.of_fc hf hf'
  have lift (w : List (Letter d)) (hw : w.length ≤ r) :
      B.S (0 + B.sharp.deg w) A (pds w s) := by
    apply Plan.S.of_bound (Ev.all (per_pds (per_paraSym c b (fc f)) w))
    · intro n _
      evt [hfD]
      intro z
      exact CAt.pds (k := ⊤) (contDiff_paraSym _ _ hfD.has.slow).contDiffAt w le_top
    · intro v _ z
      obtain ⟨N, C, _, H⟩ := paraSym_bound d r (v++w)
      refine ((amp N C).mul_real (dom_BR B hR z.2 (lift_degree B hδ r w hw v))).mono_left ?_
      evt [hfD]
      rw [← pds_append]
      exact (H c b hfD z).trans (le_abs_self _)
  have close (w : List (Letter d)) (hw : w.length ≤ r) (z : ℋ (X d × X d)) :
      B.g.Dom (pds w s z - pds w t z)
        (A * B.L z.2 ^ (0 + B.sharp.deg w - B.gap * (r - (w.length : ℝ)))) := by
    obtain ⟨N, C, _, H⟩ := paraSym_error d r w hw
    refine ((amp N C).mul_real (dom_BR B hR z.2 (close_degree B hg r w hw))).mono_left ?_
    evt [hf, hf']
    exact (H c b hf hf' z).trans (le_abs_self _)
  refine ⟨Plan.S.of_bound (hf.mono fun hf _ => hf) ?_ ?_, lift, close⟩
  · intro n hn
    evt [hf']
    intro z
    exact ((hf'.lower (by exact_mod_cast hn)).reg.comp contDiff_fst).contDiffAt
  · intro w hw z
    have hr : w.length ≤ r := by exact_mod_cast hw
    have hm : 0 + B.sharp.deg w - B.gap * (r - (w.length : ℝ)) ≤ 0 + B.sharp.deg w :=
      sub_le_self _ (mul_nonneg B.gap_pos.le (sub_nonneg.mpr (by exact_mod_cast hr)))
    have H := ((lift w hr).val z).sub ((close w hr z).trans
      ((dom_pow_mono (B.one_le_L z.2) hm).mul_left A))
    simpa using! H

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
