module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDODefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOXHat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOOp
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOMoll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI

/-!
# Pseudodifferential operator estimates

We prove Weyl estimates by loss reduction, simultaneously controlling
more general matrices parametrized by `h`. Their derivatives have the
same structure with an order gain. Main result `makeQTAPI`, cf. V A3.2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Packet

variable {n : ℕ} {I J K : Type}

/-! ## Finite tests -/

section Test

variable (u : Arr J) (v : Arr I)

def test : Op I J →ₗ[ℂ] ℂ where
  toFun T := pair u (T v)
  map_add' _ _ := pair_add_right ..
  map_smul' _ _ := pair_smul_right ..

variable {u v}

theorem test_eq (hu : FinSupp u) (hv : FinSupp v) (T : Op I J) :
    test u v T = ∑ j ∈ hu.finset, (conj (u j)) *
      ∑ i ∈ hv.finset, mat T j i * v i := by
  simp only [test, LinearMap.coe_mk, AddHom.coe_mk, hu.pair_eq_sum_left, hv.apply_eq_sum]

theorem test_deriv (hu : FinSupp u) (hv : FinSupp v)
    {T : ℝ → Op I J} {T' : Op I J} {h}
    (hT : ∀ j i, HasDerivAt (fun g => mat (T g) j i) (mat T' j i) h) :
    HasDerivAt (fun g => test u v (T g)) (test u v T') h := by
  simp only [test_eq hu hv]
  exact HasDerivAt.fun_sum (fun j _ => (HasDerivAt.fun_sum
    (fun i _ => (hT j i).mul_const _)).const_mul _)

open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem test_integrable (hu : FinSupp u) (hv : FinSupp v) {T : X → Op I J}
    (hT : ∀ j i, Integrable (fun x => mat (T x) j i) μ) :
    Integrable (fun x => test u v (T x)) μ := by
  simp only [test_eq hu hv]
  exact integrable_finsetSum _ fun j _ =>
    (integrable_finsetSum _ fun i _ => (hT j i).mul_const _).const_mul _

theorem test_integral (hu : FinSupp u) (hv : FinSupp v) {T : X → Op I J}
    (hT : ∀ j i, Integrable (fun x => mat (T x) j i) μ) :
    (∫ x, test u v (T x) ∂μ) =
      ∑ j ∈ hu.finset, (conj (u j)) *
        ∑ i ∈ hv.finset, (∫ x, mat (T x) j i ∂μ) * v i := by
  simp only [test_eq hu hv]
  rw [integral_finsetSum _ (fun j _ =>
    (integrable_finsetSum _ fun i _ => (hT j i).mul_const (v i)).const_mul (conj (u j)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hT j i).mul_const (v i))]
  simp only [integral_mul_const]

end Test

/-! ## Deforming matrices -/

def mid (ρ δ : ℝ) := (ρ + δ) / 2
def gain (ρ δ : ℝ) := (ρ - δ) / 2

def win (n : ℕ) : Set (V n) := Metric.closedBall 0 (4 * Moll.radius n)

def entry (t : ℝ) (W : PS n → ℝ) (a : MSym n I J) (z : V n) (h : ℝ)
    (d : Λ n) (ξ : V n) : Matrix J I ℂ :=
  (W (h • freq d, ξ) : ℂ) • xhat a d (ξ + h • (brk ξ ^ t • z))

variable [Fintype I]

def amp (t : ℝ) (W : PS n → ℝ) (a : MSym n I J) (z : V n) (h : ℝ) : FOp n I J :=
  matK fun k l => entry t W a z h (k-l) (qtCenter (1/2) k l)

theorem mat_amp (t) (W) (a : MSym n I J) (z h k l) :
    mat (amp t W a z h) k l =
      entry t W a z h (k.1-l.1) (qtCenter (1/2) k.1 l.1) k.2 l.2 :=
  mat_matK ..

theorem amp_zero (t) (W : PS n → ℝ) (a : MSym n I J) (z) :
    amp t W a z 0 = weyl (fun p => (W (0,p.2) : ℂ) • a p) := by
  unfold amp weyl qt
  rw [LinearMap.comp_apply]
  refine congrArg matK (funext fun k => funext fun l => ?_)
  simp only [entry, zero_smul, add_zero]
  exact (congrFun (map_smul manalyze (W (0,qtCenter (1/2) k l) : ℂ)
    (fun x => a (x,qtCenter (1/2) k l))) (k-l)).symm

def raise (t : ℝ) (W : PS n → ℝ) : PS n → ℝ :=
  fun p => brk p.2 ^ t * W p

def channel (t : ℝ) {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (W : PS n → ℝ) (a : MSym n I J) [Fintype J]
    (z : V n) (F : (PS n → ℝ) → MSym n I J → E) : E :=
  ∑ i, (Complex.I⁻¹ • F (px i W) (px i a) + (z i : ℂ) • F (raise t W) (pξ i a))

variable [Fintype J]

section
variable (t : ℝ) {W : PS n → ℝ} {a : MSym n I J}

theorem entry_deriv (hW : ContDiff ℝ 1 W) (ha : SymCD 1 a) (z h d ξ) :
    HasDerivAt (fun g => entry t W a z g d ξ)
      (channel t W a z fun U c => entry t U c z h d ξ) h := by
  have hx : HasDerivAt (fun g => (g • freq d, ξ)) (freq d, 0) h := by
    exact ((hasDerivAt_id' h).smul_const (freq d) |>.congr_deriv (one_smul ..)).prodMk
      (hasDerivAt_const h ξ)
  have hw := (hW.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt h hx
  have hx' := xhat_line (a := a) (by simpa using ha.cd) d ξ (brk ξ ^ t • z) h
  refine (hw.ofReal_comp.smul hx').congr_deriv ?_
  simp only [fderiv_phase, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero, Complex.ofReal_sum, Finset.sum_smul, Finset.smul_sum]
  rw [add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, smul_eq_mul, Complex.ofReal_mul, Pi.smul_apply,
    entry, xhat_px ha, smul_smul, raise]
  have e (p q : ℂ) : Complex.I⁻¹ * (p * (Complex.I * q)) = q * p := by
    rw [mul_left_comm p, inv_mul_cancel_left₀ Complex.I_ne_zero, mul_comm]
  rw [e, mul_comm (z i : ℂ), mul_comm (↑(brk ξ ^ t) : ℂ) (W (h • freq d, ξ)),
      mul_assoc]

def slope (t : ℝ) (W : PS n → ℝ) (a : MSym n I J) (z : V n)
    (u : FSeq n J) (v : FSeq n I) (h : ℝ) : ℂ :=
  channel t W a z fun U c => test u v (amp t U c z h)

theorem amp_deriv (hW : ContDiff ℝ 1 W) (ha : SymCD 1 a) (z h)
    {u v} (hu : FinSupp u) (hv : FinSupp v) :
    HasDerivAt (fun g => test u v (amp t W a z g)) (slope t W a z u v h) h := by
  have he : slope t W a z u v h =
      test u v (channel t W a z fun U c => amp t U c z h) := by
    simp only [slope, channel, map_sum, map_add, map_smul]
  rw [he]
  apply test_deriv hu hv
  intro j i
  simp only [channel, mat_sum, mat_add, mat_smul, mat_amp]
  let L := (Matrix.entryLinearMap ℝ ℂ j.2 i.2).toContinuousLinearMap
  have hd := entry_deriv t hW ha z h (j.1-i.1) (qtCenter (1/2) j.1 i.1)
  refine (L.hasFDerivAt.comp_hasDerivAt h hd).congr_deriv ?_
  rw [channel, map_sum]
  rfl

end

variable {b : Budget} {ρ δ m j : ℝ}

/-! ## Rough order via Schur -/

theorem ord_decay {T : Hy (FOp n I J)} {D : ℝ}
    (hr : ∀ s, Ev (ByRows (vsob s) T))
    (hD : (n : ℝ) < D)
    (h : ∀ (p : Hy (Λ n × J)) (q : Hy (Λ n × I)) (s : ℝ),
      ‖mat T p q‖ * (sob D (p.1-q.1) * sob s p.1) ≲[b] sob (m+s) q.1) :
    OrdOp b m T := by
  refine .of_test hr fun s =>
    .of_schur (oSchur_sob_shift (neg_lt_neg hD)) (fun p q => ?_)
  rw [add_comm s]
  change sob s p.1 * ‖mat T p q‖ / sob (m+s) q.1 ≲[b] sob (-D) (p.1-q.1)
  rw [sob_neg]
  convert (h p q s).mul (.refl ((sob (m+s) q.1)⁻¹ * (sob D (p.1-q.1))⁻¹)) using 1
  · funext
    have := (sob D).pos (p.1-q.1)
    field_simp
  · funext
    rw [Wt.inv_apply, mul_inv_cancel_left₀ ((sob (m+s)).pos q.1).ne']

abbrev WSym (b : Budget) (ρ δ j : ℝ) (W : Hy (PS n → ℝ)) :=
  SymOn b False (fun _ => True) ρ (-mid ρ δ) j ⊤ W

theorem entry_sup (M : Hy (Matrix J I ℂ)) (p : Hy J) (q : Hy I) :
    ‖M p q‖ ≲[b] ‖M‖ :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (M.norm_entry_le_entrywise_sup_norm))

theorem win_bound {z : V n} (hz : z ∈ win n) : ‖z‖ ≤ 4 * Moll.radius n :=
  mem_closedBall_zero_iff.mp hz

theorem mid_le (good : QTGood ρ δ) : mid ρ δ ≤ 1 := by
  unfold mid
  linarith [good.le, good.lt]

variable {a : Hy (MSym n I J)} {W : Hy (PS n → ℝ)} {z : Hy (V n)} {h : Hy ℝ}

theorem entry_decay (good : QTGood ρ δ) (ha : Symb b ρ δ m a) (hW : WSym b ρ δ j W)
    (hz : Ev (z ∈ win n)) (hh : Ev (h ∈ Set.Icc 0 1))
    (d : Hy (Λ n)) (ξ : Hy (V n)) {D : ℝ} (hD : 0 ≤ D) :
    ‖entry (mid ρ δ) W a z h d ξ‖ * brk (freq d)^D ≲[b] brk ξ^(j+m+δ*D) := by
  let η : Hy (V n) := ξ + h • (brk ξ ^ mid ρ δ • z)
  have he : brk η ≐[b] brk ξ := by
    have e [UIdx] : η = ξ + brk ξ ^ mid ρ δ • (h • z) :=
      congrArg (ξ + ·) (smul_comm ..)
    simp only [e]
    refine Moll.brk_shift_same (mid_le good) ξ (h := h • z) ?_
    filter_upwards [hz,hh] with i hi ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (win_bound hi)
  have h1 : ‖W (h • freq d,ξ)‖ ≲[b] brk ξ ^ j :=
    hW.valAt (z := (h • freq d,ξ)) trivial
  simp only [entry, norm_smul, Complex.norm_real, mul_assoc]
  simp only [add_assoc, Real.rpow_add (brk_pos _) j]
  exact h1.mul ((ha.xhat_decay_all good.nonneg d η hD).trans (brk_pow_same he _).1)

theorem amp_order (good : QTGood ρ δ) (ha : Symb b ρ δ m a) (hW : WSym b ρ δ j W)
    (hz : Ev (z ∈ win n)) (hh : Ev (h ∈ Set.Icc 0 1)) {D : ℝ} (hD : (n : ℝ) < D) :
    OrdOp b (j+m+δ*D) (amp (mid ρ δ) W a z h) := by
  refine ord_decay (fun _ => .of_forall (fun [_] => (produces_matK _).byRows)) hD fun p q s => ?_
  let d : Hy (Λ n) := p.1-q.1
  let ξ : Hy (V n) := qtCenter (1/2) p.1 q.1
  let M : Hy (Matrix J I ℂ) := entry (mid ρ δ) W a z h d ξ
  have hf : Shift.Factor b (j+m+δ*D) (freq d) ξ (‖M‖ * brk (freq d)^D) := by
    refine Shift.factor_of_decay good.nonneg (good.lt.trans_le good.le) fun E hE => ?_
    have hD' : 0 ≤ D := (Nat.cast_nonneg n).trans hD.le
    simpa only [mul_add, Real.rpow_add (brk_pos _), add_assoc, mul_assoc] using
      entry_decay good ha hW hz hh d ξ (add_nonneg hD' hE)
  have hd : ‖freq d‖ ≲[b] brk (freq d) :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _))
  simp only [mat_amp, ← mul_assoc]
  refine (((entry_sup M p.2 q.2).mul .rfl).mul .rfl).trans (hf.transfer ?_ ?_ s)
  · simpa only [ξ, qtCenter, add_sub_cancel_left, norm_smul] using
      Budget.Bound.mul_left (.const ‖(1/2 : ℝ)‖) hd
  · simpa only [d, freq_sub] using hd

/-! ## Loss reduction -/
structure Probe (s : ℝ) (v : Hy (FSeq n I)) : Prop where
  finite : Ev (FinSupp v)
  ball : Ev (Ball (vsob s) v 1)

section
variable (n I J b ρ δ)

/-- Estimate with loss `L` for the full class. -/
structure Amplify (L : ℝ) : Prop where
  bound {j m s r : ℝ} {W : Hy (PS n → ℝ)} {a : Hy (MSym n I J)}
      {z : Hy (V n)} {h : Hy ℝ} {u : Hy (FSeq n J)} {v : Hy (FSeq n I)}
      (ha : Symb b ρ δ m a) (hW : WSym b ρ δ j W)
      (hz : Ev (z ∈ win n)) (hh : Ev (h ∈ Set.Icc 0 1))
      (hu : Probe s u) (hv : Probe r v)
      (hs : j + m + L ≤ s + r) :
    ‖test u v (amp (mid ρ δ) W a z h)‖ ≲[b] 1

/-- Estimate with loss `L` just for ordinary Weyl quantization. -/
structure Weyl (L : ℝ) : Prop where
  bound {m s r : ℝ} {a : Hy (MSym n I J)} {u : Hy (FSeq n J)} {v : Hy (FSeq n I)}
      (ha : Symb b ρ δ m a)
      (hu : Probe s u) (hv : Probe r v)
      (hs : m + L ≤ s + r) :
    ‖test u v (weyl a)‖ ≲[b] 1

end

theorem Weyl.ord (e : Weyl n I J b ρ δ 0) (ha : Symb b ρ δ m a) :
    OrdOp b m (weyl a) := by
  refine .of_test (fun _ => .of_forall (fun [_] => (produces_qt _ _).byRows)) fun s =>
    .of_pair (fun v u hv hu hv' hu' =>
      e.bound ha (s := -s) (r := s+m) ⟨hu,?_⟩ ⟨hv,hv'⟩ (by linarith))
  rwa [vsob_neg]

variable {L s r : ℝ} {u : Hy (FSeq n J)} {v : Hy (FSeq n I)}

theorem Amplify.start (good : QTGood ρ δ) (hL : δ * (n+1 : ℝ) ≤ L) :
    Amplify n I J b ρ δ L where
  bound {j m s r W a z h u v} ha hW hz hh hu hv hs := by
    have ho := amp_order good ha hW hz hh (lt_add_one _)
    have hout := (ho.bd_dual (s := r) (t := s) (by linarith)).ap_one
      (x := v) ⟨_,hv.ball,Budget.Bound.rfl⟩
    have hi : OBall b ((vsob s)⁻¹)⁻¹ u 1 := by
      rw [inv_inv]
      exact ⟨_,hu.ball,Budget.Bound.rfl⟩
    simpa only [one_mul] using! hi.pair hout

theorem on_unit {f f' : Hy (ℝ → ℂ)}
    (hd : Ev (∀ x, HasDerivAt f (f' x) x))
    (hb : ∀ x : Hy ℝ, Ev (x ∈ Set.Icc 0 1) → ‖f' x‖ ≲[b] 1)
    (hh : Ev (h ∈ Set.Icc 0 1)) :
    ‖f h - f 0‖ ≲[b] 1 := by
  obtain ⟨C,hC,hpos,hw⟩ := Testable.uniformOn_const (fun x => x ∈ Set.Icc (0:ℝ) 1)
    (fun x => ‖f' x‖) 1 hb
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) hC
  filter_upwards [hpos,hw,hd,hh] with i hp hb' hd' hh'
  have ht := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd' x).hasDerivWithinAt)
    (fun x hx => (le_abs_self _).trans (hb' x hx))
    (Set.left_mem_Icc.mpr zero_le_one) hh'
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hh'.1] at ht
  exact ht.trans (mul_le_of_le_one_right hp hh'.2)

theorem bound_add {x y : Hy ℂ} (hx : ‖x‖ ≲[b] 1) (hy : ‖y‖ ≲[b] 1) :
    ‖x+y‖ ≲[b] 1 :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le ..))) (hx.add hy)

theorem bound_sum {F : Hy (K → ℂ)} (hs : ∀ i, ‖F i‖ ≲[b] 1) (s : Finset K) :
    ‖∑ i ∈ s, F i‖ ≲[b] 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, norm_zero]
    exact .zero
  | @insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact bound_add (hs i) ih

theorem bound_channel (good : QTGood ρ δ)
    (ha : Symb b ρ δ m a) (hW : WSym b ρ δ j W)
    (hz : Ev (z ∈ win n))
    {F : Hy ((PS n → ℝ) → MSym n I J → ℂ)}
    (hf : ∀ {j' m'} {U : Hy (PS n → ℝ)} {c : Hy (MSym n I J)},
      Symb b ρ δ m' c → WSym b ρ δ j' U →
      j' + m' = j + m - gain ρ δ → ‖F U c‖ ≲[b] 1) :
    ‖channel (mid ρ δ) W a z F‖ ≲[b] 1 := by
  have hR : WSym b ρ δ (mid ρ δ+j) (raise (mid ρ δ) W) :=
    (SymOn.brk_power good.le _).mul hW
  unfold channel
  refine bound_sum (fun i => bound_add ?_ ?_) _
  · simp only [norm_smul]
    exact Budget.Bound.mul_left (.const _) (hf (ha.px i) (hW.px i) (by unfold mid gain; ring))
  · simp only [norm_smul, Complex.norm_real]
    have hi : ‖z i‖ ≲[b] 1 := by
      refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.const (4*Moll.radius n))
      exact hz.mono fun h => (norm_le_pi_norm ..).trans (win_bound h)
    exact hi.mul_left (hf (ha.pξ i) hR (by unfold mid gain; ring))

theorem wsym_cd (hW : WSym b ρ δ j W) : Ev (ContDiff ℝ 1 W) := by
  have h : Ev (∀ p, ContDiffAt ℝ (1:ℕ) W p) :=
    ev_forall.mpr fun _ => hW.cdAt trivial le_top
  simpa using h.mono contDiff_iff_contDiffAt.mpr

namespace Amplify

variable (H : Amplify n I J b ρ δ L) (good : QTGood ρ δ)
  (ha : Symb b ρ δ m a) (hW : WSym b ρ δ j W)
  (hz : Ev (z ∈ win n)) (hu : Probe s u) (hv : Probe r v)

include ha hW hu hv

theorem deriv_ev : Ev (∀ g, HasDerivAt
    (fun h => test u v (amp (mid ρ δ) W a z h))
    (slope (mid ρ δ) W a z u v g) g) := by
  filter_upwards [wsym_cd hW, ha.symCD (j := 1) le_top, hu.finite, hv.finite] with i hw hc h1 h2
  exact fun g => amp_deriv _ hw hc _ _ h1 h2

include H good hz

theorem diff (hs : j+m + L - gain ρ δ ≤ s+r) (hh : Ev (h ∈ Set.Icc 0 1)) :
    ‖test u v (amp (mid ρ δ) W a z h) - test u v (amp (mid ρ δ) W a z 0)‖ ≲[b] 1 := by
  refine on_unit (f := fun g => test u v (amp (mid ρ δ) W a z g))
    (f' := slope (mid ρ δ) W a z u v) (deriv_ev (z := z) ha hW hu hv) (fun g hg => ?_) hh
  exact bound_channel good ha hW hz (fun hc hU he =>
    H.bound hc hU hz hg hu hv (by linarith))

theorem slope_diff (hs : j+m + L - (ρ-δ) ≤ s+r) (hh : Ev (h ∈ Set.Icc 0 1)) :
    ‖slope (mid ρ δ) W a z u v h - slope (mid ρ δ) W a z u v 0‖ ≲[b] 1 := by
  have he [UIdx] :
      slope (mid ρ δ) W a z u v h - slope (mid ρ δ) W a z u v 0 =
        channel (mid ρ δ) W a z (fun U c =>
          test u v (amp (mid ρ δ) U c z h) - test u v (amp (mid ρ δ) U c z 0)) := by
    simp only [slope, channel, smul_sub, ← Finset.sum_sub_distrib, add_sub_add_comm]
  simp only [he]
  exact bound_channel good ha hW hz (fun hc hU he' =>
    H.diff good hc hU hz hu hv (by rw [he']; unfold gain; linarith) hh)

theorem second (hs : j+m + L - (ρ-δ) ≤ s+r) :
    ‖test u v (amp (mid ρ δ) W a z 1) - slope (mid ρ δ) W a z u v 0 -
      test u v (amp (mid ρ δ) W a z 0)‖ ≲[b] 1 := by
  let D : Hy (ℝ → ℂ) := slope (mid ρ δ) W a z u v
  let F : Hy (ℝ → ℂ) := fun g => test u v (amp (mid ρ δ) W a z g) - g • D 0
  have hd : Ev (∀ g, HasDerivAt F (D g - D 0) g) := by
    filter_upwards [deriv_ev (z := z) ha hW hu hv] with i hi
    exact fun g => (hi g).sub (((hasDerivAt_id' g).smul_const _).congr_deriv (one_smul ..))
  simpa only [F, D, one_smul, zero_smul, sub_zero] using
    on_unit (f := F) (f' := fun x => D x - D 0) hd
      (fun _ hg => H.slope_diff good ha hW hz hu hv hs hg)
      (.of_forall (Set.right_mem_Icc.mpr zero_le_one))

end Amplify

theorem wsym_zero (hW : WSym b ρ δ j W) :
    Symb b ρ δ j (fun p : PS n => W (0,p.2)) := by
  refine ⟨fun _ => .of_forall (fun _ _ _ => rfl), fun p _ k hk => ?_⟩
  simpa only [symZoom, zoom, zero_smul, add_zero] using
    hW.zoom_at (z := (0,p.2)) trivial hk (w := (0,p.2)) (h := 0)
      (.of_forall (by intro; simp [zoom])) .zero .rfl

theorem Amplify.step (H : Amplify n I J b ρ δ L) (good : QTGood ρ δ)
    {L' : ℝ} (hL : L - gain ρ δ ≤ L') (hweyl : Weyl n I J b ρ δ L') :
    Amplify n I J b ρ δ L' where
  bound {j m s r W a z h u v} ha hW hz hh hu hv hs := by
    have hb : ‖test u v (amp (mid ρ δ) W a z 0)‖ ≲[b] 1 := by
      simp only [amp_zero]
      exact hweyl.bound (((wsym_zero hW).map Complex.ofRealCLM).smul ha) hu hv hs
    simpa only [sub_add_cancel] using
      bound_add (H.diff good ha hW hz hu hv (by linarith) hh) hb

/-- Abstract induction given the step improving the Weyl bound. -/
theorem amplify_all (good : QTGood ρ δ)
    (step : ∀ {L L' : ℝ}, Amplify n I J b ρ δ L → 0 ≤ L' →
      L - (ρ-δ) ≤ L' → Weyl n I J b ρ δ L') :
    Amplify n I J b ρ δ 0 ∧ Weyl n I J b ρ δ 0 := by
  have hg : 0 < gain ρ δ := half_pos (sub_pos.mpr good.lt)
  have aux (k : ℕ) {L} (h0 : 0 ≤ L) (h : δ * (n+1 : ℝ) ≤ L + k * gain ρ δ) :
      Amplify n I J b ρ δ L := by
    induction k generalizing L with
    | zero => exact Amplify.start good (by simpa using h)
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * gain ρ δ), ← add_assoc] at h
      have hA := ih (add_nonneg h0 hg.le) h
      exact hA.step good (by linarith) (step hA h0 (by unfold gain at *; linarith))
  obtain ⟨k,hk⟩ := exists_nat_gt (δ * (n+1 : ℝ) / gain ρ δ)
  have hA := aux k (le_refl 0) (by simpa using ((div_lt_iff₀ hg).mp hk).le)
  exact ⟨hA, step hA le_rfl (by linarith [good.lt])⟩

end Packet

namespace Packet

open MeasureTheory

variable {n : ℕ}

/-! ## Window -/

structure IsWindow (ψ : V n → ℝ) : Prop where
  cd : ContDiff ℝ ∞ ψ
  even (z) : ψ (-z) = ψ z
  supp {z} : ψ z ≠ 0 → ‖z‖ ≤ Moll.radius n
  mass : (∫ z, ψ z ^ 2) = (1 : ℝ)

def ψ (n : ℕ) : V n → ℝ :=
  Classical.epsilon IsWindow

theorem window (n : ℕ) : IsWindow (ψ n) := by
  have hp := Moll.radius_pos n
  let p : ContDiffBump (0 : V n) :=
    ⟨Moll.radius n / 2, Moll.radius n, half_pos hp, half_lt_self hp⟩
  let m : ℝ := ∫ z, p z ^ 2
  have hm : 0 < m := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := 0)
      (p.continuous.pow 2) ((p.continuous.pow 2).integrable_of_hasCompactSupport ?_)
      (fun _ => sq_nonneg _) ?_
    · apply HasCompactSupport.of_support_subset_isCompact p.hasCompactSupport
      intro z hz
      exact subset_tsupport p (fun he => hz (show p z ^ 2 = 0 by rw [he]; norm_num))
    · exact pow_ne_zero _ (p.pos_of_mem_ball (Metric.mem_ball_self hp)).ne'
  apply Classical.epsilon_spec
  refine ⟨fun z => p z / Real.sqrt m, p.contDiff.div_const _, (fun z => by rw [p.neg]), ?_, ?_⟩
  · intro z hz
    have hs : z ∈ Function.support p := fun he => hz (by rw [he, zero_div])
    rw [p.support_eq] at hs
    exact mem_closedBall_zero_iff.mp (Metric.ball_subset_closedBall hs)
  · simp only [div_pow, Real.sq_sqrt hm.le, integral_div]
    exact div_self hm.ne'

/-- Real window for the packet centered at η. -/
def q (t : ℝ) (ξ η : V n) : ℝ :=
  brk ξ ^ (-(t*n)/2) * ψ n (brk ξ ^ (-t) • (η-ξ))

/-- The new weight `W` after recentering. -/
def windowAmp (t : ℝ) (z : V n) : PS n → ℝ :=
  fun p => brk p.2 ^ (t*n) *
    (q t (p.2 + (1/2:ℝ) • p.1) (p.2 + brk p.2 ^ t • z) *
     q t (p.2 - (1/2:ℝ) • p.1) (p.2 + brk p.2 ^ t • z))

theorem recenter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V n → E) (t : ℝ) (ξ : V n) :
    (∫ η, f η) = ∫ z, brk ξ ^ (t*n) • f (ξ + brk ξ ^ t • z) := by
  have hp := brk_pos ξ
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun y => f (ξ+y)) (brk ξ ^ t) (hR := by positivity)
  have hn : Module.finrank ℝ (V n) = n := by simp [V]
  rw [integral_smul, he, integral_add_left_eq_self, hn,
      Real.rpow_mul_natCast hp.le, smul_inv_smul₀ (by positivity)]

theorem q_cont (t) (ξ : V n) : Continuous (q t ξ) :=
  continuous_const.mul ((window n).cd.continuous.comp
    (continuous_const.fun_smul (continuous_id.sub continuous_const)))

theorem windowAmp_cont (t) (p : PS n) : Continuous (fun z => windowAmp t z p) := by
  have hf := continuous_const (y := p.2) |>.add
    ((continuous_const (y := brk p.2 ^ t)).smul (continuous_id (X := V n)))
  unfold windowAmp
  exact continuous_const.fun_mul (((q_cont ..).comp hf).fun_mul ((q_cont ..).comp hf))

theorem q_bound {t} {ξ η : V n} (h : q t ξ η ≠ 0) :
    ‖η-ξ‖ ≤ Moll.radius n * brk ξ ^ t := by
  have hp := brk_pos ξ
  unfold q at h
  have hz := (window n).supp (right_ne_zero_of_mul h)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_neg hp.le,
    inv_mul_eq_div] at hz
  exact (div_le_iff₀ (by positivity)).mp hz

theorem q_compact (t) (ξ : V n) : HasCompactSupport (q t ξ) :=
  .of_support_subset_isCompact (isCompact_closedBall ξ (Moll.radius n * brk ξ ^ t))
    (fun _ h => Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact q_bound h))

theorem q_center (t : ℝ) (ξ z : V n) :
    brk ξ ^ (t*n) * (q t ξ (ξ + brk ξ ^ t • z)) ^ 2 = ψ n z ^ 2 := by
  have hp := brk_pos ξ
  rw [q, add_sub_cancel_left, smul_smul, ← Real.rpow_add hp, neg_add_cancel,
    Real.rpow_zero, one_smul, mul_pow, ← mul_assoc, sq, ← Real.rpow_add hp,
    ← Real.rpow_add hp, add_halves, add_neg_cancel, Real.rpow_zero, one_mul]

theorem q_mass (t) (ξ : V n) : (∫ η, q t ξ η ^ 2) = 1 := by
  rw [recenter _ t ξ]
  simp only [smul_eq_mul, q_center, (window n).mass]

variable {ρ δ t : ℝ}

theorem brk_compare (ht : t ≤ 1) {ξ η : V n}
    (h : ‖η-ξ‖ ≤ 2 * Moll.radius n * brk ξ ^ t) :
    brk ξ ≤ 2 * brk η ∧ brk η ≤ 2 * brk ξ := by
  have hp : 0 < brk ξ ^ t := Real.rpow_pos_of_pos (brk_pos _) _
  have hz : ‖(brk ξ ^ t)⁻¹ • (η-ξ)‖ ≤ 4 * Moll.radius n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
    exact ((div_le_iff₀ hp).mpr h).trans (by linarith [Moll.radius_pos n])
  have hb := Moll.brk_shift_le ht ξ hz
  rw [smul_inv_smul₀ hp.ne', add_sub_cancel, abs_le] at hb
  constructor <;> linarith

theorem q_compare (ht : t ≤ 1) {ξ η : V n} (h : q t ξ η ≠ 0) (s : ℝ) :
    brk η ^ s ≤ (2:ℝ) ^ |s| * brk ξ ^ s := by
  have hh : ‖η-ξ‖ ≤ 2 * Moll.radius n * brk ξ ^ t := by
    rw [mul_assoc]
    linarith [q_bound h, norm_nonneg (η-ξ)]
  obtain ⟨h1,h2⟩ := brk_compare ht hh
  exact rpow_le_mul_of_le (brk_pos _) (brk_pos _) h2 h1 s

theorem overlap (h0 : 0 ≤ t) (ht : t ≤ 1) {ξ d e : V n}
    (h1 : q t (ξ+d) (ξ+e) ≠ 0) (h2 : q t (ξ-d) (ξ+e) ≠ 0) :
    max ‖d‖ ‖e‖ ≤ 2 * Moll.radius n * brk ξ ^ t := by
  obtain ⟨η,hη,hp,hm⟩ : ∃ η : V n, ‖ξ-η‖ = ‖d‖ ∧
      brk (ξ+d) ^ t ≤ brk η ^ t ∧ brk (ξ-d) ^ t ≤ brk η ^ t := by
    rcases le_total (brk (ξ+d) ^ t) (brk (ξ-d) ^ t) with h|h
    · exact ⟨_, by simp, h, le_rfl⟩
    · exact ⟨_, by simp, le_rfl, h⟩
  have hr := (Moll.radius_pos n).le
  have hp' : ‖e-d‖ ≤ Moll.radius n * brk η ^ t := by
    simpa using (q_bound h1).trans (mul_le_mul_of_nonneg_left hp hr)
  have hm' : ‖e+d‖ ≤ Moll.radius n * brk η ^ t := by
    rw [show e+d = ξ+e-(ξ-d) by abel]
    exact (q_bound h2).trans (mul_le_mul_of_nonneg_left hm hr)
  have h : max ‖d‖ ‖e‖ ≤ Moll.radius n * brk η ^ t := by
    have norm_add_self (x : V n) : ‖x+x‖ = 2 * ‖x‖ := by
      rw [← two_smul ℝ, norm_smul]
      norm_num
    have hd := norm_sub_le (e+d) (e-d)
    have he := norm_add_le (e+d) (e-d)
    rw [show e+d-(e-d) = d+d by abel, norm_add_self] at hd
    rw [show e+d+(e-d) = e+e by abel, norm_add_self] at he
    exact max_le (by linarith only [hd,hp',hm']) (by linarith only [he,hp',hm'])
  have hh : ‖ξ-η‖ ≤ 2 * Moll.radius n * brk η ^ t := by
    rw [hη, mul_assoc]
    linarith only [(le_max_left ..).trans h, norm_nonneg d]
  obtain ⟨ha,hb⟩ := brk_compare ht hh
  have hx := rpow_le_mul_of_le (brk_pos _) (brk_pos _) ha hb t
  refine h.trans ?_
  rw [mul_comm 2 (Moll.radius n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (brk_pos _).le _))) hr
  rw [abs_of_nonneg h0]
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht

def Small (t : ℝ) (p : PS n) : Prop :=
  ‖(1/2:ℝ) • p.1‖ ≤ 2 * Moll.radius n * brk p.2 ^ t

theorem small_closed (t : ℝ) : IsClosed {p : PS n | Small t p} :=
  isClosed_le (continuous_const.fun_smul continuous_fst).norm
    (continuous_const.fun_mul ((continuous_brk.comp continuous_snd).rpow_const
      (fun _ => Or.inl (brk_pos _).ne')))

theorem windowAmp_support (h0 : 0 ≤ t) (ht : t ≤ 1) {p : PS n} {z}
    (h : windowAmp t z p ≠ 0) :
    Small t p ∧ z ∈ win n := by
  unfold windowAmp at h
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp (right_ne_zero_of_mul h)
  obtain ⟨ha,hb⟩ := max_le_iff.mp (overlap h0 ht h1 h2)
  refine ⟨ha, mem_closedBall_zero_iff.mpr ?_⟩
  have hp := Real.rpow_pos_of_pos (brk_pos p.2) t
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_comm] at hb
  exact (le_of_mul_le_mul_right hb hp).trans (by linarith [Moll.radius_pos n])

variable {b : Budget}

theorem window_jet (z : Hy (V n)) (j : ℕ) : JetAt b j 1 (ψ n) z := by
  by_cases h : Ev (z ∈ Metric.closedBall 0 (Moll.radius n))
  · exact .of_compact (isCompact_closedBall ..)
      (fun _ _ => ((window n).cd.of_le
        (WithTop.coe_le_coe.mpr (show (j:ℕ∞) ≤ _ from le_top))).contDiffAt) h
  refine JetAt.zero.congr ?_
  filter_upwards [ev_not.mpr h] with i hi
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hi] with y hy
  exact not_not.mp fun hn => hy (mem_closedBall_zero_iff.mpr ((window n).supp hn))

abbrev OnSmall (b : Budget) (ρ t m : ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Hy (PS n → E)) :=
  SymOn b False (fun p => Ev (Small t p)) ρ (-t) m ⊤ f

theorem half_small : OnSmall b ρ t t (fun p : PS n => (1/2:ℝ) • p.1) := by
  refine ⟨False.elim, fun p hp j _ => ?_⟩
  simp only [symZoom, zoom, neg_neg, smul_add, smul_smul]
  refine JetAt.add (JetAt.const ?_) ?_
  · exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) hp)
      (Budget.Bound.mul_left (.const _) .rfl)
  · have hf : JetAt b j 1 (fun x : PS n => x.1) 0 :=
      (JetAt.id (.const _)).fst
    have hc : (1/2:ℝ) * brk p.2^t ≲[b] brk p.2^t :=
      Budget.Bound.mul_left (.const _) .rfl
    simpa only [mul_one] using hf.const_smul hc

theorem q_small (hρ : ρ ≤ 1) (ht : t ≤ 1) {z : Hy (V n)} (hz : ‖z‖ ≲[b] 1)
    (d : PS n → V n) (hd : OnSmall b ρ t t d)
    (hb : ∀ p, Small t p → ‖d p‖ ≤ 2 * Moll.radius n * brk p.2 ^ t) :
    OnSmall b ρ t (-(t*n)/2)
      (fun p => q t (p.2+d p) (p.2+brk p.2 ^ t • z)) := by
  let k : PS n → V n := fun p => p.2 + d p
  have hk : OnSmall b ρ t 1 k :=
    (SymOn.frequency hρ).add (hd.mono_order ht)
  have he (p : Hy (PS n)) (hp : Ev (Small t p)) : brk p.2 ≐[b] brk (k p) := by
    have he' : Ev (brk p.2 ≤ 2*brk (k p) ∧ brk (k p) ≤ 2*brk p.2) := by
      filter_upwards [hp] with i hi
      exact brk_compare ht (by simpa only [k, add_sub_cancel_left] using hb p hi)
    constructor
    · exact Budget.Bound.trans (.of_le (.of_forall (brk_pos _).le) (he'.mono And.left))
        (Budget.Bound.mul_left (.const _) .rfl)
    · exact Budget.Bound.trans (.of_le (.of_forall (brk_pos _).le) (he'.mono And.right))
        (Budget.Bound.mul_left (.const _) .rfl)
  have hpowers (s : ℝ) : OnSmall b ρ t s (fun p => brk (k p)^s) := by
    refine ⟨False.elim, fun p hp j hj => ?_⟩
    refine (jetAt_brk_power (f := fun x => k (symZoom ρ (-t) p x)) (x := 0) ?_ s).mono ?_
    · refine (hk.jetAt p hp j hj).mono ?_
      simpa only [symZoom_zero, Real.rpow_one] using (he p hp).1
    · simpa only [symZoom_zero] using (brk_pow_same (he p hp) s).2
  have hdiff : OnSmall b ρ t t (fun p => brk p.2^t • z - d p) :=
    (((SymOn.brk_power hρ t).smul (SymOn.const_bound hz)).cong_order (add_zero _)).sub hd
  simp only [q, add_sub_add_left_eq_sub]
  refine ((hpowers _).mul (l := 0) ?_).cong_order (add_zero _)
  refine (((hpowers (-t)).smul hdiff).cong_order (neg_add_cancel t)).post
    (g := ψ n) (fun p _ j _ => ?_)
  simp only [Real.rpow_zero]
  exact window_jet _ _

theorem wsym_of_small {W : Hy (PS n → ℝ)} {m : ℝ}
    (hs : OnSmall b ρ (mid ρ δ) m W)
    (hf : Ev (∀ p, W p ≠ 0 → Small (mid ρ δ) p)) :
    WSym b ρ δ m W := by
  refine ⟨False.elim, fun p _ j hj => ?_⟩
  by_cases hp : Ev (Small (mid ρ δ) p)
  · exact hs.jetAt p hp j hj
  have e : SymOn b False (fun v => Ev (¬Small (mid ρ δ) v)) ρ (-mid ρ δ) m ⊤ W := by
    refine SymOn.zero.germ_congr False.elim ?_
    intro v hv
    filter_upwards [hv, hf] with i hi hf'
    filter_upwards [(small_closed (mid ρ δ)).isOpen_compl.mem_nhds hi] with x hx
    exact not_not.mp fun hn => hx (hf' _ hn)
  exact e.jetAt p (ev_not.mpr hp) j hj

theorem windowAmp_wsym (good : QTGood ρ δ) {z : Hy (V n)} (hz : Ev (z ∈ win n)) :
    WSym b ρ δ 0 (windowAmp (mid ρ δ) z) := by
  have hz' : ‖z‖ ≲[b] 1 :=
    Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (hz.mono win_bound)) (.const _)
  have h0 : 0 ≤ mid ρ δ := by unfold mid; linarith [good.nonneg, good.lt]
  refine wsym_of_small ?_ (.of_forall (fun _ hn => (windowAmp_support h0 (mid_le good) hn).1))
  have h1 := q_small good.le (mid_le good) hz' _ half_small (fun _ h => h)
  have h2 := q_small good.le (mid_le good) hz' _ half_small.neg (fun _ h => (norm_neg _).trans_le h)
  unfold windowAmp
  simp only [sub_eq_add_neg]
  exact ((SymOn.brk_power good.le _).mul (h1.mul h2)).cong_order (by ring)

theorem windowAmp_zero (t) (z ξ : V n) :
    windowAmp t z (0,ξ) = ψ n z ^ 2 := by
  simpa only [windowAmp, smul_zero, add_zero, sub_zero, sq] using q_center t ξ z

theorem px_windowAmp (t) (z ξ : V n) (i) : px i (windowAmp t z) (0,ξ) = 0 := by
  unfold px
  let W := windowAmp t z
  by_cases h : DifferentiableAt ℝ W (0,ξ)
  · have hlin (v : V n) :
        HasDerivAt (fun s : ℝ => W (s • v,ξ)) (fderiv ℝ W (0,ξ) (v,0)) 0 := by
      have hd : HasDerivAt (fun s : ℝ => (s • v,ξ)) (v,0) 0 :=
        (((hasDerivAt_id' (0:ℝ)).smul_const v).congr_deriv (one_smul ..)).prodMk
          (hasDerivAt_const ..)
      exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using h.hasFDerivAt) hd
    have e (v : V n) (s : ℝ) : W (s • -v,ξ) = W (s • v,ξ) := by
      simp only [W, windowAmp, smul_neg, sub_eq_add_neg, neg_neg]
      rw [mul_comm (q ..)]
    let v : V n := Pi.single i 1
    have hd := hlin (-v)
    simp only [e, show ((-v,0) : PS n) = -(v,0) by ext <;> simp, map_neg] at hd
    exact neg_eq_self.mp (hd.unique (hlin v))
  · change fderiv ℝ W _ _ = _
    rw [fderiv_zero_of_not_differentiableAt h]
    rfl

/-! ## Averaging the amplitude -/

variable {I J : Type} [Fintype I]

def launch (t : ℝ) (a : MSym n I J) (z : V n) : FOp n I J :=
  amp t (windowAmp t z) a z 1

def miss (t : ℝ) (a : MSym n I J) (u : FSeq n J) (v : FSeq n I) (z : V n) : ℂ :=
  test u v (launch t a z) - (ψ n z ^ 2 : ℝ) • test u v (weyl a)

def packet (t : ℝ) (a : MSym n I J) (u : FSeq n J) (v : FSeq n I) : ℂ :=
  ∫ z, test u v (launch t a z)

theorem zero_launch (t) (a : MSym n I J) (u v z) :
    test u v (amp t (windowAmp t z) a z 0) =
      (ψ n z ^ 2 : ℝ) • test u v (weyl a) := by
  simp only [amp_zero, windowAmp_zero]
  change test u v (weyl ((↑(ψ n z ^ 2 : ℝ) : ℂ) • a)) = _
  rw [map_smul, map_smul, Complex.coe_smul]

theorem slope_neg [Fintype J] (t) (a : MSym n I J) (u v z) :
    slope t (windowAmp t (-z)) a (-z) u v 0 = -slope t (windowAmp t z) a z u v 0 := by
  simp only [slope, channel, amp_zero, px_windowAmp, raise, windowAmp_zero,
    (window n).even, Pi.neg_apply, Complex.ofReal_neg, neg_smul, Complex.ofReal_zero, zero_smul]
  simp only [show (fun _ => 0) = (0 : MSym n I J) from rfl, map_zero,
    smul_zero, zero_add, Finset.sum_neg_distrib]

theorem win_compact (n : ℕ) : IsCompact (win n) := isCompact_closedBall ..

theorem launch_vanish (h0 : 0 ≤ t) (ht : t ≤ 1) (a : MSym n I J)
    {z} (hz : z ∉ win n) : launch t a z = 0 := by
  have hw (p) : windowAmp t z p = 0 :=
    not_not.mp fun hn => hz (windowAmp_support h0 ht hn).2
  unfold launch amp
  simp only [entry, hw, Complex.ofReal_zero, zero_smul]
  exact map_zero _

theorem miss_vanish (h0 : 0 ≤ t) (ht : t ≤ 1) (a : MSym n I J)
    (u v) {z} (hz : z ∉ win n) : miss t a u v z = 0 := by
  have he : ψ n z = 0 := by
    by_contra h
    exact hz (mem_closedBall_zero_iff.mpr
      (((window n).supp h).trans (by linarith [Moll.radius_pos n])))
  simp [miss, launch_vanish h0 ht a hz, he]

theorem ψ_integrable : Integrable (fun z => ψ n z ^ 2) :=
  of_not_not fun h => one_ne_zero ((window n).mass.symm.trans (integral_undef h))

section

variable (h0 : 0 ≤ t) (ht : t ≤ 1) {a : MSym n I J} (ha : Continuous a)
include h0 ht ha

theorem launch_int (p k) : Integrable (fun z => mat (launch t a z) p k) := by
  apply Continuous.integrable_of_hasCompactSupport
  · simp only [launch, mat_amp, entry, Matrix.smul_apply]
    apply Continuous.fun_smul (Complex.continuous_ofReal.comp (windowAmp_cont ..))
    have hf := (continuous_xhat ha (p.1-k.1))
    exact (hf.comp (continuous_const.fun_add
      (continuous_const.fun_smul (continuous_const.fun_smul continuous_id)))).matrix_elem ..
  · refine .of_support_subset_isCompact (win_compact _) (fun z hz => by
      by_contra hn
      exact hz (by beta_reduce; rw [launch_vanish h0 ht _ hn, mat_zero]))

variable {u : FSeq n J} {v : FSeq n I} (hu : FinSupp u) (hv : FinSupp v)
include hu hv

theorem miss_int : Integrable (miss t a u v) :=
  (test_integrable hu hv (launch_int h0 ht ha)).sub (ψ_integrable.smul_const _)

theorem miss_integral :
    (∫ z, miss t a u v z) = packet t a u v - test u v (weyl a) := by
  unfold miss packet
  rw [integral_sub (test_integrable hu hv (launch_int h0 ht ha))
      (ψ_integrable.smul_const _), integral_smul_const, (window n).mass, one_smul]

omit h0 ht ha hu hv in
theorem win_neg {z : V n} : -z ∈ win n ↔ z ∈ win n := by simp [win]

theorem miss_bound {C : ℝ} (hc : ∀ z ∈ win n, ‖miss t a u v z + miss t a u v (-z)‖ ≤ C) :
    ‖packet t a u v - test u v (weyl a)‖ ≤ C * volume.real (win n) := by
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun z => miss t a u v z + miss t a u v (-z)) (win_compact _).measure_lt_top hc
  have hi := miss_int h0 ht ha hu hv
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_add hi hi.comp_neg,
    integral_neg_eq_self, miss_integral h0 ht ha hu hv, ← two_smul ℝ, norm_smul] at hb
  · exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)) hb
  · intro z hz
    rw [miss_vanish h0 ht _ _ _ hz, miss_vanish h0 ht _ _ _ (mt win_neg.mp hz), add_zero]

end

theorem mid_nonneg (good : QTGood ρ δ) : 0 ≤ mid ρ δ := by
  unfold mid; linarith [good.nonneg, good.lt]

section

variable [Fintype J] {L s r m : ℝ}
  {a : Hy (MSym n I J)} {u : Hy (FSeq n J)} {v : Hy (FSeq n I)}

/-- Packet-to-Weyl comparison to second order, with current loss. -/
theorem Amplify.approx (H : Amplify n I J b ρ δ L) (good : QTGood ρ δ)
    (ha : Symb b ρ δ m a) (hu : Probe s u) (hv : Probe r v)
    (hs : m + L - (ρ-δ) ≤ s+r) :
    ‖packet (mid ρ δ) a u v - test u v (weyl a)‖ ≲[b] 1 := by
  let t := mid ρ δ
  have hp (z : Hy (V n)) (hz : Ev (z ∈ win n)) :
      ‖miss t a u v z - slope t (windowAmp t z) a z u v 0‖ ≲[b] 1 := by
    simp only [miss, sub_right_comm _ _ (slope ..), ← zero_launch t, launch]
    exact H.second good ha (windowAmp_wsym good hz) hz hu hv (by rwa [zero_add])
  have hb (z : Hy (V n)) (hz : Ev (z ∈ win n)) :
      ‖miss t a u v z + miss t a u v (-z)‖ ≲[b] 1 := by
    simpa only [slope_neg, sub_add_sub_comm, add_neg_cancel, sub_zero] using
      bound_add (hp z hz) (hp (-z) (hz.mono win_neg.mpr))
  obtain ⟨C,hC,_,h⟩ := Testable.uniformOn_const (fun z => z ∈ win n)
    (fun z => ‖miss t a u v z + miss t a u v (-z)‖) 1 hb
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (hC.mul_left (.const (volume.real (win n))))
  filter_upwards [ha.continuous, hu.finite, hv.finite, h] with i hi h1 h2 hc
  exact miss_bound (mid_nonneg good) (mid_le good) hi h1 h2
    (fun z hz => (le_abs_self _).trans (hc z hz))

end

/-! ## Return to ordinary frequency packets -/

def focus (t : ℝ) (η : V n) : FOp n J J :=
  diagOp (fun p => q t (freq p.1) η)

def slice (t : ℝ) (a : MSym n I J) (η : V n) : FOp n I J :=
  focus t η ∘ₗ vmulOp (fun x => a (x,η)) ∘ₗ focus t η

theorem test_slice (t) (a : MSym n I J) (u v η) :
    test u v (slice t a η) =
      pair (focus t η u) (vmulOp (fun x => a (x,η)) (focus t η v)) := by
  have he : star (fun p : Λ n × J => (q t (freq p.1) η : ℂ)) =
      (fun p : Λ n × J => (q t (freq p.1) η : ℂ)) := funext fun _ => Complex.conj_ofReal _
  unfold focus
  rw [pair_diagOp, he]
  rfl

theorem mat_slice (t) (a : MSym n I J) (η p k) :
    mat (slice t a η) p k =
      (q t (freq p.1) η * q t (freq k.1) η : ℝ) • xhat a (p.1-k.1) η p.2 k.2 := by
  rcases p with ⟨_,_⟩
  rcases k with ⟨_,_⟩
  rw [slice, focus, focus, mat_diagOp_comp, mat_comp_diagOp, mat_vmulOp,
      Complex.real_smul, Complex.ofReal_mul, mul_assoc, mul_comm (manalyze _ _ _ _)]
  rfl

theorem slice_int {a : MSym n I J} (ha : Continuous a) (t p k) :
    Integrable (fun η => mat (slice t a η) p k) := by
  simp only [mat_slice]
  refine Continuous.integrable_of_hasCompactSupport
    (((q_cont ..).fun_mul (q_cont ..)).fun_smul
      ((continuous_xhat ha _).matrix_elem ..)) ?_
  exact ((q_compact t (freq p.1)).mul_right (f' := q t (freq k.1))).smul_right
    (f' := fun η => xhat a (p.1-k.1) η p.2 k.2)

theorem mat_slice_integral (a : MSym n I J) (t p k) :
    (∫ η, mat (slice t a η) p k) = ∫ z, mat (launch t a z) p k := by
  let ξ := qtCenter (1/2) p.1 k.1
  have ho : ξ + (1/2:ℝ) • freq (p.1-k.1) = freq p.1 := by
    unfold ξ qtCenter
    rw [add_assoc, ← add_smul, add_halves, one_smul, freq_sub, add_sub_cancel]
  have hi : ξ - (1/2:ℝ) • freq (p.1-k.1) = freq k.1 := add_sub_cancel_right ..
  rw [recenter _ t ξ]
  unfold ξ at *
  simp only [mat_slice, launch, mat_amp, entry, one_smul, windowAmp, ho, hi,
    Matrix.smul_apply, Complex.coe_smul, mul_smul]

theorem packet_eq (h0 : 0 ≤ t) (ht : t ≤ 1)
    {a : MSym n I J} (ha : Continuous a)
    {u v} (hu : FinSupp u) (hv : FinSupp v) :
    packet t a u v = ∫ η, test u v (slice t a η) := by
  rw [packet, test_integral hu hv (launch_int h0 ht ha),
    test_integral hu hv (slice_int ha t)]
  simp only [mat_slice_integral]

/-! ## Packet bounds -/

section

variable {u : FSeq n J}

theorem finite_focus (hu : FinSupp u) (t η) : FinSupp (focus t η u) :=
  hu.diagOp _

theorem energy_eq (hu : FinSupp u) (t η) (w) :
    wnorm w (focus t η u) ^ 2 =
      ∑ p ∈ hu.finset, (w p * ‖u p‖)^2 * q t (freq p.1) η ^ 2 := by
  have h : ∀ p ∉ hu.finset, focus t η u p = 0 := fun p hp => by
    rw [focus, diagOp_apply, hu.zero_off p hp, mul_zero]
  rw [((finite_focus hu t η).fits w).energy.unique (fin_energy h w)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [focus, diagOp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_comm |q ..|, ← mul_assoc, mul_pow, sq_abs]

theorem energy_integral (hu : FinSupp u) (t) (w) :
    Integrable (fun η => wnorm w (focus t η u) ^ 2) ∧
    (∫ η, wnorm w (focus t η u) ^ 2) = wnorm w u ^ 2 := by
  have h (ξ : V n) : Integrable (fun η => q t ξ η ^ 2) :=
    of_not_not fun hn => one_ne_zero ((q_mass t ξ).symm.trans (integral_undef hn))
  simp only [energy_eq hu]
  constructor
  · exact integrable_finsetSum _ fun _ _ => (h _).const_mul _
  · rw [integral_finsetSum _ (fun _ _ => (h _).const_mul _)]
    simp only [integral_const_mul, q_mass, mul_one]
    exact (fin_energy hu.zero_off w).unique (hu.fits w).energy

theorem focus_weight (ht : t ≤ 1) (hu : FinSupp u) (s : ℝ) (η : V n) :
    brk η ^ s * wnorm 1 (focus t η u) ≤
      (2:ℝ) ^ |s| * wnorm (vsob s) (focus t η u) := by
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (wnorm_nonneg ..))
  rw [mul_pow, mul_pow _ (wnorm (vsob s) _), energy_eq hu, energy_eq hu,
      Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h : q t (freq p.1) η = 0
  · simp [h]
  rw [← mul_assoc, ← mul_assoc _ _ (_^2), Wt.one_apply, one_mul,
      ← mul_pow, ← mul_pow ((2:ℝ)^|s|), ← mul_assoc _ (vsob s _)]
  have hp := brk_pos η
  gcongr
  exact q_compare ht h s

end

section

variable [Fintype J] {s r C : ℝ} {a : MSym n I J} {u : FSeq n J} {v : FSeq n I}

private theorem pay {U V U' V' a b c d C : ℝ}
    (hu : a * U ≤ c * U') (hv : b * V ≤ d * V')
    (h1 : 0 ≤ a * U) (h2 : 0 ≤ b * V) (hc : 0 ≤ c * d) (hC : 0 ≤ C) :
    U * (C * (a*b) * V) ≤ C * (c*d) * (U'^2 + V'^2) := by
  rw [mul_assoc C (c*d), show U * (C * (a*b) * V) = C * ((a * U)*(b * V)) by ring]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul hu hv h2 (h1.trans hu)).trans ?_) hC
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (U'-V')]) hc

theorem packet_norm (h0 : 0 ≤ t) (ht : t ≤ 1) (ha : Continuous a)
    (hu : FinSupp u) (hv : FinSupp v)
    (bu : Ball (vsob s) u 1) (bv : Ball (vsob r) v 1)
    (hC : 0 ≤ C) (hb : ∀ p, ‖a p‖ ≤ C * brk p.2 ^ (s+r)) :
    ‖packet t a u v‖ ≤
      Fintype.card J * (Fintype.card I : ℝ) * C * (2 ^ |s| * 2 ^ |r|) * 2 := by
  let K : ℝ := Fintype.card J * (Fintype.card I : ℝ) * C
  have hK : 0 ≤ K := by unfold K; positivity
  have hp (η : V n) :
      ‖test u v (slice t a η)‖ ≤ K * (2 ^ |s| * 2 ^ |r|) *
        (wnorm (vsob s) (focus t η u) ^ 2 + wnorm (vsob r) (focus t η v) ^ 2) := by
    have hbr := brk_pos η
    have hm : Bd 1 1 (vmulOp (fun x => a (x,η))) (K * (brk η ^ s * brk η ^ r)) := by
      unfold K
      rw [mul_assoc _ C, ← Real.rpow_add hbr]
      exact bd_vmulOp (ha.comp (continuous_id.prodMk continuous_const))
        (fun x _ _ => (Matrix.norm_entry_le_entrywise_sup_norm _).trans (hb (x,η)))
    rw [test_slice]
    exact (((finite_focus hu t η).fits _).self.pair_le_one
      (hm.ap ((finite_focus hv t η).fits _).self)).trans
      (pay (focus_weight ht hu ..) (focus_weight ht hv ..)
        (mul_nonneg (by positivity) (wnorm_nonneg ..))
        (mul_nonneg (by positivity) (wnorm_nonneg ..)) (by positivity) hK)
  obtain ⟨iu,eu⟩ := energy_integral hu t (vsob s)
  obtain ⟨iv,ev⟩ := energy_integral hv t (vsob r)
  rw [packet_eq h0 ht ha hu hv]
  refine le_trans (norm_integral_le_of_norm_le ((iu.add iv).const_mul _) (.of_forall hp)) ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add iu iv, eu, ev]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show (2:ℝ) = 1^2 + 1^2 by norm_num]
  exact add_le_add (pow_le_pow_left₀ (wnorm_nonneg ..) bu.wnorm_le _)
    (pow_le_pow_left₀ (wnorm_nonneg ..) bv.wnorm_le _)

end

theorem sup_sq (v : I → ℂ) : ‖v‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

section

variable {C r : ℝ} {u : FSeq n I}

theorem mul_upper {M : V n → Matrix I I ℂ} (hm : Continuous M)
    (hu : FinSupp u) (hC : 0 ≤ C)
    (hb : ∀ x v, (star v ⬝ᵥ M x *ᵥ v).re ≤ C * ‖v‖ ^ 2) :
    (pair u (vmulOp M u)).re ≤ C * wnorm 1 u ^ 2 := by
  have hf := continuous_vsynth hu.summable
  have hg := hm.matrix_mulVec hf
  have he := pair_vanalyze (memLp_tvol hf 2) (memLp_tvol hg 2)
  have hv := wnorm_vanalyze_sq (memLp_tvol hf 2)
  rw [vanalyze_vsynth' hu.summable] at he hv
  rw [hu.vmulOp_apply, he, hv, ← integral_const_mul]
  have hi := integrable_tvol (hf.star.dotProduct hg)
  refine Eq.trans_le (integral_re hi).symm (integral_mono hi.re ?_ ?_)
  · exact (integrable_tvol (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hf).norm.pow 2)).const_mul _
  · exact fun x => (hb x _).trans (mul_le_mul_of_nonneg_left (sup_sq _) hC)

theorem packet_upper (h0 : 0 ≤ t) (ht : t ≤ 1)
    {a : MSym n I I} (ha : Continuous a) (hu : FinSupp u)
    (bu : Ball (vsob (r/2)) u 1)
    (hC : 0 ≤ C)
    (hb : ∀ p v, (star v ⬝ᵥ a p *ᵥ v).re ≤ C * brk p.2 ^ r * ‖v‖ ^ 2) :
    (packet t a u u).re ≤ C * (2 ^ |r/2|)^2 := by
  have hp (η : V n) :
      (test u u (slice t a η)).re ≤
        C * (2 ^ |r/2|)^2 * wnorm (vsob (r/2)) (focus t η u)^2 := by
    rw [test_slice]
    have hbr := brk_pos η
    refine (mul_upper (C := C * brk η ^ r) (ha.comp (continuous_id.prodMk continuous_const))
      (finite_focus hu t η) (by positivity) (fun x => hb (x,η))).trans ?_
    rw [mul_assoc, mul_assoc C, ← mul_pow]
    have he : brk η ^ r = (brk η ^ (r/2))^2 := by rw [sq, ← Real.rpow_add hbr, add_halves]
    rw [he, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (by positivity) (wnorm_nonneg ..)) (focus_weight ht hu ..) _) hC
  have hi := test_integrable hu hu (slice_int ha t)
  obtain ⟨iu,eu⟩ := energy_integral hu t (vsob (r/2))
  rw [packet_eq h0 ht ha hu hu]
  refine Eq.trans_le (integral_re hi).symm
    ((integral_mono hi.re (iu.const_mul _) hp).trans ?_)
  rw [integral_const_mul, eu]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (wnorm_nonneg ..) bu.wnorm_le)

end

section
variable [Fintype J]

theorem packet_bound (good : QTGood ρ δ)
    {s r : ℝ} {a : Hy (MSym n I J)} {u : Hy (FSeq n J)} {v : Hy (FSeq n I)}
    (ha : Symb b ρ δ (s+r) a) (hu : Probe s u) (hv : Probe r v) :
    ‖packet (mid ρ δ) a u v‖ ≲[b] 1 := by
  obtain ⟨C,hC,hpos,h⟩ := Testable.uniformOn_mul (R := b.Bound) (fun _ => True)
    (fun p => ‖a p‖) (fun p => brk p.2 ^ (s+r)) 1
    (fun p _ => by simpa only [one_mul] using ha.val p)
    (.of_forall (fun _ _ => Real.rpow_nonneg (brk_pos _).le _))
  have hK : Fintype.card J * (Fintype.card I : ℝ) * C *
      (2 ^ |s| * 2 ^ |r|) * 2 ≲[b] 1 :=
    Budget.Bound.mul_left (Budget.Bound.mul_left
      (Budget.Bound.mul_left (.const _) hC) (.const _)) (.const _)
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) hK
  filter_upwards [ha.continuous,hu.finite,hv.finite,hu.ball,hv.ball,hpos,h]
    with i hc u1 v1 u2 v2 hp hh
  exact packet_norm (mid_nonneg good) (mid_le good) hc u1 v1 u2 v2 hp (fun p => hh p trivial)

/-- Close the induction. -/
theorem sharp (good : QTGood ρ δ) :
    Amplify n I J b ρ δ 0 ∧ Weyl n I J b ρ δ 0 := by
  refine amplify_all good fun H h0 hL => ⟨fun {m s r a u v} ha hu hv hs => ?_⟩
  have hp := packet_bound good (ha.mono_order (show m ≤ s+r by linarith)) hu hv
  have he := H.approx good ha hu hv (by linarith)
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (by intro; rw [norm_sub_rev]; exact norm_le_insert' ..))) (hp.add he)

theorem weyl_ord (good : QTGood ρ δ) {m : ℝ} {a : Hy (MSym n I J)}
    (ha : Symb b ρ δ m a) : OrdOp b m (weyl a) :=
  (sharp good).2.ord ha

end

/-! ## Sharp Gårding -/

theorem fiber_form_bound (M : Matrix I I ℂ) (v : I → ℂ) :
    max 0 (star v ⬝ᵥ M *ᵥ v).re ≤ Fintype.card I ^ 2 * (‖M‖ * ‖v‖ ^ 2) := by
  refine max_le (by positivity) ((Complex.re_le_norm _).trans ?_)
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have h (i j) : ‖star (v i) * (M i j * v j)‖ ≤ ‖v‖ * (‖M‖ * ‖v‖) := by
    rw [norm_mul, norm_mul, norm_star]
    gcongr
    · exact norm_le_pi_norm v i
    · exact M.norm_entry_le_entrywise_sup_norm
    · exact norm_le_pi_norm v j
  refine (norm_sum_le_of_le _ (fun i _ => norm_sum_le_of_le _ (fun j _ => h i j))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (by ring : _ = _).le

section

variable {m r : ℝ} {a : Hy (MSym n I I)}
    (ha : Symb b ρ δ m a) (good : QTGood ρ δ) (hr : m - (ρ-δ) ≤ r)
    (upper : ∀ p : Hy (PS n), 1 ≺[b] brk p.2 → ∀ v : Hy (I → ℂ),
      max 0 (star v ⬝ᵥ a p *ᵥ v).re ≲[b] brk p.2 ^ r * ‖v‖ ^ 2)

include ha upper

theorem upper_all (p : Hy (PS n)) (v : Hy (I → ℂ)) :
    max 0 (star v ⬝ᵥ a p *ᵥ v).re ≲[b] brk p.2 ^ r * ‖v‖ ^ 2 := by
  by_cases h : brk p.2 ≲[b] 1
  · refine Budget.Bound.trans (.of_le (.of_forall (le_max_left ..))
      (.of_forall (fiber_form_bound ..))) (.mul_left (.const _) (.mul ?_ .rfl))
    exact (ha.val p).trans ((brk_pow_low h m).1.trans (brk_pow_low h r).2)
  · exact upper p h v

include good

theorem packet_upper_bound {u : Hy (FSeq n I)} (hu : Probe (r/2) u) :
    max 0 (packet (mid ρ δ) a u u).re ≲[b] 1 := by
  obtain ⟨C,hC,hpos,h⟩ := Testable.uniformOn_mul (R := b.Bound)
    (fun _ : PS n × (I → ℂ) => True)
    (fun p => max 0 (star p.2 ⬝ᵥ a p.1 *ᵥ p.2).re)
    (fun p => brk p.1.2 ^ r * ‖p.2‖^2) 1
    (fun p _ => by simpa only [one_mul] using upper_all ha upper p.1 p.2)
    (.of_forall (fun p _ => by have := brk_pos p.1.2; positivity))
  refine Budget.Bound.trans (.of_le (.of_forall (le_max_left ..)) ?_)
    (hC.mul_left (.const ((2 ^ |r/2|)^2)))
  filter_upwards [ha.continuous,hu.finite,hu.ball,hpos,h]
    with i hc hf hb hp hh
  refine max_le (by positivity)
    (packet_upper (mid_nonneg good) (mid_le good) hc hf hb hp (fun p v => ?_))
  rw [mul_assoc]
  exact (le_max_right ..).trans (hh (p,v) trivial)

include hr

omit ha good hr upper in
private theorem re_bound (z w : ℂ) : max 0 w.re ≤ max 0 z.re + ‖z-w‖ := by
  rw [norm_sub_rev]
  have h := Complex.re_le_norm (w-z)
  rw [Complex.sub_re] at h
  exact max_le (add_nonneg (le_max_left ..) (norm_nonneg _))
    (by linarith [le_max_right 0 z.re])

theorem probe_upper {u : Hy (FSeq n I)} (hu : Probe (r/2) u) :
    max 0 (test u u (weyl a)).re ≲[b] 1 :=
  Budget.Bound.trans (.of_le (.of_forall (le_max_left ..))
      (.of_forall (re_bound ..)))
    ((packet_upper_bound ha good upper hu).add
      ((sharp good).1.approx good ha hu hu (by linarith)))

omit ha good hr upper in
open Filter Topology in
theorem extend_upper {w z : Wt J} {T : Op J J} {C : ℝ}
    (ht : Maps w w⁻¹ T)
    (h : ∀ u, FinSupp u → Ball z u 1 → (pair u (T u)).re ≤ C)
    (u) (hu : Fits w u) (R : ℝ) (bu : Ball z u R) :
    (pair u (T u)).re ≤ C * R^2 := by
  have hw : Fits (w⁻¹)⁻¹ u := by rwa [inv_inv]
  obtain ⟨D,hD⟩ := ht
  obtain ⟨A,hA⟩ := hu
  have hf := (hA.fits.tendsto_proj.map ⟨D,hD⟩).tendsto
  have he := hw.tendsto_proj.pair_weak hw hf (.of_forall fun s => hD.ap (hA.proj _))
  refine le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp he)
    (.of_forall fun s => ?_)
  let v := projOp (↑s) u
  have fv : FinSupp v := FinSupp.proj_finset s u
  have bv : Ball z v R := bu.proj _
  have hv := h _ (fv.rsmul _) bv.normalize
  change (pair v (T v)).re ≤ _
  rw [← bv.denormalize, show T (R • R⁻¹ • v) = R • T (R⁻¹ • v) from
      map_smul (T.restrictScalars ℝ) R _, pair_rsmul_left, pair_rsmul_right,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← mul_assoc, ← sq,
    mul_comm C]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

theorem garding : FormUpper b (vsob (m/2)) (vsob (r/2)) (weyl a) := by
  obtain ⟨C,hC,_,hb⟩ := Testable.uniformOn_const (R := b.Bound)
    (fun u => FinSupp u ∧ Ball (vsob (r/2)) u 1)
    (fun u => max 0 (test u u (weyl a)).re) 1
    (fun u h => probe_upper ha good hr upper ⟨h.mono And.left,h.mono And.right⟩)
  have hm := ((weyl_ord good ha).bd_dual (show m ≤ m/2+m/2 by linarith)).maps
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hm] with i h hi
  exact extend_upper hi (fun u hu bu => (le_max_right ..).trans
    ((le_abs_self _).trans (h u ⟨hu,bu⟩)))

end

/-! ## Removing losses from composition -/

variable [Fintype J] {K : Type} [Fintype K] {m l : ℝ}

theorem qt_rough {a : Hy (MSym n I J)} (ha : Symb b ρ δ m a)
    (good : QTGood ρ δ) (t : ℝ) {D : ℝ} (hD : (n:ℝ) < D) :
    OrdOp b (m+δ*D) (qt t a) := by
  refine ord_decay (fun _ => .of_forall (fun [_] => (produces_qt _ _).byRows))
    hD fun p q s => ?_
  have hn : 0 ≤ D := (Nat.cast_nonneg _).trans hD.le
  have hm [UIdx] : mat (qt t a) p q = qtKernel t a p.1 q.1 p.2 q.2 := mat_qt ..
  simp only [hm, ← mul_assoc]
  exact (((entry_sup _ p.2 q.2).mul .rfl).mul .rfl).trans
    (ha.qtKernel_decay good t p.1 q.1 s hn)

variable {a : Hy (MSym n J K)} {c : Hy (MSym n I J)}

theorem err_rough (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c)
    (good : QTGood ρ δ) (r t h : ℝ) (N : ℕ) {D : ℝ} (hD : (n:ℝ) < D) :
    OrdOp b (m+l - N*(ρ-δ) + 2*δ*(2*D)) (qtErr r t h N a c) := by
  refine ord_decay ?_ hD (fun p q => qtErr_decay ha hc good r t h N p q hD)
  have h1 := (qt_rough ha good r hD).comp (qt_rough hc good t hD)
  have h2 := qt_rough (ha.mix_sum hc good (.comp r t h) 0 N) good h hD
  rw [← Finset.range_eq_Ico] at h2
  exact ((h1.mono_order (le_max_left ..)).sub (h2.mono_order (le_max_right ..))).byRows

/-- Given sharp norm bounds for the target quantization, expand deeper. -/
theorem err_sharp (ha : Symb b ρ δ m a) (hc : Symb b ρ δ l c)
    (good : QTGood ρ δ) (r t h : ℝ) (N : ℕ)
    (bound : ∀ {s : ℝ} {d : Hy (MSym n I K)}, Symb b ρ δ s d → OrdOp b s (qt h d)) :
    OrdOp b (m+l - N*(ρ-δ)) (qtErr r t h N a c) := by
  obtain ⟨M,hM,he⟩ := good.exists_deep (m+l + 2*δ*(2*(n+1 : ℝ))) (m+l - N*(ρ-δ)) N
  have h1 := (err_rough ha hc good r t h M (lt_add_one _)).mono_order
    (show _ ≤ m+l - N*(ρ-δ) by linarith)
  have h2 := bound (ha.mix_sum hc good (.comp r t h) N M)
  refine (h1.add h2).congr (.of_forall ?_)
  intro
  rw [qtErr, qtErr, ← Finset.sum_range_add_sum_Ico _ hM, map_add, ← sub_sub, sub_add_cancel]

theorem qt_order {a : Hy (MSym n I J)} (ha : Symb b ρ δ m a)
    (good : QTGood ρ δ) (r : ℝ) : OrdOp b m (qt r a) := by
  classical
  have hone : Symb b ρ δ 0 (fun [_] => (1 : MSym n I I)) := SymOn.matrix_one
  have h := err_sharp ha hone good r r (1/2) 0 (fun hd => weyl_ord good hd)
  simpa only [qtErr, qt_one, LinearMap.comp_id, Finset.range_zero, Finset.sum_empty,
    map_zero, Nat.cast_zero, add_zero, zero_mul, sub_zero] using h

end Packet

public theorem makeQTAPI : QTAPI where
  xhat_decay ha good α ξ _ hD := ha.xhat_decay_all good.nonneg α ξ hD
  qt_order ha good r := Packet.qt_order ha good r
  qt_comp ha hc good r t h N :=
    Packet.err_sharp ha hc good r t h N (fun hd => Packet.qt_order hd good h)
  garding ha good hr upper := Packet.garding ha good hr upper
  improve ha good := ha.improve_params good.le
  half_gain ha good := ha.high_half_gain good.le
  moll_symbol ha good := Moll.moll_symbol ha good.le _
  moll_error ha good := Moll.moll_error ha good.le

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.makeQTAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
