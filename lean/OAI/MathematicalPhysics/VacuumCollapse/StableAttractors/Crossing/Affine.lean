module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Rim
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rough
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCrossingPseudolocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportTail
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules

/-!
# First-order test operators on a regularized Weyl calculus

For a differential operator on physical-space tests, compare action to
the regularized pseudodifferential calculus. We need the comparison
after pairing with rough distributions, and need to track principal and
subprincipal symbols.

* Estimate the kernel error of regularization using 8 derivatives for
  Fourier decay, with plenty of regularization depth.
* Compute the Weyl symbol before regularization.
* Basic estimate `Affine.Reg.error` for matching `a.out` (differential)
  to `a.dual` (pseudodifferential on the paired field); and the symbol
  expansion `Affine.Reg.two`.
* Localizing to the collar and periodicizing: `rim` in `Rim`, `patch` here.
  The cutoff alone is smooth and has exact multiplication symbol `mask`.
* Main comparison estimates `Affine.Reg.compare` and `compare_mask`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Cyl ER Wave Wave.HF
open Ray (Phase)
open scoped Matrix.Norms.Elementwise Accelerate FastAdditive Wave.FastMat

open MeasureTheory Torus PDO

/-! ## Regularization error

We will pass from a differential operator on tests to a pseudodifferential
operator representing it (regularize the coefficients at high frequency).
Test operators have C^k coefficients for k large, finite. The representation
error is harmless. We check by a crude absolutely summable kernel estimate.
-/

namespace Stamp
open scoped Price

variable {p a : Signet ℂ} (ha : Stamp 1 p p a)
include ha

lemma decay :
    ∃ C > (0 : ℝ), ∀ w : List (Letter 3), w.length ≤ 8 → ∀ t, ∀ z : Phase 3,
      ‖pds w (a t) z - pds w (p t) z‖ ≤ C * br z.2 ^ (-8 : ℝ) := by
  -- Test at an infinite constant; transfer existence and all finite words together.
  obtain ⟨C, hb, hC⟩ := Gauge.Dom.exists_big (@bridge 3).g
  refine Ev.const_iff.mp (Ev.exists_iff.mpr ⟨C, Ev.and_iff.mpr
    ⟨hC.mono (fun h => one_pos.trans_le h), Ev.forall_words (fun w hw => ?_)⟩⟩)
  refine Ev.forall_iff.mpr fun t => Ev.forall_iff.mpr fun z => ?_
  evt [hC, ((ha.rep.eval t (Ev.all trivial)).close w (by omega) z).factor_big hb] with hC h
  have hp := one_pos.trans_le hC
  refine h.trans ?_
  let r : ℝ := 1 + sharp.deg w - 0.1 * (300 - w.length)
  change |C| * |1 * br z.2 ^ r| ≤ _
  rw [one_mul, abs_of_pos hp, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_br _) ?_) hp.le
  unfold r
  rw [Plan.deg_sharp]
  linarith only [show (w.length : ℝ) ≤ 8 by exact_mod_cast hw,
    Nat.cast_nonneg (α := ℝ) (vcount w)]

lemma raw (t : ℝ) : bridge.raw.S 1 1 (p t) 300 :=
  (ha.rep.eval t (Ev.all trivial)).rough

private lemma cb :
    ∃ C > (0 : ℝ), ∀ t, ∀ ξ : X 3, CBd 8 (fun x => a t (x, ξ) - p t (x, ξ))
      (C * br ξ ^ (-8 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := ha.decay
  refine ⟨C, hC, fun t ξ => ?_⟩
  have ca := Ev.const_iff.mp ((ha.order.slice t).cAt 8 le_top)
  have cp := Ev.const_iff.mp ((ha.raw t).cAt 8 (by decide))
  have rd (z) : CAt 8 (fun z => a t z - p t z) z :=
    (ca z).sub (cp z)
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x =>
    (rd (x, ξ)).left), ?_⟩
  intro w hw x
  have hm : (w.map Sum.inl : List (Letter 3)).length ≤ 8 := by simpa
  rw [pds_left w ((rd (x, ξ)).lower (by exact_mod_cast hw)),
    pds_sub _ ((ca _).lower (by exact_mod_cast hm))
      ((cp _).lower (by exact_mod_cast hm))]
  exact h _ hm t (x, ξ)

private def mid (k l : Z 3) : X 3 := lat l + (1/2 : ℝ) • lat (k-l)

omit ha in
private lemma mid_wt (k l : Z 3) :
    wt k ≤ 2 * wt (k-l) * br (mid k l) ∧ wt l ≤ 2 * wt (k-l) * br (mid k l) := by
  let x := (1/2 : ℝ) • lat (k-l)
  have hx : br x ≤ wt (k-l) := by
    refine (br_smul_le ..).trans ?_
    norm_num [wt]
  have h : br (mid k l) + br x ≤ 2 * wt (k-l) * br (mid k l) := by
    nlinarith [one_le_br (mid k l), one_le_wt (k-l)]
  constructor
  · rw [wt, show lat k = mid k l + x by unfold x mid; rw [lat_sub]; module]
    exact (br_add ..).trans h
  · rw [wt, show lat l = mid k l - x by unfold x mid; abel]
    exact (br_sub ..).trans h

lemma kernel_error :
    ∃ C > (0 : ℝ), ∀ t, ∀ k l,
      ‖kernel (1/2) (p t) k l - kernel (1/2) (a t) k l‖ ≤
        C * wt k ^ (-4 : ℝ) * wt l ^ (-4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := ha.cb
  obtain ⟨B, hB, hfc⟩ := norm_fc_le_cBd 3 8
  refine ⟨B*C*2^8, by positivity, fun t k l => ?_⟩
  rw [norm_sub_rev, kernel, kernel, hat, hat, ← Pi.sub_apply, ← fc_sub]
  · refine (hfc ?_ (h t (mid k l)) _).trans ?_
    · exact (Ev.const_iff.mp (ha.order.slice t).per _).sub (Ev.const_iff.mp (ha.raw t).per _)
    · price +logs [hC, hB, wt_pos k, wt_pos l, wt_pos (k-l), br_pos (mid k l),
        (mid_wt k l).1, (mid_wt k l).2]
  · exact integrable_μ ((Ev.const_iff.mp (ha.order.slice t).continuous).comp
      (continuous_id.prodMk continuous_const))
  · exact integrable_μ ((Ev.const_iff.mp (ha.raw t).continuous).comp
      (continuous_id.prodMk continuous_const))

lemma op_error :
    ∃ C : ℝ, ∀ t, ∀ u r, (tor 3).Bd 0 u r →
      (tor 3).Bd 1 (op (1/2) (p t) u - op (1/2) (a t) u) (C*r) := by
  obtain ⟨C, hC, h⟩ := ha.kernel_error
  let B := ∑' l : Z 3, wt l ^ (-4 : ℝ)
  obtain ⟨D, _, hD⟩ := bd_of_decay 3 (r := 3) (by norm_num)
  refine ⟨D*(C*B), fun t u r hu => ?_⟩
  rw [mul_assoc]
  apply hD
  intro k
  let f l := (kernel (1/2) (p t) k l - kernel (1/2) (a t) k l) * u l
  have hf (l) : ‖f l‖ ≤ C * wt k ^ (-4 : ℝ) * wt l ^ (-4 : ℝ) * r := by
    rw [show ‖f l‖ = _ from norm_mul ..]
    gcongr
    · exact h t k l
    · simpa using! hu.coord l
  have hs' := ((summable_wt (d := 3) (s := -4) (by norm_num)).mul_left
    (C * wt k ^ (-4 : ℝ))).mul_right r
  have sf := hs'.of_norm_bounded hf
  have us : (torR 3 1).Has 0 u := by rw [torR_one]; exact hu.has
  have hs := Ev.const_iff.mp ((ha.order.slice t).summable_op (1/2) (Ev.all us))
  have he : op (1/2) (p t) u k = (∑' l, f l) + op (1/2) (a t) u k := by
    rw [op, op, ← sf.tsum_add (hs k)]
    exact tsum_congr fun l => by simp [f, sub_mul]
  rw [Pi.sub_apply, he, add_sub_cancel_right]
  refine (tsum_of_norm_bounded hs'.hasSum hf).trans ?_
  rw [tsum_mul_right, tsum_mul_left]
  exact le_of_eq (by dsimp only [B]; ring_nf)

end Stamp

abbrev Plate := Glyph IdS IdS

lemma Stamp.act_error {p a : Plate} (ha : Stamp 1 p p a) :
    ∃ C : ℝ, ∀ t, ∀ u r, HH.Bd 0 u r →
      HH.Bd 1 (act p t u - act a t u) (C*r) := by
  choose C h using fun i j : IdS => (ha.map (RuleAux.getM i j)).op_error
  refine ⟨Real.sqrt (∑ i, (∑ j, C i j)^2), fun t u r hu => ?_⟩
  have bd (i) : (tor 3).Bd 1 ((act p t u - act a t u) i) ((∑ j, C i j)*r) := by
    rw [Pi.sub_apply, act, opM, act, opM, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact HScale.bd_sum fun j _ => h i j t (u j) r (hu.eval _)
  refine (HScale.bd_pi_finite bd).mono ?_
  simp only [mul_pow, ← Finset.sum_mul, Real.sqrt_mul (by positivity : 0 ≤ ∑ i, (∑ j, C i j)^2),
    Real.sqrt_sq hu.nonneg, le_refl]

/-! ## Fourier identity before regularization -/

lemma fcr_product {a b : X 3 → ℝ} (ha : Continuous a) (hb : Continuous b) (k : Z 3) :
    HasSum (fun l => fcr a (k-l) * fcr b l) (fcr (a*b) k) := by
  have A := memLp_μ (Complex.continuous_ofReal.comp ha) 2
  have B := memLp_μ (Complex.continuous_ofReal.comp hb) 2
  simp only [Function.comp_def] at A B
  rw [mul_comm a]
  simp only [fcr, Pi.mul_apply, Complex.ofReal_mul, fc_mul B A, mulD]
  exact (((has_fc B).compat (has_fc A) (by simp) k).hasSum).congr_fun fun l => mul_comm ..

section

/-- Exact action of scalar Weyl symbol `p` on `b` gives `c`. -/
private structure Exact (b : X 3 → ℝ) (p : Symb 3) (c : X 3 → ℝ) : Prop where
  cont : Continuous p
  out : Continuous c
  identity (k : Z 3) : HasSum (fun l => kernel (1/2) p k l * fcr b l) (fcr c k)

namespace Exact

variable {a b : X 3 → ℝ}

private lemma mul (ha : Continuous a) (hb : Continuous b) :
    Exact b (fun z => (a z.1 : ℂ)) (a*b) :=
  ⟨Complex.continuous_ofReal.comp (ha.comp continuous_fst), ha.mul hb, fcr_product ha hb⟩

private lemma add {p q : Symb 3} {c d : X 3 → ℝ}
    (hp : Exact b p c) (hq : Exact b q d) : Exact b (p+q) (c+d) where
  cont := hp.cont.add hq.cont
  out := hp.out.add hq.out
  identity k := by
    rw [fcr_add hp.out hq.out, Pi.add_apply]
    refine ((hp.identity k).add (hq.identity k)).congr_fun fun l => ?_
    simp only [kernel, hat, Pi.add_apply]
    rw [fc_add, Pi.add_apply, add_mul]
    · exact integrable_μ (hp.cont.comp (continuous_id.prodMk continuous_const))
    · exact integrable_μ (hq.cont.comp (continuous_id.prodMk continuous_const))

private def mode (a : X 3 → ℝ) (i : Fin 3) : Symb 3 :=
  fun z => (Complex.I * (z.2 i : ℂ)) * a z.1 - (1/2) * Complex.ofReal (pd i a z.1)

private lemma kernel_mode (ha : Cl 1 a) (i k l) :
    kernel (1/2) (mode a i) k l = fcr a (k-l) * (Complex.I * (l i : ℂ)) := by
  simp only [kernel, hat, mode]
  rw [fc_sub]
  · rw [fc_const_mul, fc_const_mul, ← fcr, ← fcr, ha.fcr_pd]
    simp [dp]
    ring
  · exact integrable_μ (continuous_const.mul ha.complex.cont)
  · exact integrable_μ (continuous_const.mul (ha.pd (k := 0) i).complex.cont)

private lemma slope (ha : Cl 1 a) (hb : Cl 1 b) (i) :
    Exact b (mode a i) (a * pd i b) where
  cont :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_apply i).comp continuous_snd))).mul
        (ha.complex.cont.comp continuous_fst)).sub
      (continuous_const.mul ((ha.pd (k := 0) i).complex.cont.comp continuous_fst))
  out := ha.cont.mul (hb.pd (k := 0) i).cont
  identity k := by
    refine (fcr_product ha.cont (hb.pd (k := 0) i).cont k).congr_fun fun l => ?_
    rw [kernel_mode ha, hb.fcr_pd, dp, mul_assoc]

private lemma sum {ι : Type} {p : ι → Symb 3} {c : ι → X 3 → ℝ}
    (hb : Continuous b) (h : ∀ i, Exact b (p i) (c i)) (s : Finset ι) :
    Exact b (∑ i ∈ s, p i) (∑ i ∈ s, c i) := by
  refine Finset.sum_hom_rel ?_ fun i _ _ => (h i).add
  simpa using! mul (a := 0) continuous_const hb

private lemma deriv {v : X 3 → X 3} (hv : Cl 1 v) (hb : Cl 1 b) :
    Exact b (fun z => Complex.I * Complex.ofReal (v z.1 ⬝ᵥ z.2) -
      Complex.ofReal (divField v z.1/2))
      (fun x => fderiv ℝ b x (v x)) := by
  convert sum hb.cont (fun i => slope (hv.eval i) hb i) Finset.univ using 1
  · funext z
    rw [Finset.sum_apply]
    simp only [mode, pd_apply _ (hv.diff z.1), divField, dotProduct, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · funext x
    rw [Finset.sum_apply, fderiv_eq_sum]
    rfl

end Exact
end

/-- Test operator v·∂ + b, applied to real fields. -/
structure Affine where
  v : ℝ → X 3 → X 3
  b : ℝ → X 3 → EndR

namespace Affine
variable (a : Affine)

def out (t : ℝ) (ψ : Probe) : Probe :=
  fun x => fderiv ℝ ψ x (a.v t x) + (a.b t x).mulVec (ψ x)

def lin : Signet ℝ :=
  fun t z => a.v t z.1 ⬝ᵥ z.2

def subprincipal (t : ℝ) (x : X 3) : EndR :=
  a.b t x - (divField (a.v t) x / 2) • 1

def high : Plate :=
  image (dia IdS Complex.I) a.lin

def low : Plate :=
  fun t z => (a.subprincipal t z.1).map Complex.ofReal

lemma direct (t : ℝ) (hv : Cl 1 (a.v t)) (hb : Continuous (a.b t))
    {ψ : Probe} (hp : Cl 1 ψ) :
    act (a.high+a.low) t (coeff ψ) = coeff (a.out t ψ) := by
  let c (i j : IdS) (x : X 3) :=
    (if i = j then fderiv ℝ ψ x (a.v t x) i else 0) + a.b t x i j * ψ x j
  have h (i j) : Exact (fun x => ψ x j) (entry ((a.high+a.low) t) i j) (c i j) := by
    have hb' : Continuous fun x => a.b t x i j := by fun_prop
    have bm := Exact.mul hb' (hp.eval j).cont
    by_cases e : i = j
    · subst i
      convert (Exact.deriv hv (hp.eval j)).add bm using 1
      · funext z
        simp [high, low, subprincipal, entry, image_dia, lin]
        ring
      · funext x
        simp [c, fderiv_apply (hp.diff x)]
    · convert bm using 1
      · funext z
        simp [high, low, subprincipal, entry, image_dia, e]
      · funext x
        simp [c, e]
  funext i
  have e : (fun x => a.out t ψ x i) = (fun x => ∑ j, c i j x) := by
    funext x
    simp [out, c, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  rw [act, opM]
  change _ = fcr (fun x => a.out t ψ x i)
  rw [e, fcr_sum (fun j => (h i j).out)]
  exact Finset.sum_congr rfl fun j _ => funext fun k => ((h i j).identity k).tsum_eq

/-! ## Regularized realization -/

end Affine

/-- Quantize a homogeneous symbol regular through zero frequency. -/
private lemma uncut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L n : ℝ} {k : ℕ∞} {p : Signet E} (hk : 1+300 ≤ k)
    (reg : ∀ t z, CAt k (Function.uncurry p) (t, z))
    (dil : ∀ t z c, 0 < c → p t (Ray.dil c z) = c ^ n • p t z)
    (per : ∀ t ξ, Per fun x => p t (x, ξ))
    (time : Function.Periodic p L) :
    PSym L k n p ∧ (0 < L → Stamp n p p (polish p)) := by
  have h : PSym L k n p :=
    { reg t z _ := reg t z
      dil t z c _ := dil t z c
      space t z i _ := per t z.2 z.1 i
      time := time }
  refine ⟨h, fun hL => ⟨Bridge.trep_regularize ?_, fun _ _ _ => rfl⟩⟩
  exact (h.lower hk).tc.ts_periodic (n := 1) (k := 300) (fun y _ => (reg y.1 y.2).lower hk)
    per (R := 0) (fun _ _ _ => rfl) hL time

lemma div_reg {v : ℝ → X 3 → X 3} {t : ℝ} {x : X 3} {k : ℕ∞}
    (hv : CAt (k+1) (Function.uncurry v) (t, x)) :
    CAt k (fun p : ℝ × X 3 => divField (v p.1) p.2) (t, x) := by
  exact ContDiffAt.sum fun i _ => contDiffAt_pi.mp (hv.pd_snd i le_rfl) i

namespace Affine

structure Reg (a : Affine) (L : ℝ) : Prop where
  field : Cycle L 500 a.v
  matrix : Cycle L 500 a.b

namespace Reg
open scoped Est
variable {a : Affine} {L : ℝ} (h : a.Reg L)
include h

lemma lin_reg (t) (z) : CAt 500 (Function.uncurry a.lin) (t, z) := by
  unfold Function.uncurry lin
  have hv : CAt 500 (fun p : ℝ × Phase 3 => a.v p.1 p.2.1) (t, z) :=
    (h.field.reg (t, z.1)).comp (t, z) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  est

lemma sub : Cycle L 499 a.subprincipal where
  reg p := by
    obtain ⟨t, x⟩ := p
    have hd := div_reg (k := 499) (h.field.reg (t, x))
    exact (((h.matrix.reg (t, x)).lower (by decide)).sub
      ((hd.div_const 2).smul contDiffAt_const))
  per t x j := by
    simp only [subprincipal, divField, h.matrix.per t x j,
      fun i => (h.field.per t).pd i x j]
  time t := by
    funext x
    simp only [subprincipal, h.field.time t, h.matrix.time t]

set_option backward.isDefEq.respectTransparency false in
private lemma high_ok :
    PSym L 500 1 a.high ∧ (0 < L → Stamp 1 a.high a.high (polish a.high)) := by
  refine uncut (by decide) (fun t z => ?_) (fun t z c _ => ?_)
    (fun t ξ x i => ?_) (fun t => ?_)
  · exact (dia IdS Complex.I).contDiff.contDiffAt.comp _ (h.lin_reg t z)
  · simp [high, image, lin, Ray.dil, ← map_smul]
  · simp [high, image, lin, h.field.per t x i]
  · funext z; simp [high, image, lin, h.field.time t]

set_option backward.isDefEq.respectTransparency false in
private lemma low_ok :
    PSym L 499 0 a.low ∧ (0 < L → Stamp 0 a.low a.low (polish a.low)) := by
  refine uncut (by decide) (fun t z => ?_) (fun t z c _ => ?_)
    (fun t ξ x i => ?_) (fun t => ?_)
  · have hu : CAt 499 (fun p : ℝ × Phase 3 => a.subprincipal p.1 p.2.1) (t, z) :=
      (h.sub.reg (t, z.1)).comp (t, z) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
    change CAt 499 (fun p : ℝ × Phase 3 => Matrix.of fun i j =>
      Complex.ofReal (a.subprincipal p.1 p.2.1 i j)) _
    est
    · exact contDiffAt_id
  · simp [low, Ray.dil]
  · simp [low, h.sub.per t x i]
  · funext z; simp [low, h.sub.time t]

end Reg

def op (a : Affine) : Plate :=
  polish a.high + polish a.low

/-- Regularized symbol of the transposed operator, with principal and
subprincipal terms `top`, `weak`. -/
def dual (a : Affine) : Plate := image ct a.op

def top (a : Affine) : Plate := spin IdS a.lin

def weak (a : Affine) : Plate := image ct a.low

lemma adj_high (a : Affine) : image ct a.high = a.top := by
  funext t z
  simp [image_ct, top, high, spin, image_dia]

namespace Reg
variable {a : Affine} {L : ℝ} (h : a.Reg L)
include h

lemma top_ok : PSym L 500 1 a.top := by
  rw [← a.adj_high]; exact h.high_ok.1.map _

lemma weak_ok : PSym L 499 0 a.weak := h.low_ok.1.map _

variable (hL : 0 < L)
include hL

lemma two : Two 1 a.top a.weak a.dual := by
  rw [← a.adj_high]
  refine ⟨_, ((h.high_ok.2 hL).map ct).ticket.down (by decide), ?_⟩
  erw [dual, op, ← image_sub, add_sub_cancel_left, sub_self]
  exact ((h.low_ok.2 hL).map ct).lead

lemma stamp : Stamp 1 (a.high+a.low) (a.high+a.low) a.op :=
  ⟨(h.high_ok.2 hL).rep.add ((h.low_ok.2 hL).rep.order zero_le_one), fun _ _ _ => rfl⟩

/-- Regularization error on tests is bounded L² → H¹. -/
lemma error :
    ∃ C : ℝ, ∀ t ψ X, Cl 2 ψ → HH.Bd 0 (coeff ψ) X →
      HH.Bd 1 (coeff (a.out t ψ) - act a.op t (coeff ψ)) (C * X) := by
  obtain ⟨C, hC⟩ := (h.stamp hL).act_error
  refine ⟨C, fun t ψ X hp hb => ?_⟩
  rw [← a.direct t ((h.field.cl t).lower (by decide))
    (h.matrix.cl t).cont (hp.lower (by decide))]
  exact hC t _ _ hb

end Reg
end Affine

/-! ## Operators tested on the collar -/

lemma div_congr {u v : X 3 → X 3} {x} (e : u =ᶠ[𝓝 x] v) :
    divField u x = divField v x := by
  simp only [divField, pd, e.fderiv_eq]

open Lab (Collar)

namespace Affine

variable (a : Affine)

def patch : Affine where
  v t := rim (a.v t)
  b t := rim (a.b t)

lemma patch_test (t) {ψ p : Probe} (h : Capped ψ p) :
    a.patch.out t p = rim (a.out t ψ) := by
  refine per_ext ?_ (rim_per _) (fun x hx => ?_)
  · intro x i
    simp only [patch, out, fderiv_eq_sum, rim_per (a.v t) x i,
      rim_per (a.b t) x i, h.per x i, fun j => h.per.pd j x i]
  · simp only [patch, out, rim_cube _ hx]
    by_cases hc : x ∈ Collar
    · rw [(h.near hc).fderiv_eq, (h.near hc).eq_of_nhds, map_smul, Matrix.smul_mulVec, smul_add]
    · simp [Lab.cuff_zero hc]

lemma patch_sub (t) {x} (hx : x ∈ Lab.Band) :
    a.patch.subprincipal t x = a.subprincipal t x := by
  simp only [subprincipal, patch, rim_band _ hx]
  rw [div_congr ((Lab.band_open.eventually_mem hx).mono fun _ hy => rim_band _ hy)]

lemma patch_lin (t) {z : Phase 3} (hz : z.1 ∈ Lab.Band) :
    a.patch.lin t z = a.lin t z := by
  simp [lin, patch, rim_band _ hz]

end Affine

def cuffRoll : X 3 → ℝ := rim (fun _ => 1)

lemma cuffRoll_cl : Cl ⊤ cuffRoll :=
  rim_cl (fun _ _ => CAt.const _)

/-- Symbol of exact multiplication by the collar cutoff. -/
def mask : Plate :=
  fun _ z => (cuffRoll z.1 : ℂ) • 1

lemma mask_stamp : Stamp 0 mask mask mask := by
  have hx : Torus.Test (fun x => (cuffRoll x : ℂ)) :=
    ⟨cuffRoll_cl.complex.per, cuffRoll_cl.complex.cd⟩
  exact ⟨(Bridge.Rep.refl (s_spatial bridge.raw hx)).ts, fun _ _ _ => rfl⟩

lemma mask_ok {L : ℝ} {k : ℕ∞} : PSym L k 0 mask where
  reg t z _ :=
    (((cuffRoll_cl.complex.reg z.1).lower le_top).comp (t, z) contDiffAt_snd.fst).smul
      contDiffAt_const
  dil _ _ _ _ _ := by simp [mask, Ray.dil]
  time _ := rfl
  space _ z i _ := by simp [mask, cuffRoll_cl.per z.1 i]

lemma mask_band (t) {z : Phase 3} (hz : z.1 ∈ Lab.Band) : mask t z = 1 := by
  simp [mask, cuffRoll, rim_band _ hz]

lemma mask_star : image ct mask = mask := by
  funext t z
  rw [image_ct]
  simp [mask]

lemma Capped.rim_eq {ψ p : Probe} (h : Capped ψ p) :
    rim ψ = fun x => cuffRoll x • p x := by
  rw [← rim_congr (fun _ hx => (h.near hx).eq_of_nhds)]
  refine per_ext (rim_per _) (cuffRoll_cl.per.map₂ h.per (· • ·)) (fun x hx => ?_)
  simp [cuffRoll, rim_cube _ hx]

lemma Capped.mask_act {ψ p : Probe} (h : Capped ψ p)
    (t) :
    coeff (rim ψ) = act mask t (coeff p) := by
  rw [h.rim_eq]
  change _ = opM _ (spatial (fun x => (cuffRoll x : ℂ))) _
  rw [opM_spatial]
  funext i
  simp only [coeff, Pi.smul_apply, smul_eq_mul, fcr, Complex.ofReal_mul]
  exact fc_mul (memLp_μ cuffRoll_cl.complex.cont _)
    (memLp_μ (Complex.continuous_ofReal.comp (continuous_pi_iff.mp h.toCl.cont i)) _)

lemma Capped.look_eq {ψ p : Probe} (h : Capped ψ p)
    (t) {y} (hy : HH.Has (-2) y) :
    look y ψ = HH.pair (act mask t y) (coeff p) := by
  change HH.pair y (coeff (rim ψ)) = _
  rw [h.mask_act t, mask_stamp.order.pair t hy h.toCl.coeff₂ (by norm_num), mask_star]

/-! ## Testing the comparisons -/

namespace Affine
open VacuumCollapse.Extensions
variable {a : Affine} {L : ℝ}

lemma Reg.rim_out (ha : a.patch.Reg L)
    (t : ℝ) {ψ p} (hp : Capped ψ p) : Cl 1 (rim (a.out t ψ)) where
  reg x := by
    rw [← a.patch_test t hp]
    have hv := ((ha.field.cl t).reg x).lower (show 1 ≤ _ by decide)
    have hb := ((ha.matrix.cl t).reg x).lower (show 1 ≤ _ by decide)
    have hd := (hp.reg x).fderiv_c (show 1+1 ≤ (2 : ℕ∞) from le_rfl)
    have hx := (hp.reg x).lower (show 1 ≤ _ by decide)
    exact (hd.clm_apply hv).add (ContDiffAt.mulVec hb hx)
  per := rim_per _

/-- Testing against the differential operator can be replaced by its
`dual` acting on fields. Error controlled by H^j test norm if the
dual action was replaced modulo H^(-j). -/
lemma Reg.compare (ha : a.patch.Reg L) (hL : 0 < L)
    {j : ℝ} (hj : 0 ≤ j) (hj' : j ≤ 2) (r s : ℝ) :
    ∃ C : ℝ, ∀ t y f, HH.Bd (-1) y r → HH.Bd (-j) (f - act a.patch.dual t y) s →
      ∀ ψ p X, Capped ψ p → HH.Bd j (coeff p) X →
      ‖HH.pair f (coeff p) - look y (a.out t ψ)‖ ≤ C * X := by
  obtain ⟨B, h⟩ := ha.error hL
  refine ⟨s + r * B, fun t y f hy hf ψ p X hc hx => ?_⟩
  have hp := hc.toCl.coeff₂
  have hb := h t p X hc.toCl (hx.lower hj)
  have ho := (ha.stamp hL).order
  have hq : HH.Has (- -1) (act a.patch.op t (coeff p)) :=
    (ho.has t hp).lower (by norm_num)
  have hd : HH.Has (-2) (act a.patch.dual t y) :=
    ((ha.two hL).order.has t hy.has).lower (by norm_num)
  have e := (hf.has.lower (neg_le_neg hj')).pair_add_left hd (hp.lower (by norm_num))
  have d := hy.has.pair_add_right (hb.has.lower (by norm_num)) hq
  rw [sub_add_cancel] at e d
  change ‖_ - HH.pair _ (coeff (rim _))‖ ≤ _
  rw [e, ← a.patch_test t hc, d, dual, ho.pair t hy.has hp (by norm_num),
    add_sub_add_right_eq_sub, add_mul, mul_assoc]
  exact (norm_sub_le ..).trans (add_le_add
    (hf.pair_norm_le (hx.lower (by simp))) (hy.pair_norm_le (hb.lower (by norm_num))))

lemma Reg.compare_mask (ha : a.patch.Reg L) (hL : 0 < L) (r s : ℝ) :
    ∃ C : ℝ, ∀ t y f, HH.Bd (-1) y r → HH.Has (-2) f →
      HH.Bd 0 (act mask t f - act a.patch.dual t y) s →
      ∀ ψ, FineTest ψ → ‖look f ψ - look y (a.out t ψ)‖ ≤ C * size ψ := by
  obtain ⟨C, h⟩ := ha.compare hL le_rfl (by norm_num) r s
  refine ⟨C * capCost, fun t y f hy hf hb ψ hp => ?_⟩
  obtain ⟨p, hc, hx⟩ := hp.capped
  rw [hc.look_eq t hf, mul_assoc]
  exact h t _ _ hy (hb.lower (by norm_num)) _ _ _ hc hx

end Affine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing
