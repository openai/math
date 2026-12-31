module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefectDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Clash -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRounding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierOffsetAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsComm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Base -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportSignDefs

-- internal

/-!
# Quadratic correction for principal perturbations

An ingredient both in [V] L2.2 (defect transport) and in the
ultra-high-frequency argument. In both cases the perturbation of
a wave operator leads us to terms of the form

```
   ∫ ⟨p ∂∂u, B∂u⟩ dt.
```

We want smallness exploiting symmetry, **without** paying for
any second derivatives. We give the two estimates:

* `thin_pair` (p small including several derivatives; explicit
  dependence on B);
* `ring_pair` (possible singular behavior of ∂p; Morawetz weight w;
  retain a power gain).

Also two estimates on the source itself, with derivative loss:
`thin_small` and `ring_small`.

Both pairing estimates share:

* commutators with Weyl operators;
* `Slices`: singular multipliers, weight interpolation, symmetry;
* `Time`: differentiate the correction, bound the pairing given
  suitable estimates for B as operator (`Song.bound`);
* `Log`, `Extraction`: pay only a logarithm for a Lipschitz
  coefficient, uniform extraction of bounds (`heard`).

All four results are at the end of this file.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Dominance

open Wave Wave.HF PDO Set Torus
open scoped Matrix.Norms.Elementwise

public section

variable {ι : Type} [Fintype ι]

/-- A regular wave pair; the second-row equation is irrelevant here.
`u` has energy bounded by `M`, but need not have any quantitative
regularity at level two. -/
structure PairData (I : Set ℝ) (u : ℝ → State ι) (M : ℝ) : Prop where
  cont : (Y ι).ContOn 2 u I
  dt : ∀ t ∈ I, ∀ i k,
    HasDerivWithinAt (fun s => (u s).1 i k) ((u t).2 i k) I t
  bound : ∀ t ∈ I, (Y ι).Bd 1 (u t) M

/-- A perturbation in low norms. Does not require hyperbolicity,
or even spatial symmetry. -/
structure Thin (I : Set ℝ) (L : LinearEq ι) (δ : ℝ) : Prop where
  smooth : COn 1 L.wp {x | x 0 ∈ I}
  dt : ∀ x, x 0 ∈ I → ‖pd 0 L.wp x‖ ≤ δ
  bd : ∀ t ∈ I, Torus.Bd 5 (slice L t) δ

/-- Slice perturbation and smooth weight. Hardy, Lipschitz and pointwise
smallness assumptions. For the quadratic correction we will not
need all the smoothness or the upper bound on `1/w`. -/
structure RingCost (p : X 3 → Coeff ι) (w : X 3 → ℝ)
    (C δ M : ℝ) : Prop where
  weight : COn ⊤ w univ
  w_bd : Torus.Bd 5 w M
  range (x) : 0 < w x ∧ (w x)⁻¹ ≤ M ∧ w x ≤ C
  lip (x) : ‖fderiv ℝ w x‖ ≤ C
  hardy {x : D 3} {r} : (tor 3).Bd 1 x r →
    (tor 3).Bd 0 (mulD (fcr fun y => (w y)⁻¹) x) (C * r)
  p_bd : Torus.Bd 5 p M
  wp (x) : ‖(p x).p‖ ≤ δ
  low (x) : w x * ‖(p x).low‖ ≤ δ
  grad (x) : w x * ‖fderiv ℝ (fun y => (p y).p) x‖ ≤ δ

/-- Perturbation and data estimates through a whole interval. -/
structure RingPair (I : Set ℝ) (L : LinearEq ι)
    (u : ℝ → State ι) (w : ℝ → X 3 → ℝ) (z : ℝ → ℝ)
    (C δ M : ℝ) : Prop where
  smooth : COn 1 L.wp {x | x 0 ∈ I}
  slice (t) (ht : t ∈ I) : RingCost (slice L t) (w t) C δ M
  dt (x) (hx : x 0 ∈ I) : w (x 0) x.tail * ‖pd 0 L.wp x‖ ≤ δ
  data : PairData I u C
  cost : ContinuousOn z I
  lower (t) (ht : t ∈ I) : 1 ≤ z t
  weighted (t) (ht : t ∈ I) (a : Option (Fin 4)) (i : ι) :
    (tor 3).Bd 0 (mulD (fcr fun y => (Real.sqrt (w t y))⁻¹) ((u t).jet a i)) (z t)

end

-- begin internal

namespace Clash

open scoped Accelerate
open Filter Topology Wave.PrincipalTerm

section Slices

/-! ## Singular multipliers

`Low` and `TopCost` are two classes of coefficients. For the
lower terms we can lose the weight; for the principal terms we
only lose the weight after differentiation. We will have enough
qualitative regularity to comfortably work on H¹ data and do
all the manipulations. In particular we'll have the following
qualitative assumptions: `Plain` for the lower coefficient,
`Regular` for a principal coefficient. The first lets us do
products on L² and the second also on H¹.
-/

structure Plain (q : Field) : Prop where
  per : Per q
  continuous : Continuous q

structure Regular (q : Field) : Prop extends Plain q where
  cd : ContDiff ℝ 1 q

structure Weight (w : Field) (C : ℝ) : Prop extends Regular w where
  pos (x) : 0 < w x
  upper (x) : |w x| ≤ C
  grad (i x) : |pd i w x| ≤ C
  hardy {x : D 3} {r} : T.Bd 1 x r →
    T.Bd 0 (mulD (fcr w⁻¹) x) (C * r)

structure Low (w q : Field) (δ : ℝ) : Prop extends Plain q where
  bound (x) : |w x * q x| ≤ δ

structure TopCost (w q : Field) (δ : ℝ) : Prop extends Regular q where
  upper (x) : |q x| ≤ δ
  grad (i x) : |w x * pd i q x| ≤ δ

variable {p q w : Field} {δ C : ℝ}

lemma Regular.partial (h : Regular p) (i : Fin 3) : Plain (pd i p) :=
  ⟨h.per.pd i, (h.cd.continuous_fderiv (by simp)).clm_apply continuous_const⟩

lemma TopCost.low (h : TopCost w p δ) (i : Fin 3) : Low w (pd i p) δ :=
  ⟨h.partial i, h.grad i⟩

lemma Plain.mul (h : Plain p) (g : Plain q) : Plain (p*q) :=
  ⟨h.per.mul g.per, h.continuous.mul g.continuous⟩

lemma Regular.mul (h : Regular p) (g : Regular q) : Regular (p*q) :=
  ⟨h.toPlain.mul g.toPlain, h.cd.mul g.cd⟩

lemma Weight.inverse (h : Weight w C) : Regular w⁻¹ :=
  have r := h.cd.inv (fun x => (h.pos x).ne')
  ⟨⟨h.per.comp Inv.inv, r.continuous⟩, r⟩

lemma Plain.coeff_of {k : ℕ} (h : Plain p) (hb : CBd k p C) :
    CBdD k (fcr p) C :=
  .of_fc (h.per.comp Complex.ofReal) (by simpa using hb.clm Complex.ofRealLI.toContinuousLinearMap)

lemma Plain.coeff (h : Plain p) : ∃ A, CBdD 0 (fcr p) A :=
  (h.per.cBd (k := 0) (by simpa using h.continuous)).imp fun _ => h.coeff_of

lemma Regular.coeff' (h : Regular p) : ∃ A, CBdD 1 (fcr p) A :=
  (h.per.cBd (k := 1) (by simpa using h.cd)).imp fun _ => h.coeff_of

lemma Regular.coeff_one (h : Regular p) (hb : ∀ x, |p x| ≤ C)
    (hd : ∀ i x, |pd i p x| ≤ C) : CBdD 1 (fcr p) C :=
  h.coeff_of (CBd.succ_iff.mpr ⟨by simpa using h.cd, hb, fun i =>
    CBd.zero_iff.mpr ⟨(h.partial i).continuous, hd i⟩⟩)

lemma Plain.coeff_mul (h : Plain p) (g : Plain q) : fcr (p*q) = mulD (fcr p) (fcr q) := by
  simp only [fcr, Pi.mul_apply, Complex.ofReal_mul]
  exact fc_mul (memLp_μ (Complex.continuous_ofReal.comp h.continuous) _)
    (memLp_μ (Complex.continuous_ofReal.comp g.continuous) _)

variable {ι : Type}

variable [Fintype ι] {x y : Chan ι} {a b s : ℝ}

lemma Plain.op (h : Plain p) (hb : ∀ x, |p x| ≤ C) :
    (S ι).Op 0 (S ι) 0 (gain p) C :=
  (h.coeff_of (CBd.zero_iff.mpr ⟨h.continuous, hb⟩)).op_zero.pi ι

lemma Plain.op_exists (h : Plain p) : ∃ C, (S ι).Op 0 (S ι) 0 (gain p) C :=
  h.coeff.imp fun _ hb => hb.op_zero.pi ι

lemma Plain.has (h : Plain p) (hx : (S ι).Has 0 x) : (S ι).Has 0 (gain p x) :=
  h.op_exists.choose_spec.has hx

lemma Plain.gain_add (h : Plain p) (hx : (S ι).Has 0 x) (hy : (S ι).Has 0 y) :
    gain p (x+y) = gain p x + gain p y :=
  h.op_exists.choose_spec.add hx hy

lemma Regular.has_one (h : Regular p) (hx : (S ι).Has 1 x) :
    (S ι).Has 1 (gain p x) := by
  obtain ⟨_, _, f⟩ := op_mulD_cBd 3 1
  exact ((f h.coeff'.choose_spec (by norm_num)).pi ι).has hx

lemma Plain.stack_single (h : Plain p) (g : Plain q) {x : D 3} (hx : T.Has 0 x) :
    mulD (fcr p) (mulD (fcr q) x) = mulD (fcr (p*q)) x := by
  rw [mulD_comm, mulD_comm _ x, mul_comm p q, g.coeff_mul h,
    mulD_assoc_cBd hx g.coeff.choose_spec h.coeff.choose_spec (by norm_num), mulD_comm]

lemma Plain.stack (h : Plain p) (g : Plain q) (hx : (S ι).Has 0 x) :
    gain p (gain q x) = gain (p*q) x :=
  funext fun j => h.stack_single g (hx.eval j)

omit [Fintype ι] in
lemma gain_one : gain 1 x = x := by
  funext j
  rw [gain, mulD_comm]
  simp [fcr, fc_const, mulD_single]

lemma Plain.adjoint (h : Plain p) (hx : (S ι).Has 0 x) (hy : (S ι).Has 0 y) :
    rpair (gain p x) y = rpair x (gain p y) := by
  unfold rpair
  refine congrArg Complex.re (Finset.sum_congr rfl (fun j _ => ?_))
  change T.pair (mulD (fcr p) (x j)) (y j) = T.pair (x j) (mulD (fcr p) (y j))
  rw [tor_pair, tor_pair, conjD_mulD, conjD_fcr, mulD_comm]
  exact pair_mulD_cBd (hx.eval j).conjD h.coeff.choose_spec
    (by simpa using hy.eval j) (by norm_num)

lemma low_op (g : Weight w C) (h : Low w p δ) :
    T.Op 1 T 0 (mulD (fcr p)) (δ * C) := by
  have o := h.coeff.choose_spec.op_zero
  refine ⟨fun hx hy => o.add (hx.lower zero_le_one) (hy.lower zero_le_one),
    fun z _ hx => o.smul z (hx.lower zero_le_one), ?_⟩
  intro x b hx
  have wp := g.toPlain.mul h.toPlain
  have f := (wp.coeff_of (CBd.zero_iff.mpr ⟨wp.continuous, h.bound⟩)).op_zero.bd (g.hardy hx)
  have e : w * p * w⁻¹ = p := funext fun x => by
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [mul_right_comm, mul_inv_cancel₀ (g.pos x).ne', one_mul]
  rwa [wp.stack_single g.inverse.toPlain (hx.has.lower zero_le_one), e, ←mul_assoc] at f

lemma Low.applyHigh (h : Low w p δ) (g : Weight w C) :
    (S ι).Op 1 (S ι) 0 (gain p) (δ * C) :=
  (low_op g h).pi ι

lemma Low.dual (h : Low w p δ) (g : Weight w C) :
    (S ι).Op 0 (S ι) (-1) (gain p) (δ * C) := by
  have o := h.coeff.choose_spec.op_zero
  refine HScale.Op.pi (f := mulD (fcr p)) ⟨o.add, o.smul, ?_⟩ ι
  intro x b hx
  apply bd_of_pair
  intro y _ hy
  rw [neg_neg] at hy
  rw [mulD_comm, pair_mulD_cBd hx.has h.coeff.choose_spec
    (hy.has.lower (by norm_num)) (by norm_num), mul_comm _ b]
  apply hx.tor_pair_le
  simpa using (low_op g h).bd hy

lemma Regular.product_rule (h : Regular p) (i : Fin 3) (hx : (S ι).Has 0 x) :
    step i (gain p x) = gain (pd i p) x + gain p (step i x) := by
  funext j
  have hp : T.Has 1 (fcr p) := by simpa using h.coeff'.choose_spec.has
  simp only [step, gain, Pi.add_apply, fcr_pd_real h.per h.cd]
  exact dp_mulD i ((hp.dp i).compat (hx.eval j) (by norm_num))
    (hp.compat ((hx.eval j).dp i) (by norm_num))

omit [Fintype ι] in
lemma step_swap (i j : Fin 3) (x : Chan ι) :
    step i (step j x) = step j (step i x) :=
  funext fun _ => dp_comm ..

lemma step_adjoint (i : Fin 3) (x y : Chan ι) :
    rpair (step i x) y = - rpair x (step i y) := by
  unfold rpair
  rw [← Complex.neg_re, ← Finset.sum_neg_distrib]
  refine congrArg Complex.re (Finset.sum_congr rfl (fun j _ => ?_))
  change T.pair (dp i (x j)) (y j) = - T.pair (x j) (dp i (y j))
  rw [tor_pair, tor_pair, conjD_dp]
  exact pair_dp ..

lemma TopCost.op0 (h : TopCost w p δ) : (S ι).Op 0 (S ι) 0 (gain p) δ :=
  h.op h.upper

lemma TopCost.high (h : TopCost w p δ) (i : Fin 3) (hx : (S ι).Bd 1 x a) :
    (S ι).Bd 0 (gain p (step i x)) (δ * a) := by
  simpa using h.op0.bd ((step_low i).bd hx)

lemma TopCost.dual (h : TopCost w p δ) (g : Weight w C) (i : Fin 3)
    (hx : (S ι).Bd 0 x a) :
    (S ι).Bd (-1) (gain p (step i x)) (δ * (1+C) * a) := by
  have e := ((step_op i 0).bd (h.op0.bd hx))
  rw [h.product_rule i hx.has, one_mul, zero_sub] at e
  simpa [mul_add, add_mul] using e.sub (((h.low i).dual g).bd hx)

/-! ## Finite decomposition of the acceleration -/

open Classical in
def spot (i j : ι) (x : Chan ι) : Chan ι :=
  fun k => if i = k then x j else 0

lemma spot_bd (hx : (S ι).Bd s x a) (i j : ι) : (S ι).Bd s (spot i j x) a := by
  classical
  have g (k) : T.Bd s (spot i j x k) (if i = k then a else 0) := by
    unfold spot
    split_ifs
    · exact hx.eval j
    · exact T.bd_zero s
  simpa using HScale.bd_pi_sum g

omit [Fintype ι] in
lemma gain_spot (w : Field) (i j : ι) (x : Chan ι) :
    gain w (spot i j x) = spot i j (gain w x) := by
  funext k
  simp only [gain, spot]
  split_ifs
  · rfl
  · exact mulD_zero _

abbrev Part (ι : Type) := Tag ⊕ (Option (Fin 4) × ι × ι)

abbrev Slice (ι : Type) := X 3 → Coeff ι

def mainCoeff (p : Slice ι) (d : Tag) : Field := fun x => pick d (p x).p
def auxCoeff (p : Slice ι) (k : Option (Fin 4)) (i j : ι) : Field := fun x => (p x).low k i j

def piece (p : Slice ι) (u : State ι) : Part ι → Chan ι
  | .inl d => gain (mainCoeff p d) (step (index d) (u.jet (some (column d))))
  | .inr (k, j, i) => gain (auxCoeff p k i j) (spot i j (u.jet k))

lemma split (p : Slice ι) (u : State ι) :
    Mode.raw.acc p u = ∑ part, piece p u part := by
  classical
  funext i
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, piece, index,
    column, Finset.sum_apply, gain_spot, spot, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Mode.acc, two_smul, State.jet, Fin.cases_zero, Fin.cases_succ]
  rfl

/-- Slice perturbation. The estimates split into finitely many
basic `piece`s: each principal piece is a `TopCost` gain times
a second derivative; each lower piece reads a jet component and
targets a single channel with a `Low` gain. -/
structure Slender (P : Slice ι) (w : Field) (C δ : ℝ) : Prop where
  weight : Weight w C
  top (d : Tag) : TopCost w (mainCoeff P d) δ
  low (k i j) : Low w (auxCoeff P k i j) δ

variable {P : Slice ι} {u : State ι}

lemma Weight.nonneg (g : Weight w C) : 0 ≤ C :=
  (abs_nonneg _).trans (g.upper 0)

omit [Fintype ι] in
lemma Slender.nonneg (h : Slender P w C δ) : 0 ≤ δ :=
  (abs_nonneg _).trans ((h.top (.inl (0, 0))).upper 0)

omit [Fintype ι] in
lemma Slender.mono {δ' : ℝ} (h : Slender P w C δ) (hle : δ ≤ δ') : Slender P w C δ' :=
  ⟨h.weight, fun d => ⟨(h.top d).toRegular, fun x => ((h.top d).upper x).trans hle,
      fun i x => ((h.top d).grad i x).trans hle⟩,
    fun k i j => ⟨(h.low k i j).toPlain, fun x => ((h.low k i j).bound x).trans hle⟩⟩

lemma Slender.piece_bd (h : Slender P w C δ) (hs : s = 1 ∨ s = 2)
    (hu : (Y ι).Bd s u a) (part) :
    (S ι).Bd (s-2) (piece P u part) (δ * (1+C) * a) := by
  have high : δ ≤ δ * (1+C) := le_mul_of_one_le_right h.nonneg
    (le_add_of_nonneg_right h.weight.nonneg)
  have low : δ * C ≤ δ * (1+C) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) h.nonneg
  have j k := (Y.op_jet_all s k).bd hu
  have b := hu.nonneg
  rcases hs with rfl | rfl <;> norm_num only [one_mul] at j ⊢
  · match part with
    | .inl d => exact (h.top d).dual h.weight _ (j _)
    | .inr (k, m, i) =>
      exact (((h.low k i m).dual h.weight).bd (spot_bd (j k) i m)).mono
        (mul_le_mul_of_nonneg_right low b)
  · match part with
    | .inl d =>
      exact ((h.top d).high _ (j _)).mono (mul_le_mul_of_nonneg_right high b)
    | .inr (k, m, i) =>
      exact (((h.low k i m).applyHigh h.weight).bd (spot_bd (j k) i m)).mono
        (mul_le_mul_of_nonneg_right low b)

lemma slender_small (ι : Type) [Fintype ι] (C : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {P : Slice ι} {w δ}, Slender P w C δ →
      ∀ {s : ℝ}, s = 1 ∨ s = 2 →
        ∀ {u : State ι} {B}, (Y ι).Bd s u B →
          (S ι).Bd (s-2) (Mode.raw.acc P u) (A * δ * B) := by
  let r := Fintype.card (Part ι) * (1+C)
  refine ⟨max 1 r, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro P w δ h s hs u B hu
  rw [split]
  refine (HScale.bd_sum (fun part _ => h.piece_bd hs hu part)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ = r * δ * B := by unfold r; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) h.nonneg) hu.nonneg

/-! ## Verification for perturbative slices -/

lemma slender_of (hp : Has 5 P) (hw : Weight w C)
    (htop : ∀ x, ‖(P x).p‖ ≤ δ)
    (hgrad : ∀ i x, w x * ‖pd i (fun y => (P y).p) x‖ ≤ δ)
    (hlow : ∀ x, w x * ‖(P x).low‖ ≤ δ) : Slender P w C δ := by
  have cd := hp.contDiff (k := 1) (by norm_num)
  rw [Nat.cast_one] at cd
  refine ⟨hw, fun d => ?_, fun k i j => ?_⟩
  · have c : ContDiff ℝ 1 (mainCoeff P d) := (pick d).contDiff.comp cd.fst
    refine ⟨⟨⟨hp.per.comp (fun p => pick d p.1), c.continuous⟩, c⟩,
      fun x => (pick_le ..).trans (htop x), fun i x => ?_⟩
    unfold mainCoeff
    rw [pd_clm _ _ (cd.fst.differentiable (by simp) _), abs_mul, abs_of_pos (hw.pos x)]
    exact (mul_le_mul_of_nonneg_left (pick_le ..) (hw.pos x).le).trans (hgrad i x)
  · refine ⟨⟨hp.per.comp (fun p => p.low k i j),
        continuous_pi_iff.mp (continuous_pi_iff.mp (continuous_pi_iff.mp hp.cont.snd k) i) j⟩,
      fun x => ?_⟩
    rw [abs_mul, abs_of_pos (hw.pos x)]
    exact (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm ((P x).low k i) j).trans
        ((norm_le_pi_norm _ i).trans (norm_le_pi_norm _ k))) (hw.pos x).le).trans (hlow x)

lemma slender_ring {M : ℝ} (h : RingCost P w C δ M) : Slender P w C δ := by
  have per := h.w_bd.has
  have g : Weight w C :=
    ⟨⟨⟨per.per, per.cont⟩, by simpa using per.contDiff (k := 1) (by norm_num)⟩,
      fun x => (h.range x).1, fun x => by simpa [abs_of_pos (h.range x).1] using (h.range x).2.2,
      fun i x => (norm_pd_le w i x).trans (h.lip x), h.hardy⟩
  exact slender_of h.p_bd.has g h.wp (fun i x =>
    (mul_le_mul_of_nonneg_left (norm_pd_le ..) (g.pos x).le).trans (h.grad x)) h.low

lemma weight_one : Weight 1 1 := by
  refine ⟨⟨⟨per_const _, continuous_const⟩, contDiff_const⟩, fun _ => zero_lt_one,
    by simp, fun i x => ?_, ?_⟩
  · change |pd i (fun _ => (1 : ℝ)) x| ≤ _
    simp
  · intro x r hx
    rw [inv_one, fcr, mulD_comm]
    simpa [fc_const, mulD_single] using hx.lower zero_le_one

lemma slender_flat (ι : Type) [Fintype ι] :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ {P : Slice ι} {δ}, Bd 5 P δ → Slender P 1 1 (E * δ) := by
  refine ⟨max 1 (embedCost 3 1 5), le_max_left .., ?_⟩
  intro P δ h
  have c := (h.embed (k := 1) (by norm_num)).mono
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) h.nonneg)
  refine slender_of h.has weight_one (fun x => (norm_fst_le _).trans (c.le x))
    (fun i x => ?_) (fun x => by simpa using (norm_snd_le _).trans (c.le x))
  rw [Pi.one_apply, one_mul]
  change ‖pd i (fun x => ContinuousLinearMap.fst ℝ _ _ (P x)) x‖ ≤ _
  rw [pd_clm i _ (c.reg.differentiable (by norm_num) x)]
  exact (norm_fst_le _).trans ((c.pd i).le x)

lemma main_high (h : Bd 5 P a) (d : Tag) : T.Bd 5 (fcr (mainCoeff P d)) a := by
  let proj := (pick d).comp (ContinuousLinearMap.fst ℝ WP (Option (Fin 4) → ι → ι → ℝ))
  refine (h.proj proj).mono (mul_le_of_le_one_left h.nonneg (proj.opNorm_le_bound zero_le_one ?_))
  exact fun x => by simpa [proj] using (pick_le d x.1).trans (norm_fst_le x)

/-! ## Mixed weights interpolation

If a bi-additive form admits estimates with full weight on either input,
it also admits an estimate with half weight on each. A direct proof using
the energy drop under a Cayley transform of the multiplier.
-/

lemma pr {z : Chan ι} (hx : OK x) (hy : OK y) (hz : OK z) :
    rpair x (y+z) = rpair x y + rpair x z :=
  rpair_add hx hy hz (by norm_num)

lemma pl {z : Chan ι} (hx : OK x) (hy : OK y) (hz : OK z) :
    rpair (x+y) z = rpair x z + rpair y z := by
  rw [rpair_comm, pr hz hx hy, rpair_comm, rpair_comm z]

lemma budget (hx : (S ι).Bd 0 x a) (hy : (S ι).Bd 0 y b) :
    |rpair x y| ≤ a*b := abs_rpair_bd hx hy (by norm_num)

structure BiAdd (F : Chan ι → Chan ι → ℝ) : Prop where
  left {x y z} : Full x → Full y → Full z → F (x+y) z = F x z + F y z
  right {x y z} : Full x → Full y → Full z → F x (y+z) = F x y + F x z

variable {F : Chan ι → Chan ι → ℝ}

lemma BiAdd.difference (f : BiAdd F) {a b : Chan ι}
    (hx : Full x) (hy : Full y) (ha : Full a) (hb : Full b) :
    F (x+a) (y+b) - F (x-a) (y-b) = 2 * (F a y + F x b) := by
  have left z (hz : Full z) : F (x-a) z = F x z - F a z := by
    rw [eq_sub_iff_add_eq, ← f.left (hx.sub ha) ha hz, sub_add_cancel]
  have right z (hz : Full z) : F z (y-b) = F z y - F z b := by
    rw [eq_sub_iff_add_eq, ← f.right hz (hy.sub hb) hb, sub_add_cancel]
  rw [f.left hx ha (hy.add hb), left _ (hy.sub hb), f.right hx hy hb,
    f.right ha hy hb, right _ hx, right _ ha]
  ring

def half (w : Field) : Field := fun x => (Real.sqrt (w x))⁻¹

def energy (w : Field) (x : Chan ι) : ℝ := mass (gain (half w) x)^2

namespace Weight

variable (g : Weight w C)
include g

lemma soft : Plain (half w) :=
  ⟨g.per.comp (fun r => (Real.sqrt r)⁻¹),
    g.continuous.sqrt.inv₀ fun x => (Real.sqrt_pos.2 (g.pos x)).ne'⟩

lemma cancel (hx : OK x) : gain w (gain w⁻¹ x) = x := by
  have e : w * w⁻¹ = 1 := funext fun z => mul_inv_cancel₀ (g.pos z).ne'
  rw [g.stack g.inverse.toPlain hx, e, gain_one]

lemma energy_eq (hx : OK x) : energy w x = rpair x (gain w⁻¹ x) := by
  have e : half w * half w = w⁻¹ := by
    funext z
    simp [half, ← pow_two, inv_pow, Real.sq_sqrt (g.pos z).le]
  rw [energy, ←rpair_self (g.soft.has hx), g.soft.adjoint hx (g.soft.has hx),
    g.soft.stack g.soft hx, e]

lemma drop (hx : Full x) :
    energy w (x + gain w x) - energy w (x - gain w x) = 4 * mass x^2 := by
  have f : BiAdd (fun x y : Chan ι => rpair x (gain w⁻¹ y)) := by
    refine ⟨fun a b c => pl a.ok b.ok (g.inverse.has c.ok), ?_⟩
    intro _ _ _ a b c
    rw [g.inverse.gain_add b.ok c.ok, pr a.ok (g.inverse.has b.ok) (g.inverse.has c.ok)]
  have h := g.has_one hx
  rw [g.energy_eq (hx.ok.add (g.has hx.ok)), g.energy_eq (hx.ok.sub (g.has hx.ok))]
  have e := f.difference hx hx h h
  rw [e, ← g.inverse.adjoint hx.ok (g.has hx.ok), rpair_comm (gain w⁻¹ x),
    g.adjoint hx.ok (g.inverse.has hx.ok), g.cancel hx.ok, rpair_self hx.ok]
  unfold mass
  ring

end Weight

lemma Plain.add_gain (h : Plain p) (g : Plain q) (hx : OK x) :
    gain (p+q) x = gain p x + gain q x := by
  have e : fcr (p+q) = fcr p + fcr q := by
    simp only [fcr, Pi.add_apply, Complex.ofReal_add]
    exact fc_add
      (MeasureTheory.memLp_one_iff_integrable.mp
        (memLp_μ (Complex.continuous_ofReal.comp h.continuous) _))
      (MeasureTheory.memLp_one_iff_integrable.mp
        (memLp_μ (Complex.continuous_ofReal.comp g.continuous) _))
  funext i
  simp only [gain, Pi.add_apply, e]
  exact add_mulD (h.coeff.choose_spec.bd_zero.has.compat (hx.eval i) (by norm_num))
    (g.coeff.choose_spec.bd_zero.has.compat (hx.eval i) (by norm_num))

lemma Weight.resolve (g : Weight w C) (hx : Full x) :
    ∃ y : Chan ι, Full y ∧ x = y + gain w y := by
  let v := (1+w)⁻¹
  have n z : (1+w) z ≠ 0 := (add_pos zero_lt_one (g.pos z)).ne'
  have c : ContDiff ℝ 1 v := (contDiff_const.add g.cd).inv n
  have r : Regular v := ⟨⟨g.per.comp (fun x => (1+x)⁻¹), c.continuous⟩, c⟩
  have e : v + w * v = 1 := by
    rw [← one_add_mul]
    exact funext fun z => mul_inv_cancel₀ (n z)
  refine ⟨_, r.has_one hx, ?_⟩
  rw [g.stack r.toPlain hx.ok, ← r.add_gain (g.toPlain.mul r.toPlain) hx.ok, e, gain_one]

/-- Interpolate by an energy descent. Suppose there's a positive
deficit δ, and take a counterexample of nearly minimal energy
(sum of weighted L² norms squared) for that deficit.

* Write that pair as (1+w) times (u,v).
* Switch to (1-w) times (u,v). This preserves the deficit bound,
  thanks to the `drop` identity, bi-additivity and the two
  full weight estimates.
* Near-minimality then forces the energy drop 4s to be very small:
  s ≪ δ. This is impossible: by even one of the full weight estimates
  (paying an uncontrolled constant for the inverse weight) F on
  that counterexample is bounded by a fixed constant times s.
-/
lemma interpolate (g : Weight w C) {A : ℝ} (hA : 0 ≤ A) (f : BiAdd F)
    (hl : ∀ x y, Full x → Full y → |F (gain w x) y| ≤ A * (mass x * mass y))
    (hr : ∀ x y, Full x → Full y → |F x (gain w y)| ≤ A * (mass x * mass y))
    (hx : Full x) (hy : Full y) :
    2 * |F x y| ≤ A * (energy w x + energy w y) := by
  by_contra! bad
  let e (x y : Chan ι) := energy w x + energy w y
  let δ := 2 * |F x y| - A * e x y
  have hd : 0 < δ := sub_pos.mpr bad
  let failures : Set ℝ :=
    {r | ∃ x y, Full x ∧ Full y ∧ r = e x y ∧ δ + A * e x y ≤ 2 * |F x y|}
  have exists_bad : failures.Nonempty := ⟨_, x, y, hx, hy, rfl, by unfold δ; simp⟩
  have pos x y : 0 ≤ e x y := by unfold e energy; positivity
  have below : BddBelow failures := ⟨0, by rintro _ ⟨x, y, _, _, rfl, _⟩; apply pos⟩
  obtain ⟨M, hm⟩ := g.inverse.op_exists (ι := ι)
  have hm0 := hm.nonneg
  let D := A * M * (1+C)^2 + 1
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨_, ⟨u, v, hu', hv', rfl, hbig⟩, hsmall⟩ := exists_lt_of_csInf_lt exists_bad
    (lt_add_of_pos_right _ (div_pos hd hD))
  obtain ⟨u, hu, rfl⟩ := g.resolve hu'
  obtain ⟨v, hv, rfl⟩ := g.resolve hv'
  let s := mass u^2 + mass v^2
  have spos : 0 ≤ s := by unfold s; positivity
  have ss : 2 * (mass u * mass v) ≤ s := by
    unfold s
    linarith only [sq_nonneg (mass u - mass v)]
  have drop : e (u + gain w u) (v + gain w v) - e (u - gain w u) (v - gain w v) = 4*s := by
    unfold e s
    linear_combination g.drop hu + g.drop hv
  have err : |F (u + gain w u) (v + gain w v)| - |F (u - gain w u) (v - gain w v)| ≤
      2 * (A * s) := by
    refine (abs_sub_abs_le_abs_sub ..).trans ?_
    rw [f.difference hu hv (g.has_one hu) (g.has_one hv), abs_mul, abs_of_pos zero_lt_two]
    gcongr
    refine (abs_add_le ..).trans ((add_le_add (hl _ _ hu hv) (hr _ _ hu hv)).trans ?_)
    rw [← mul_add, ← two_mul]
    gcongr
  have smaller : e (u - gain w u) (v - gain w v) ∈ failures := by
    refine ⟨_, _, hu.sub (g.has_one hu), hv.sub (g.has_one hv), rfl, ?_⟩
    linear_combination hbig + 2 * err - A * drop
  have small : D * s < δ := by
    rw [← lt_div_iff₀' hD]
    linarith only [csInf_le below smaller, hsmall, drop, spos]
  have up {x : Chan ι} (h : OK x) :
      (S ι).Bd 0 (x + gain w x) ((1+C) * mass x) := by
    rw [add_mul, one_mul]
    exact h.bd.add ((g.op g.upper).bd h.bd)
  apply small.not_ge
  calc
    δ ≤ 2 * |F (u + gain w u) (v + gain w v)| :=
      (le_add_of_nonneg_right (mul_nonneg hA (pos ..))).trans hbig
    _ ≤ 2 * (A * ((M * ((1+C) * mass u)) * ((1+C) * mass v))) := by
      gcongr
      have l := hl _ _ (g.inverse.has_one hu') hv'
      rw [g.cancel hu'.ok] at l
      refine l.trans (mul_le_mul_of_nonneg_left (mul_le_mul
        (hm.bd (up hu.ok)).norm_le (up hv.ok).norm_le
        ((S _).norm_nonneg ..) (hm.bd (up hu.ok)).nonneg) hA)
    _ = A * M * (1+C)^2 * (2 * (mass u * mass v)) := by ring
    _ ≤ D * s := (mul_le_mul_of_nonneg_left ss (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) spos)

/-! ## Weighted slice estimates -/

abbrev Works (B : Stereo ι) (R : ℝ) := (S ι).Op 0 (S ι) 0 B R

structure Box (B : Stereo ι) (R : ℝ) : Prop where
  works : Works B R
  full ⦃x : Chan ι⦄ : Full x → Full (B x)
  self ⦃x y : Chan ι⦄ : OK x → OK y → rpair (B x) y = rpair x (B y)

structure Lens (w : Field) (B : Stereo ι) (R : ℝ) : Prop extends Box B R where
  bracket_bd (i) ⦃x : Chan ι⦄ : Full x → (S ι).Bd 0 (bracket i B x) (R * mass x)
  gain_w : Smooths B w R

/-- Test multiplication by q against B. -/
def hear (B : Stereo ι) (q : Field) (x y : Chan ι) : ℝ :=
  rpair (gain q x) (B y)

/-- Antisymmetry defect upon spending a derivative on the first slot. -/
def defect (B : Stereo ι) (p : Field) (i : Fin 3) (x y : Chan ι) : ℝ :=
  hear B p (step i x) y + hear B p (step i y) x

variable {B : Stereo ι} {R : ℝ}

lemma hear_bound (h : Works B R) (plain : Plain q) (hq : ∀ x, |q x| ≤ δ)
    (hx : (S ι).Bd 0 x a) (hy : (S ι).Bd 0 y b) :
    |hear B q x y| ≤ R * δ * (a * b) := by
  exact (budget ((plain.op hq).bd hx) (h.bd hy)).trans (le_of_eq (by ring))

namespace Lens
variable (h : Lens w B R)
include h

lemma hear_left (hq : Plain q) {z : Chan ι} (hx : OK x) (hy : OK y) (hz : OK z) :
    hear B q (x+y) z = hear B q x z + hear B q y z := by
  unfold hear
  rw [hq.gain_add hx hy, pl (hq.has hx) (hq.has hy) (h.works.has hz)]

lemma hear_right (hq : Plain q) {z : Chan ι} (hx : OK x) (hy : OK y) (hz : OK z) :
    hear B q x (y+z) = hear B q x y + hear B q x z := by
  unfold hear
  rw [h.works.add hy hz, pr (hq.has hx) (h.works.has hy) (h.works.has hz)]

lemma hear_biAdd (hq : Plain q) : BiAdd (hear B q) :=
  ⟨fun a b c => h.hear_left hq a.ok b.ok c.ok, fun a b c => h.hear_right hq a.ok b.ok c.ok⟩

lemma defect_biAdd (hp : Plain p) (i) : BiAdd (defect B p i) := by
  have left {x y z : Chan ι} (hx : Full x) (hy : Full y) (hz : Full z) :
      defect B p i (x+y) z = defect B p i x z + defect B p i y z := by
    unfold defect
    rw [(step_low i).add hx hy,
      h.hear_left hp ((step_low i).has hx) ((step_low i).has hy) hz.ok,
      h.hear_right hp ((step_low i).has hz) hx.ok hy.ok, add_add_add_comm]
  refine ⟨left, fun {x y z} hx hy hz => ?_⟩
  have swap y : defect B p i x y = defect B p i y x := add_comm ..
  rw [swap, left hy hz hx, swap y, swap z]

/-- Shift weight onto the coefficient, paying a clash.
Importantly, `Smooths` gives control even if we can only bound
the left slot of the error pairing in H⁻¹. -/
lemma shift (g : Weight w C) (hq : Plain q)
    (hx : OK x) (hy : Full y) :
    hear B q x (gain w y) = hear B (w*q) x y + rpair (gain q x) (clash B w y) := by
  unfold hear
  rw [← g.stack hq hx, g.adjoint (hq.has hx) (h.works.has hy.ok),
    ← pr (hq.has hx) (g.has (h.works.has hy.ok)) (Full.ok (h.gain_w hy).has)]
  rw [clash, add_sub_cancel]

omit h in
lemma charge {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le ..).trans (add_le_add hx hy)

lemma hear_low (g : Weight w C) (qcost : Low w q δ)
    (hx : Full x) (hy : Full y) :
    2 * |hear B q x y| ≤ (1+C) * R * δ * (energy w x + energy w y) := by
  have hd : 0 ≤ δ := (abs_nonneg _).trans (qcost.bound 0)
  have hc := g.nonneg
  have hr := h.works.nonneg
  refine interpolate g (by positivity) (h.hear_biAdd qcost.toPlain) ?_ ?_ hx hy <;>
    intro x y hx hy <;>
    have simple := hear_bound h.works (g.toPlain.mul qcost.toPlain) qcost.bound hx.ok.bd hy.ok.bd
  · rw [hear, qcost.stack g.toPlain hx.ok, mul_comm q]
    exact simple.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hr (le_add_of_nonneg_right hc)) hd)
        (mul_nonneg ((S _).norm_nonneg ..) ((S _).norm_nonneg ..)))
  · rw [h.shift g qcost.toPlain hx.ok hy]
    exact (charge simple (abs_rpair_bd ((qcost.dual g).bd hx.ok.bd) (h.gain_w hy)
        (by norm_num))).trans (le_of_eq (by unfold mass; ring))

/-- Spatial integration by parts. -/
lemma div (hq : Regular q) (i) (hx : Full x) (hy : Full y) :
    hear B q (step i x) y + hear B q x (step i y) =
      -(hear B (pd i q) x y + rpair (gain q x) (bracket i B y)) := by
  have e := step_adjoint i (gain q x) (B y)
  rw [hq.product_rule i hx.ok, pl ((hq.partial i).has hx.ok)
    (hq.has ((step_low i).has hx)) (h.works.has hy.ok)] at e
  unfold hear bracket
  rw [rpair_sub (hq.has hx.ok) ((step_low i).has (h.full hy))
    (h.works.has ((step_low i).has hy)) (by norm_num)]
  linear_combination e

/-- The antisymmetry defect costs three terms with differentiated
coefficients or operators. Particularly useful at Lipschitz
regularity. -/
lemma defect_eq (hq : Regular q) (i) (hx : Full x) (hy : Full y) :
    defect B q i x y =
      -(hear B (pd i q) x y + rpair (gain q x) (bracket i B y) +
        rpair (clash B q x) (step i y)) := by
  have d := h.div hq i hx hy
  have sy := (step_low i).has hy
  have gx := hq.has hx.ok
  rw [clash, rpair_comm _ (step i y),
    rpair_sub sy (h.works.has gx) (hq.has (h.works.has hx.ok)) (by norm_num),
    ← hq.adjoint sy (h.works.has hx.ok), rpair_comm (step i y), h.self gx sy]
  unfold defect hear
  unfold hear at d
  linear_combination d

end Lens

lemma weight_mul (g : Weight w C) (hp : TopCost w p δ) (x) : |(w*p) x| ≤ C * δ := by
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (g.upper x) (hp.upper x) (abs_nonneg _) g.nonneg

lemma weight_mul_pd (g : Weight w C) (hp : TopCost w p δ) (i x) :
    |pd i (w*p) x| ≤ (1+C)*δ := by
  rw [show w*p = fun x => w x * p x from rfl,
    pd_mul i (g.cd.differentiable (by simp) _) (hp.cd.differentiable (by simp) _),
    add_mul, one_mul, add_comm δ]
  refine Lens.charge ?_ (hp.grad i x)
  rw [abs_mul]
  exact mul_le_mul (g.grad i x) (hp.upper x) (abs_nonneg _) g.nonneg

namespace Lens
variable (h : Lens w B R) (g : Weight w C) (hp : TopCost w p δ)
    (hk : Smooths B (w*p) (R*δ))
include h g hp hk

lemma lip_defect (i) (hx : Full x) (hy : Full y) :
    |defect B (w*p) i x y| ≤ 2*(1+C)*R*δ * (mass x * mass y) := by
  have reg := g.toRegular.mul hp.toRegular
  have fee := hear_bound h.works (reg.partial i) (weight_mul_pd g hp i) hx.ok.bd hy.ok.bd
  have err := budget ((reg.op (weight_mul g hp)).bd hx.ok.bd) (h.bracket_bd i hy)
  have comm := abs_rpair_bd (hk hx) ((step_op i 0).bd hy.ok.bd) (by norm_num)
  rw [h.defect_eq reg i hx hy, abs_neg]
  exact (charge (charge fee err) comm).trans (le_of_eq (by unfold mass; ring))

omit hk in
-- With a weight on one input, we reduce to the Lipschitz estimate
-- for the product of the weight and the principal coefficient.
lemma defect_shift (i) (hx : Full x) (hy : Full y) :
    defect B p i x (gain w y) =
      defect B (w*p) i x y + rpair (gain p (step i x)) (clash B w y) +
        hear B p (gain (pd i w) y) x := by
  unfold defect
  have sy := (step_low i).has hy
  rw [h.shift g hp.toPlain ((step_low i).has hx) hy, g.product_rule i hy.ok,
    h.hear_left hp.toPlain ((g.partial i).has hy.ok) (g.has sy) hx.ok]
  unfold hear
  rw [hp.stack g.toPlain sy, mul_comm p]
  ring

lemma defect_bd (i) (hx : Full x) (hy : Full y) :
    2 * |defect B p i x y| ≤ (3+4*C)*R*δ * (energy w x + energy w y) := by
  have hd := (abs_nonneg _).trans (hp.upper 0)
  have hc := g.nonneg
  have hr := h.works.nonneg
  have shift {x y : Chan ι} (hx : Full x) (hy : Full y) :
      |defect B p i x (gain w y)| ≤ (3+4*C)*R*δ * (mass x * mass y) := by
    have lip := h.lip_defect g hp hk i hx hy
    have move := abs_rpair_bd (hp.dual g i hx.ok.bd) (h.gain_w hy) (by norm_num)
    have fee := hear_bound h.works hp.toPlain hp.upper
      (((g.partial i).op (g.grad i)).bd hy.ok.bd) hx.ok.bd
    rw [h.defect_shift g hp i hx hy]
    exact (charge (charge lip move) fee).trans (le_of_eq (by unfold mass; ring))
  refine interpolate g (by positivity) (h.defect_biAdd hp.toPlain i)
    (fun x y hx hy => ?_) (fun _ _ => shift) hx hy
  rw [defect, add_comm, mul_comm (mass x)]
  exact shift hy hx

end Lens

/-! ## The quadratic correction

At fixed time the symmetric defects suffice for the purely spatial
terms. If exactly one slot is temporal, a small total derivative
remains. `slope` below is the product rule formula for it. -/

structure Instrument (P : Slice ι) (w : Field) (B : Stereo ι) (R δ : ℝ) : Prop where
  lens : Lens w B R
  comm (d : Tag) : Smooths B (w * mainCoeff P d) (R*δ)

structure Chord (w : Field) (z : ℝ) (x : Chan ι) : Prop where
  full : Full x
  bd : (S ι).Bd 0 x z
  half_bd : (S ι).Bd 0 (gain (half w) x) z

variable {z : ℝ}

lemma Chord.energy_le (h : Chord w z x) : energy w x ≤ z^2 :=
  pow_le_pow_left₀ ((S ι).norm_nonneg ..) h.half_bd.norm_le _

lemma Chord.spot (h : Chord w z x) (i j) : Chord w z (spot i j x) :=
  ⟨(spot_bd h.full.bd i j).has, spot_bd h.bd i j, by rw [gain_spot]; exact spot_bd h.half_bd i j⟩

lemma Chord.collect {r A : ℝ} (hx : Chord w z x) (hy : Chord w z y) (ha : 0 ≤ A)
    (h : 2 * r ≤ A * (energy w x + energy w y)) : r ≤ A * z^2 := by
  have e := h.trans (mul_le_mul_of_nonneg_left (add_le_add hx.energy_le hy.energy_le) ha)
  linarith only [e]

def fee (C R δ : ℝ) := (3 + 4*C) * R * δ

abbrev strum (u : State ι) (a : Fin 4) : Chan ι := u.jet (some a)

/-- Entries `i, j` of the spatial-spatial flux. -/
def wave (P : Slice ι) (B : Stereo ι) (u : State ι) (d : Tag) (i j : Fin 3) :=
  hear B (mainCoeff P d) (strum u i.succ) (strum u j.succ)

/-- Product rule derivative of the flux. -/
def slope (P : Slice ι) (pt : Tag → Field) (B Bt : Stereo ι) (u : State ι)
    (d : Tag) (i j : Fin 3) :=
  let q := mainCoeff P d
  let x := strum u i.succ
  let y := strum u j.succ
  let v := strum u 0
  hear B (pt d) x y + hear B q (step i v) y +
    (hear Bt q x y + hear B q x (step j v))

def halfMix (M : Fin 3 → ℝ) (b c : Fin 4) : ℝ :=
  Fin.cases (motive := fun _ => ℝ)
    (Fin.cases (motive := fun _ => ℝ) 0 (fun j => M j / 2) c)
    (fun j => Fin.cases (motive := fun _ => ℝ) (-M j / 2) (fun _ => 0) c)
    b

/-- Each term in the acceleration comes with a signed half-flux. -/
def mix (a : Fin 4) (m : Tag → Fin 3 → Fin 3 → ℝ) : Part ι → ℝ
  | .inl d => halfMix (m d (index d)) (column d) a
  | .inr _ => 0

/-- Third rank symmetry argument: symmetric in the first two
(spatial) indices and approximately skew in the last two. The
uncancelled terms (one temporal index) can also be estimated
given a formula M for T(i,0,j)-T(j,i,0). -/
lemma balance {K : ℝ} (T : Fin 3 → Fin 4 → Fin 4 → ℝ)
    (M : Fin 3 → Fin 3 → ℝ)
    (sym : ∀ i j c, T i j.succ c = T j i.succ c)
    (skew : ∀ i b c, |T i b c + T i c b| ≤ K)
    (err : ∀ i j, |T i 0 j.succ - T j i.succ 0 - M i j| ≤ 4*K)
    (i b c) : |T i b c - halfMix (M i) b c| ≤ 3*K := by
  simp only [abs_le] at *
  cases b using Fin.cases <;> cases c using Fin.cases <;>
    simp only [halfMix, Fin.cases_zero, Fin.cases_succ, sub_zero]
  · constructor <;> linarith only [skew i 0 0]
  · rename_i j
    constructor <;> linarith only [skew i 0 j.succ, err i j, sym i j 0]
  · rename_i j
    constructor <;> linarith only [skew i 0 j.succ, err i j, sym i j 0]
  · rename_i j k
    constructor <;>
      linarith only [sym i j k.succ, sym j k i.succ, sym k i j.succ,
        skew i j.succ k.succ, skew j k.succ i.succ, skew k i.succ j.succ]

/-- Slice configuration. `pt`, `Bt`: time derivatives.
Costs:
* `C` for the weight.
* `R` for the observable, `δ` for the coefficients;
  `Smooths` costs `R*δ` for the weighted principal coefficients.
* `e`: unweighted jet cost (derivative part).
* `z`: jet cost, both weighted and unweighted.

In `quiet` we estimate a boundary term using e; in `total` we
estimate all the errors in terms of z. -/
structure Frame (P : Slice ι) (pt : Tag → Field) (w : Field)
    (B Bt : Stereo ι) (u : State ι) (C R δ e z : ℝ) : Prop where
  slim : Slender P w C δ
  tune : Instrument P w B R δ
  rate : Works Bt R
  lower (d : Tag) : Low w (pt d) δ
  chord (a : _) : Chord w z (u.jet a)
  dry (a : _) : (S ι).Bd 0 (strum u a) e

namespace Frame
variable {pt : Tag → Field} {Bt : Stereo ι} {e : ℝ}
    (f : Frame P pt w B Bt u C R δ e z)
include f

lemma base : R*δ ≤ fee C R δ := by
  unfold fee
  rw [mul_assoc]
  exact le_mul_of_one_le_left (mul_nonneg f.rate.nonneg f.slim.nonneg)
    (by linarith only [f.slim.weight.nonneg])

lemma nonneg : 0 ≤ fee C R δ :=
  (mul_nonneg f.rate.nonneg f.slim.nonneg).trans f.base

lemma quiet (a) (v : Part ι) : |mix a (wave P B u) v| ≤ fee C R δ * e^2 := by
  have h := mul_nonneg f.nonneg (sq_nonneg e)
  match v with
  | .inr _ => simpa [mix] using h
  | .inl d =>
    have s j : |wave P B u d (index d) j| ≤ fee C R δ * e^2 := by
      rw [pow_two]
      exact (hear_bound f.tune.lens.works (f.slim.top d).toPlain (f.slim.top d).upper
        (f.dry _) (f.dry _)).trans (mul_le_mul_of_nonneg_right f.base (mul_self_nonneg e))
    rw [mix]
    cases column d using Fin.cases <;> cases a using Fin.cases <;>
      simp only [halfMix, Fin.cases_zero, Fin.cases_succ, abs_div, abs_neg, abs_zero,
        abs_of_pos (zero_lt_two : (0 : ℝ) < 2), h]
    all_goals exact (half_le_self (abs_nonneg _)).trans (s _)

lemma soft_low (hq : Low w q δ) (hx : Chord w z x) (hy : Chord w z y) :
    |hear B q x y| ≤ fee C R δ * z^2 := by
  refine hx.collect hy f.nonneg
    ((f.tune.lens.hear_low f.slim.weight hq hx.full hy.full).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [f.slim.weight.nonneg]) f.rate.nonneg) f.slim.nonneg

/-- That formula M is supplied by `slope`. -/
lemma off (d) (i j) :
    |hear B (mainCoeff P d) (step i (strum u 0)) (strum u j.succ) -
      hear B (mainCoeff P d) (step j (strum u i.succ)) (strum u 0) -
      slope P pt B Bt u d i j| ≤ 4 * (fee C R δ * z^2) := by
  let K := fee C R δ * z^2
  let q := mainCoeff P d
  let x := strum u i.succ
  let y := strum u j.succ
  let v := strum u 0
  have hx : Chord w z x := f.chord _
  have hy : Chord w z y := f.chord _
  have hv : Chord w z v := f.chord _
  have hp := f.slim.top d
  have bc := f.tune.lens
  have hd : |hear Bt q x y| ≤ K := by
    refine (hear_bound f.rate hp.toPlain hp.upper hx.bd hy.bd).trans ?_
    simpa [K, pow_two] using mul_le_mul_of_nonneg_right f.base (sq_nonneg z)
  have br := (bc.bracket_bd j hv.full).mono
    (mul_le_mul_of_nonneg_left hv.bd.norm_le f.rate.nonneg)
  have ha : |rpair (gain q x) (bracket j B v)| ≤ K := calc
    _ ≤ (δ*z)*(R*z) := budget (hp.op0.bd hx.bd) br
    _ = R*δ*z^2 := by ring
    _ ≤ K := mul_le_mul_of_nonneg_right f.base (sq_nonneg z)
  simp only [slope, abs_le]
  constructor <;> linarith only [abs_le.mp (f.soft_low (hp.low j) hx hv),
    abs_le.mp (f.soft_low (f.lower d) hx hy), abs_le.mp hd, abs_le.mp ha,
    bc.div hp.toRegular j hx.full hv.full]

lemma defect_error (a) (part : Part ι) :
    |rpair (piece P u part) (B (strum u a)) - mix a (slope P pt B Bt u) part| ≤
      3 * (fee C R δ * z^2) := by
  match part with
  | .inr (k, j, i) =>
    rw [mix, sub_zero]
    exact (f.soft_low (f.slim.low k i j) ((f.chord k).spot i j) (f.chord _)).trans
      (le_mul_of_one_le_left (mul_nonneg f.nonneg (sq_nonneg z)) (by norm_num))
  | .inl d =>
    refine balance (fun i b c => hear B (mainCoeff P d) (step i (strum u b)) (strum u c))
      (slope P pt B Bt u d) ?_ ?_ (f.off d) _ _ _
    · intro i j c
      simp only [strum, State.jet, Fin.cases_succ]
      exact congrArg (fun x => hear _ _ x _) (step_swap i j u.1)
    · intro i b c
      exact (f.chord _).collect (f.chord _) f.nonneg (f.tune.lens.defect_bd
        f.slim.weight (f.slim.top d) (f.tune.comm d) i (f.chord _).full (f.chord _).full)

lemma piece_ok (part) : OK (piece P u part) := by
  match part with
  | .inr (k, j, i) => exact (f.slim.low k i j).has ((f.chord k).spot i j).full.ok
  | .inl d => exact (f.slim.top d).has ((step_low _).has (f.chord _).full)

lemma total (a) :
    |rpair (Mode.raw.acc P u) (B (strum u a)) -
      ∑ part : Part ι, mix a (slope P pt B Bt u) part| ≤
      (Fintype.card (Part ι) * (3 * fee C R δ)) * z^2 := by
  rw [split, mul_assoc, mul_assoc 3]
  classical
  rw [← Finset.card_univ]
  generalize (Finset.univ : Finset (Part ι)) = s
  induction s using Finset.induction with
  | empty => simp [rpair]
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp, Finset.card_insert_of_notMem hp,
      pl (f.piece_ok p) (HScale.has_sum (fun p _ => f.piece_ok p))
        (f.tune.lens.works.has (f.chord _).full.ok),
      add_sub_add_comm, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _)]
    exact (abs_add_le ..).trans (add_le_add (f.defect_error a p) ih)

end Frame

end Slices

section Time

/-! ## Path derivative and fundamental theorem -/

variable {ι : Type} [Fintype ι]

structure Plays (I : Set ℝ) (x v : ℝ → Chan ι) : Prop where
  der : Der I x v
  pos : (S ι).ContOn 0 x I
  vel : (S ι).ContOn 0 v I

def MovesTest (I : Set ℝ) (B Bt : ℝ → Stereo ι) : Prop :=
  ∀ x v, Plays I x v → Plays I (fun t => B t (x t)) (fun t => Bt t (x t) + B t (v t))

variable {I : Set ℝ} {t : ℝ} {B Bt : ℝ → Stereo ι}
    {u : ℝ → State ι} {C : ℝ}

lemma plays_strum (hu : PairData I u C) (j : Fin 3) :
    Plays I (fun t => strum (u t) j.succ) (fun t => step j (strum (u t) 0)) := by
  have g (a) : (S ι).ContOn 1 (fun t => strum (u t) a) I := by
    simpa [show (2:ℝ)-1=1 by norm_num] using (Y.op_jet_all 2 (some a)).contOn hu.cont
  refine ⟨fun i k t ht => ?_, (g _).lower zero_le_one, (step_low j).contOn (g _)⟩
  simp only [step, strum, State.jet, Fin.cases_zero, Fin.cases_succ, dp]
  exact (hu.dt t ht i k).const_mul _

lemma Plays.varies (ho : I.OrdConnected) (ht : t ∈ I)
    {x v : ℝ → Chan ι} (h : Plays I x v) (i : ι) :
    Energy.Base.Varies I t (fun r => x r i) (v t i) := by
  have e : (S ι).Op 0 T 0 (fun y => y i) 1 := ((S ι).op_lower le_rfl).atIndex i
  have xp := e.contOn h.pos
  have vp := e.contOn h.vel
  have prim := T.prim_of_deriv (u := fun r => x r i) ho vp.read (h.der i)
  exact ⟨_, _, prim.deriv vp ho ht (xp.has ht), fun _ hs => (xp.has hs).pack_val,
    (vp.has ht).pack_val⟩

lemma gain_rpair (p : Field) (x y : Chan ι) :
    rpair (gain p x) y = ∑ i, Energy.Base.w p (y i) (x i) := by
  rw [rpair_comm, rpair, Complex.re_sum]
  rfl

lemma derivative (ho : I.OrdConnected) (ht : t ∈ I)
    {k : X 4 → ℝ} (hk : ∀ s ∈ I, ∀ x, CAt 1 k (X.cons s x))
    {x v y z : ℝ → Chan ι} (hx : Plays I x v) (hy : Plays I y z) :
    HasDerivWithinAt (fun s => rpair (gain (slice k s) (x s)) (y s))
      (rpair (gain (slice (pd 0 k) t) (x t)) (y t) + rpair (gain (slice k t) (v t)) (y t)
        + rpair (gain (slice k t) (x t)) (z t)) I t := by
  simp only [gain_rpair, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum (fun i _ =>
    Energy.Base.w_deriv ht hk (hy.varies ho ht i) (hx.varies ho ht i))

def field (L : LinearEq ι) (d : Tag) : X 4 → ℝ :=
  fun x => pick d (L.wp x)

def speed (L : LinearEq ι) (t : ℝ) (d : Tag) : Field :=
  slice (pd 0 (field L d)) t

variable {L : LinearEq ι} {w : Field} {R δ e z : ℝ}

omit [Fintype ι] in
lemma field_c1 (hl : COn 1 L.wp {x | x 0 ∈ I}) (d : Tag) :
    ∀ s ∈ I, ∀ x, CAt 1 (field L d) (X.cons s x) := by
  intro s hs x
  refine (pick d).contDiff.contDiffAt.comp _ (hl _ ?_)
  simpa

lemma wave_deriv (ho : I.OrdConnected) (ht : t ∈ I) (hu : PairData I u C)
    (hl : COn 1 L.wp {x | x 0 ∈ I}) (hb : MovesTest I B Bt)
    {C' : ℝ} (f : Frame (slice L t) (speed L t) w (B t) (Bt t) (u t) C' R δ e z)
    (d i j) :
    HasDerivWithinAt (fun t => wave (slice L t) (B t) (u t) d i j)
      (slope (slice L t) (speed L t) (B t) (Bt t) (u t) d i j) I t := by
  have der := derivative ho ht (field_c1 hl d) (plays_strum hu i)
    (hb _ _ (plays_strum hu j))
  have gv a : Full (strum (u t) a) := (f.chord _).full
  have gx := (f.slim.top d).has (gv i.succ).ok
  rw [show mainCoeff (slice L t) d = slice (field L d) t from rfl] at gx
  rw [pr gx (f.rate.has (gv j.succ).ok)
    (f.tune.lens.works.has ((step_low j).has (gv 0)))] at der
  exact der

/-- Perturbative data required over a time interval. -/
structure Song (I : Set ℝ) (L : LinearEq ι) (u : ℝ → State ι)
    (w : ℝ → Field) (z : ℝ → ℝ) (C δ E : ℝ) : Prop where
  data : PairData I u E
  smooth : COn 1 L.wp {x | x 0 ∈ I}
  thin (t : ℝ) : t ∈ I → Slender (slice L t) (w t) C δ
  dt (x : X 4) : x 0 ∈ I → w (x 0) x.tail * ‖pd 0 L.wp x‖ ≤ δ
  cont : ContinuousOn z I
  budget (t : ℝ) : t ∈ I → E ≤ z t
  cost (t : ℝ) (ht : t ∈ I) (a) : (S ι).Bd 0 (gain (half (w t)) ((u t).jet a)) (z t)

namespace Song

variable {W : ℝ → Field} {Z : ℝ → ℝ} {E : ℝ} (h : Song I L u W Z C δ E)
include h

lemma frame (ht : t ∈ I) (hi : UniqueDiffOn ℝ I)
    {B Bt : Stereo ι}
    (hb : Instrument (slice L t) (W t) B R δ) (hv : Works Bt R) :
    Frame (slice L t) (speed L t) (W t) B Bt (u t) C R δ E (Z t) := by
  have dry a : (S ι).Bd 0 ((u t).jet a) E := by
    simpa using (Y.op_jet_all 1 a).bd (h.data.bound t ht)
  have wet a : Full ((u t).jet a) := by
    have m := (Y.op_jet_all 2 a).has (h.data.cont.has ht)
    rwa [show (2:ℝ)-1=1 by norm_num] at m
  refine ⟨h.thin _ ht, hb, hv, fun d => ⟨⟨?_, ?_⟩, ?_⟩,
    fun a => ⟨wet a, (dry a).mono (h.budget _ ht), h.cost _ ht a⟩, fun _ => dry _⟩
  · intro x k
    have df x : HasDerivWithinAt (fun r => slice (field L d) r x) (speed L t d x) I t :=
      (hasDerivAt_slice
        ((field_c1 h.smooth d t ht x).differentiableAt (by norm_num))).hasDerivWithinAt
    exact (hi _ ht).eq_deriv I (df _) ((df _).congr
      (fun _ hr => ((h.thin _ hr).top d).per x k) (((h.thin _ ht).top d).per x k))
  · apply continuous_iff_continuousAt.mpr
    intro x
    have hx : ContinuousAt (X.cons t) x :=
      (X.continuous_cons.comp (continuous_const.prodMk continuous_id)).continuousAt
    exact (((field_c1 h.smooth d t ht x).continuousAt_fderiv
      (by norm_num)).comp hx).clm_apply continuousAt_const
  · intro x
    have c : X.cons t x 0 ∈ I := by simpa
    have wp := (h.thin t ht).weight.pos x
    unfold speed field slice
    rw [pd_clm 0 (pick d) ((h.smooth _ c).differentiableAt (by norm_num)),
      abs_mul, abs_of_pos wp]
    exact (mul_le_mul_of_nonneg_left (pick_le ..) wp.le).trans (by simpa using h.dt _ c)

end Song

open MeasureTheory intervalIntegral in
-- Use FTC comparison; no need to prove the derivative integrable.
lemma correction {f g g' c : ℝ → ℝ} {A a b : ℝ}
    (hab : a ≤ b)
    (hc : IntervalIntegrable c volume a b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (h : ∀ x ∈ Icc a b, |f x - g' x| ≤ c x)
    (h1 : |g a| ≤ A) (h2 : |g b| ≤ A) :
    |∫ x in a..b, f x| ≤ 2 * A + |∫ x in a..b, c x| := by
  by_cases hi : IntervalIntegrable f volume a b
  swap
  · have := (abs_nonneg _).trans h1
    rw [intervalIntegral.integral_undef hi, abs_zero]
    positivity
  have cnt : ContinuousOn g (Icc a b) := fun x hx => (hd x hx).continuousWithinAt
  have right x (hx : x ∈ Ioo a b) :=
    ((hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
      (s := Ioi x)
  have lo := sub_le_integral_of_hasDeriv_right_of_le hab cnt right
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hi.add hc)) (fun x hx => by
      linarith only [(abs_le.mp (h x (Ioo_subset_Icc_self hx))).1])
  have up := integral_le_sub_of_hasDeriv_right_of_le hab cnt right
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hi.sub hc)) (fun x hx => by
      linarith only [(abs_le.mp (h x (Ioo_subset_Icc_self hx))).2])
  rw [intervalIntegral.integral_add hi hc] at lo
  rw [intervalIntegral.integral_sub hi hc] at up
  rw [abs_le]
  constructor <;> linarith only [lo, up, abs_le.mp h1, abs_le.mp h2, le_abs_self (∫ x in a..b, c x)]

lemma correction' {f g g' c : ℝ → ℝ} {A a b : ℝ}
    (hc : ContinuousOn c (uIcc a b))
    (hd : ∀ x ∈ uIcc a b, HasDerivWithinAt g (g' x) (uIcc a b) x)
    (h : ∀ x ∈ uIcc a b, |f x - g' x| ≤ c x)
    (hfee : ∀ x ∈ uIcc a b, |g x| ≤ A) :
    |∫ x in a..b, f x| ≤ 2 * A + |∫ x in a..b, c x| := by
  have hi := hc.intervalIntegrable (μ := MeasureTheory.volume)
  have ha := hfee _ left_mem_uIcc
  have hb := hfee _ right_mem_uIcc
  rcases le_total a b with l | l
  · rw [uIcc_of_le l] at hd h
    exact correction l hi hd h ha hb
  · rw [uIcc_of_ge l] at hd h
    rw [intervalIntegral.integral_symm, abs_neg]
    rw [intervalIntegral.integral_symm (f := c)]
    rw [abs_neg]
    exact correction l hi.symm hd h hb ha

omit [Fintype ι] in
lemma mix_deriv {M : ℝ → Tag → Fin 3 → Fin 3 → ℝ} {N}
    (hd : ∀ d i j, HasDerivWithinAt (fun t => M t d i j) (N d i j) I t)
    (a) (v : Part ι) :
    HasDerivWithinAt (fun t => mix a (M t) v) (mix a N v) I t := by
  match v with
  | .inr _ => exact hasDerivWithinAt_const ..
  | .inl d =>
    simp only [mix]
    cases column d using Fin.cases <;> cases a using Fin.cases <;>
      simp only [halfMix, Fin.cases_zero, Fin.cases_succ]
    · exact hasDerivWithinAt_const ..
    · exact (hd ..).div_const 2
    · exact (hd ..).neg.div_const 2
    · exact hasDerivWithinAt_const ..

/-- Boundary terms plus integrated defect. Here I₂ represents the
time integral of `z²`. -/
def budget_total (ι : Type) [Fintype ι] (C R δ E I₂ : ℝ) :=
  2 * |Fintype.card (Part ι) * (fee C R δ * E^2)| +
    |(Fintype.card (Part ι) * (3 * fee C R δ)) * I₂|

lemma Song.bound {s : ℝ} {W : ℝ → Field} {Z : ℝ → ℝ} {E : ℝ}
    (h : Song (uIcc s t) L u W Z C δ E)
    (hb : MovesTest (uIcc s t) B Bt)
    (hi : ∀ t' ∈ uIcc s t, Instrument (slice L t') (W t') (B t') R δ)
    (hv : ∀ t' ∈ uIcc s t, Works (Bt t') R) (a : Fin 4) :
    |∫ r in s..t, rpair (L.gen .raw r (u r)).2 (B r (strum (u r) a))| ≤
      budget_total ι C R δ E (∫ r in s..t, (Z r)^2) := by
  unfold budget_total
  rcases eq_or_ne s t with rfl | hst
  · rw [intervalIntegral.integral_same, abs_zero]
    positivity
  have f r hr := h.frame hr (uniqueDiffOn_uIcc hst) (hi r hr) (hv r hr)
  rw [← intervalIntegral.integral_const_mul]
  refine correction' (continuousOn_const.mul (h.cont.pow _))
    (g := fun r => ∑ part : Part ι, mix a (wave (slice L r) (B r) (u r)) part) ?_
    (fun r hr => (f r hr).total a) ?_
  · exact fun r hr => HasDerivWithinAt.fun_sum fun v _ => mix_deriv
      (wave_deriv ordConnected_uIcc hr h.data h.smooth hb (f r hr)) a v
  · intro r hr
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun v _ =>
      (f r hr).quiet a v)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_abs_self _

lemma ring_song {W : ℝ → Field} {Z : ℝ → ℝ} {M δ' : ℝ}
    (h : RingPair I L u W Z C δ M) (hle : δ ≤ δ') :
    Song I L u W (fun t => (Fintype.card ι + |C|) * Z t) C δ' C := by
  refine ⟨h.data, h.smooth, fun t ht => (slender_ring (h.slice _ ht)).mono hle,
    fun x hx => (h.dt x hx).trans hle, continuousOn_const.mul h.cost, ?_, ?_⟩
  · intro t ht
    exact (le_abs_self _).trans ((le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (h.lower _ ht)))
  · intro t ht a
    have ht0 : 0 ≤ Z t := zero_le_one.trans (h.lower _ ht)
    refine (HScale.bd_pi_sum (h.weighted t ht a)).mono ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg C)) ht0

lemma flat_song (ι : Type) [Fintype ι] :
    ∃ F : ℝ, 1 ≤ F ∧ ∀ {I J : Set ℝ} {L : LinearEq ι} {u δ E}, Thin I L δ →
      PairData I u E → J ⊆ I →
      Song J L u (fun _ => 1) (fun _ => E) 1 (F * δ) E := by
  obtain ⟨F, hF, g⟩ := slender_flat ι
  refine ⟨F, hF, ?_⟩
  intro I J L u δ E h hu hJ
  refine ⟨⟨hu.cont.mono hJ, fun t ht i k => (hu.dt _ (hJ ht) i k).mono hJ,
    fun t ht => hu.bound _ (hJ ht)⟩,
    fun x hx => h.smooth _ (hJ hx), fun t ht => g (h.bd _ (hJ ht)), ?_,
    continuousOn_const, fun _ _ => le_rfl, ?_⟩
  · intro x hx
    rw [Pi.one_apply, one_mul]
    exact (h.dt _ (hJ hx)).trans (le_mul_of_one_le_left (h.bd _ (hJ hx)).nonneg hF)
  · intro t ht a
    rw [show half 1 = 1 by ext; simp [half], gain_one]
    simpa using (Y.op_jet_all 1 a).bd (hu.bound _ (hJ ht))

end Time

section Log

/-! ## Logarithmic tone cost -/

variable {ι : Type} [Fintype ι]

/-- The additional high cost estimate for each slice;
the final bound can afford linear growth in N. -/
structure Tape (p : Slice ι) (w : Field) (N : ℕ) (δ : ℝ) : Prop where
  weight : T.Bd 5 (fcr w) (2^N)
  principal : Bd 5 p (2^N*δ)

lemma tone_rate : ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℕ) {q D}, Plain q →
    CBdD 1 (fcr q) D → T.Bd 5 (fcr q) (2^(N+N)*D) → Tone q (A*(N+1)*D) := by
  obtain ⟨B, hB, g⟩ := bd_comm_mulD_lip 3 5 (by norm_num)
  refine ⟨2*B, by positivity, ?_⟩
  intro N q D hq hl hd
  refine ⟨hq.coeff.imp (fun _ h => h.op_zero), ?_⟩
  intro a u L U hL ha hu
  refine (g (N+N) hL ha hl hd hu).mono (le_of_eq ?_)
  rw [mul_div_cancel_left₀ _ (by positivity), Nat.cast_add]
  ring

lemma tape_rate (ι : Type) [Fintype ι] (C : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℕ) {p : Slice ι} {w δ}, Slender p w C δ → Tape p w N δ →
      Tone w (A * (N+1)) ∧ ∀ d, Tone (w * mainCoeff p d) (A * (N+1)*δ) := by
  obtain ⟨B, hB, tone⟩ := tone_rate
  obtain ⟨M, hM, prod⟩ := bd_mulD 3 5 5 5 le_rfl le_rfl (by norm_num) (by norm_num)
  let D := 1 + |C| + M
  refine ⟨B*D, by unfold D; positivity, ?_⟩
  intro N p w δ h f
  have hD : 1+C ≤ D := by unfold D; linarith only [le_abs_self C, hM]
  have g := h.weight
  rw [mul_right_comm B D]
  have leD : C ≤ D := by linarith only [hD]
  have hδ := h.nonneg
  constructor
  · refine tone _ g.toPlain ((g.coeff_one g.upper g.grad).mono leD) (f.weight.mono ?_)
    exact le_trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right N N))
      (le_mul_of_one_le_right (by positivity) (by linarith only [g.nonneg, hD]))
  · intro d
    rw [mul_assoc _ D]
    have ht := h.top d
    have hq := g.mul ht.toRegular
    refine tone _ hq.toPlain (hq.coeff_one ?_ ?_) ?_
    · exact fun x => (weight_mul g ht x).trans (mul_le_mul_of_nonneg_right leD hδ)
    · exact fun i x => (weight_mul_pd g ht i x).trans (mul_le_mul_of_nonneg_right hD hδ)
    · rw [g.coeff_mul ht.toPlain]
      refine (prod f.weight (main_high f.principal d)).mono ?_
      calc
        _ ≤ D * 2 ^ N * (2 ^ N * δ) := by gcongr; unfold D; linarith only [abs_nonneg C]
        _ = _ := by rw [pow_add]; ring

variable {q : Field} {R : ℝ}

lemma Smooths.mono {B : Stereo ι} {R' : ℝ} (h : Smooths B q R) (hle : R ≤ R') :
    Smooths B q R' :=
  fun _ hx => (h hx).mono (mul_le_mul_of_nonneg_right hle hx.ok.bd.nonneg)

/-- Per-slice high norm estimate, plus an operator responding to
the tone-test: pay for all the required slice
bounds on the observable. -/
lemma pricing (ι : Type) [Fintype ι] (C : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {p : Slice ι} {w N δ}, Slender p w C δ → Tape p w N δ →
      ∀ {b : Stereo ι} {V R}, Box b V → 0 ≤ R → Responds b R →
        Instrument p w b (V + (R + R * (A * (N+1)))) δ := by
  obtain ⟨A, hA, f⟩ := tape_rate ι C
  refine ⟨A, hA, ?_⟩
  intro p w N δ h hp b V R hb hR r
  obtain ⟨gw, gp⟩ := f _ h hp
  have hV := hb.works.nonneg
  have cut := le_add_of_nonneg_left (a := R + R * (A * (N+1))) hV
  have aux := (le_add_of_nonneg_left hR).trans cut
  refine ⟨⟨⟨hb.works.mono ?_, hb.full, hb.self⟩, ?_, (r.gain gw).mono aux⟩, ?_⟩
  · exact le_add_of_nonneg_right (by positivity)
  · intro i x hx
    exact (r.step i hx).mono (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (by positivity)).trans cut) hx.ok.bd.nonneg)
  · intro d
    refine (r.gain (gp d)).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right aux h.nonneg

end Log

section Extraction

/-! ## Uniform estimates -/

variable {ι : Type} [Fintype ι] {P : Plan 3} {τ : Clock}
  {A D : ℋ ℝ} {n r : ℕ∞} {B : ℋ (ℝ → MatrixSym ι)}

lemma uniform_works (hb : P.TS τ n 0 A B) :
    ∃ V : ℋ ℝ, P.g.Dom V A ∧ Ev (∀ t ∈ τ.dom, Works (test (B t)) V) := by
  obtain ⟨V, hV, e⟩ := hb.opM_bound (1/2) 0
  refine ⟨V, hV, ?_⟩
  simp only [sub_zero] at e
  evt [e] with e
  intro t ht
  simpa [test] using (op_of_torR _ _).comp ((e t ht).comp (op_to_torR _ _))

lemma ev_box {b : ℋ (MatrixSym ι)} (hb : P.S 0 A b)
    {V : ℋ ℝ} (hw : Ev (Works (test b) V)) (hh : Ev (∀ z, (b z).conjTranspose = b z)) :
    Ev (Box (test b) V) := by
  have hf : Ev (∀ x, Full x → Full (test b x)) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have h := hb.opM_has (1/2) (hx.mono fun h => (op_to_torR _ 1).has h)
    simp only [sub_zero] at h
    exact h.mono fun h => (op_of_torR _ _).has h
  have hs : Ev (∀ x y, OK x → OK y → rpair (test b x) y = rpair x (test b y)) := by
    refine Ev.forall_iff.mpr fun x => Ev.forall_iff.mpr fun y =>
      Ev.imp_iff.mpr fun hx => Ev.imp_iff.mpr fun hy => ?_
    have e := hb.opM_pair (1/2) (hy.mono fun h => (op_to_torR _ 0).has h)
      (hx.mono fun h => (op_to_torR _ 0).has h) (by norm_num)
    evt [hx, hy, hh, e, hw] with hx hy hh e hw
    rw [funext hh, show (1:ℝ)-1/2 = 1/2 by norm_num] at e
    rw [rpair_eq (hw.has hx) hy (by norm_num), rpair_eq hx (hw.has hy) (by norm_num)]
    exact congrArg Complex.re e.symm
  evt [hw, hf, hs] with hw hf hs
  exact ⟨hw, hf, hs⟩

lemma ts_dt (hb : P.TS τ n 0 A B) (hn : 1 ≤ n) (hc : τ.cost ≤ 0) :
    P.TS τ 0 0 (A*τ.scale) (dt B) :=
  (hb.dt (q' := 0) (by simpa using hn)).order (by simpa using hc)

variable {s t : ℋ ℝ}

abbrev applyTest (b : ℝ → MatrixSym ι) (r : ℝ) := test (b r)

lemma moves (hb : P.TS τ n 0 A B) (hn : 1 ≤ n) (hc : τ.cost ≤ 0)
    (hi : Ev (uIcc s t ⊆ τ.dom)) :
    Ev (MovesTest (uIcc s t) (applyTest B) (applyTest (dt B))) := by
  unfold MovesTest
  refine Ev.forall_iff.mpr fun x => Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hx => ?_
  have p := hx.mono fun h => h.pos
  have q := hx.mono fun h => h.vel
  have d := hb.opM_der hn (1/2) hi (Ev.all ordConnected_uIcc)
    (hx.mono fun h => h.der) p q
  evt [d, hb.opM_contOn (1/2) hi p, (ts_dt hb hn hc).opM_contOn (1/2) hi p,
    hb.opM_contOn (1/2) hi q] with d hp hv hv'
  simp only [sub_zero] at hp hv hv'
  exact ⟨d, hp, fun x hx => (hv x hx).add (hv' x hx)⟩

variable {L : ℋ (LinearEq ι)} {u : ℋ (ℝ → State ι)} {w : ℋ (ℝ → Field)}
  {z : ℋ (ℝ → ℝ)} {C : ℝ} {δ E : ℋ ℝ} {N : ℋ ℕ}

/-- Uniform estimate for the integrated pairing. High norms at
price N, `Song` for the low norms and qualitative regularity. -/
lemma heard
    (hb : P.TStrong τ D n r 0 A B) (hi : Ev (uIcc s t ⊆ τ.dom))
    (hh : Ev (∀ x ∈ uIcc s t, ∀ y, (B x y).conjTranspose = B x y))
    (hc : τ.cost ≤ 0) (hn : 1 ≤ n) (hr : 10 ≤ r)
    (h : Ev (Song (uIcc s t) L u w z C δ E))
    (ht : Ev (∀ x ∈ uIcc s t, Tape (slice L x) (w x) N δ)) (a : Fin 4) :
    P.g.Dom
      (∫ x in s..t, rpair (L.gen .raw x (u x)).2 (test (B x) (strum (u x) a)))
      ((E^2 + |∫ x in s..t, z x ^ 2|) * δ * ceiling A D * (1+|τ.scale|) * (N+1)) := by
  obtain ⟨R, hR, eR⟩ := uniform_response hb hr
  obtain ⟨V, hV, eV⟩ := uniform_works hb.ts
  obtain ⟨W, hW, eW⟩ := uniform_works (ts_dt hb.ts hn hc)
  have box : Ev (∀ x ∈ uIcc s t, Box (test (B x)) (V+W)) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have hx' : Ev (x ∈ τ.dom) := by evt [hi, hx] with hi hx; exact hi hx
    apply ev_box (hb.ts.eval x hx')
    · evt [hx', eV, eW] with hx eV eW
      exact (eV x hx).mono (le_add_of_nonneg_right (eW x hx).nonneg)
    · evt [hh, hx] with hh hx; exact hh x hx
  obtain ⟨F, hF, price⟩ := pricing ι C
  let K : ℋ ℝ := V+W + (R + R * (F * (N+1)))
  have hK : P.g.Dom K (ceiling A D * (1+|τ.scale|) * (N+1)) := by
    unfold K
    have hn : Ev (0 ≤ (N:ℝ)) := Ev.all (by intro; positivity)
    have c := ceiling_dom P A D 0 (by decide)
    dominance only [hR, hV, hW, hn, c]
  have bound : Ev (|∫ x in s..t, rpair (L.gen .raw x (u x)).2 (test (B x) (strum (u x) a))| ≤
      budget_total ι C K δ E (∫ x in s..t, (z x)^2)) := by
    evt [h, ht, hi, eR, eV, eW, box, moves hb.ts hn hc hi] with h ht hi eR eV eW box moves
    apply h.bound moves
    · exact fun x hx => price (h.thin x hx) (ht x hx) (box x hx) eR.1 (eR.2 x (hi hx))
    · intro x hx
      exact (eW x (hi hx)).mono ((le_add_of_nonneg_left (eV x (hi hx)).nonneg).trans
        (le_add_of_nonneg_right (by have := eR.1; positivity)))
  unfold budget_total fee at bound
  dominance only [bound, hK]

end Extraction

lemma rounds {K : Scale} {X : ℋ ℝ} (h : K.Modt X) :
    ∃ N : ℋ ℕ, K.Bd 0 (fun [Cur] => (N:ℝ)) ∧ Ev (X ≤ 2^N) := by
  obtain ⟨b, hb⟩ := h
  let c := b+1
  let L : ℋ ℝ := c * Real.log K.val / Real.log 2
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨⌈L⌉₊, ?_, ?_⟩
  · refine Scale.Bd.ceil (x := L) ?_ le_rfl
    unfold L
    dominance only [K.log_mag]
  · evt [hb c (lt_add_one b)] with h
    refine (Real.le_norm_self _).trans (h.trans ?_)
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos K.pos _) (by positivity)).mp
    rw [Real.log_rpow K.pos, Real.log_pow]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil L)

end Clash

-- end internal

/-! ## Main results -/

public section

open Clash -- internal

variable {ι : Type} [Fintype ι]

/-- Small perturbation source with loss one. -/
theorem thin_small (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 < C ∧
    ∀ {I : Set ℝ} {L : LinearEq ι} {δ M : ℝ}, Thin I L δ →
    ∀ {x : State ι}, (Y ι).Bd 1 x M → ∀ t ∈ I,
      (H 3 ι).Bd (-1) (L.gen .raw t x).2 (C * δ * M) := /-impl-/ by
  obtain ⟨A, hA, g⟩ := Clash.slender_small ι 1
  obtain ⟨E, hE, f⟩ := Clash.slender_flat ι
  refine ⟨A * E, mul_pos hA (zero_lt_one.trans_le hE), ?_⟩
  intro I L δ M h x hx t ht
  rw [mul_assoc A E, show (-1:ℝ) = 1 - 2 by norm_num]
  exact g (f (h.bd t ht)) (.inl rfl) hx

/-- Thin perturbation test. The real pairing against `B∂u` is
controlled even though the source contains second derivatives.
No continuity in time of the lower perturbation required (if the
pairing integral fails to exist the estimate is void). -/
theorem thin_pair
    {I : ℋ (Set ℝ)} {L : ℋ (LinearEq ι)} {δ M : ℋ ℝ} {u : ℋ (ℝ → State ι)}
    (hL : Ev (Thin I L δ)) (hu : Ev (PairData I u M))
    {P : Plan 3} {T : Clock} {D A : ℋ ℝ} {n r : ℕ∞}
    {B : ℋ (ℝ → Symb 3 (EndMat ι))}
    (hc : T.cost ≤ 0) (hn : 1 ≤ n) (hr : 10 ≤ r)
    (hb : P.TStrong T D n r 0 A B) (ht : Ev (I ⊆ T.dom))
    (hh : Ev (∀ w ∈ I, ∀ z, Matrix.conjTranspose (B w z) = B w z))
    {s t : ℋ ℝ} (h : Ev (uIcc s t ⊆ I)) (a : Fin 4) :
    P.g.Dom
      (∫ w in s..t, rpair (L.gen .raw w (u w)).2
        (opM (1/2) (B w) ((u w).jet (some a))))
      ((1 + |t-s|) * δ * M^2 * A * (1 + |D|)^10 * (1 + |T.scale|)) := /-impl-/ by
  obtain ⟨F, hF, flat⟩ := flat_song ι
  have song : Ev (Song (uIcc s t) L u (fun _ => 1) (fun _ => M) 1 (F*δ) M) := by
    evt [h, hL, hu] with h hL hu
    exact flat hL hu h
  have tape : Ev (∀ x ∈ uIcc s t, Tape (slice L x) 1 0 (F*δ)) := by
    evt [hL, h] with hL h
    intro x hx
    have g := hL.bd x (h hx)
    constructor
    · change (tor 3).Bd _ (fc fun _ => ((1:ℝ):ℂ)) _
      rw [fc_const]
      simpa using bd_single (d := 3) 5 0 1
    · simpa using g.mono (le_mul_of_one_le_left g.nonneg hF)
  refine (heard hb ?hi ?hh hc hn hr song tape a).trans ?cost
  case hi => evt [h, ht] with h ht; exact h.trans ht
  case hh => evt [h, hh] with h hh; exact fun x hx => hh x (h hx)
  simp only [intervalIntegral.integral_const, smul_eq_mul, ceiling, Nat.cast_zero]
  dominance only

/-- Perturbation source costs δ times one derivative (compared
to a lower order forcing). -/
theorem ring_small (ι : Type) [Fintype ι] (C : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {p : X 3 → Coeff ι} {w δ M}, RingCost p w C δ M →
      ∀ {s : ℝ}, s = 1 ∨ s = 2 →
        ∀ {x : State ι} {B}, (Y ι).Bd s x B →
          (H 3 ι).Bd (s - 2) (Mode.raw.acc p x) (A * δ * B) := /-impl-/ by
  obtain ⟨A, hA, g⟩ := Clash.slender_small ι C
  refine ⟨A, hA, ?_⟩
  intro p w δ M h
  exact g (Clash.slender_ring h)

/-- Integrated source pairing against a Weyl observable, with Morawetz weight. -/
theorem ring_pair
    {s t : ℋ ℝ} {L : ℋ (LinearEq ι)} {u : ℋ (ℝ → State ι)}
    {w : ℋ (ℝ → X 3 → ℝ)} {z : ℋ (ℝ → ℝ)} {C : ℝ} {δ M : ℋ ℝ}
    (h : Ev (RingPair (uIcc s t) L u w z C δ M))
    {K : Scale} (hp : ¬ K.Lo 0 δ) (hm : K.Modt M)
    (hz : K.Bd 0 (∫ r in s..t, z r ^ 2))
    {J : Set ℝ} (hJ : IsOpen J) (hi : Ev (uIcc s t ⊆ J))
    {B : ℋ (ℝ → Symb 3 (EndMat ι))}
    (hb : plan.TStrong (clock J (Ev.all hJ)) 1 1 10 0 1 B)
    (hh : Ev (∀ r ∈ J, ∀ y, Matrix.conjTranspose (B r y) = B r y)) (a : Fin 4) :
    ¬ K.Lo 0 (∫ r in s..t, rpair (L.gen .raw r (u r)).2
      (opM (1/2) (B r) ((u r).jet (some a)))) := /-impl-/ by
  have mod : K.Modt (M * K.val) := by dominance only [hm]
  obtain ⟨N, hN, eN⟩ := rounds mod
  let d : ℋ ℝ := |δ| + K.val⁻¹
  have song := h.mono fun g => ring_song (δ' := d) g
    ((le_abs_self δ).trans (le_add_of_nonneg_right (inv_nonneg.mpr K.pos.le)))
  have tape : Ev (∀ x ∈ uIcc s t, Tape (slice L x) (w x) N d) := by
    evt [h, eN] with h eN
    intro x hx
    have g := h.slice x hx
    constructor
    · exact g.w_bd.fcr.mono ((le_mul_of_one_le_right g.w_bd.nonneg K.one_lt.le).trans eN)
    · refine g.p_bd.mono (((le_div_iff₀ K.pos).mpr eN).trans ?_)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)
  have hh' : Ev (∀ r ∈ uIcc s t, ∀ y, (B r y).conjTranspose = B r y) := by
    evt [hh, hi] with hh hi; exact fun x hx => hh x (hi hx)
  have out := heard hb hi hh' le_rfl le_rfl le_rfl song tape a
  simp only [clock, test, strum, ceiling, mul_pow, intervalIntegral.integral_const_mul] at out
  unfold d at out
  change ordinary.Dom _ _ at out
  dominance! only [out, hp, hN, hz]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
