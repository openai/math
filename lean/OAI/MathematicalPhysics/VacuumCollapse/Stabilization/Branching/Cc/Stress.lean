module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cc.Kinematics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import Mathlib.Tactic.ScopedNS
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polarization
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cc

open scoped Names

open_stabilization_methods

/-!
# Crossing by stress conservation; soft formula and nonvanishing

This file proves the algebraic and choice claims of
Cc4 (`SymbolAPI`) modulo some general identities
of the pure equation, specified at `Core`:
shape, Bianchi, pullback, binary identities when
the frequencies are opposite or one is zero. These
inputs are discharged from `GeometryAPI` and `ReducedAPI`
at the end of this file.

## Crossing

Consider four or five leaves with frequencies forming
a crossing configuration. For Lorenz input amplitudes
we calculate the ordinary output with any one leaf
omitted. We show:

* The output is Lorenz.
* Pairing the output against the omitted input by
  the TT (DeWitt) pairing gives **the same number**
  no matter which leaf is omitted.

This second fact is crossing reciprocity; it will
also give gauge descent, since we can choose to
pair at any given input. Instead of proving this
via diffeomorphisms and action, we extract the
symmetry directly from the Bianchi identity.

Specifically, for real mask solutions we use the
lowered form of the Bianchi identity,

`2 ∑ⱼ ∂ⱼ (gᵢₖ eʲᵏ) = (∂ᵢ g) · e`,

where `e` is Einstein stress in dual density
variables. Suppose its coefficients vanish through
degree n-2 (we prove this by constraint propagation,
also from this identity). Taking mixed coefficient
at full degree n, the LHS vanishes by frequency
sum zero. On the right we have just a sum over
leaves: first derivative on the metric factor,
all remaining derivatives on `e`. This gives
a relation among the frequencies, whose coefficients
must be equal. These are exactly the DeWitt pairings,
with gauge terms dropping out.

Having proved reciprocity and constraint propagation
on real inputs, we extend to complex inputs by
multilinearity. We can then freely use the TT
interpretation as dot product on polarization pairs.

## Soft formula and gates

The crossed number is relevant directly for the
logic kernel, by adding a testing leaf at negative
output frequency. Thus we get helicity transfer
with an undetermined constant.

For writing, each triple-pole term uses the opposite
binary identity on a leaf amplitude and a triple output.
Crossing gives the same scalar across these terms.
This is the soft formula, `Core.write_formula`, with
the kinematic tensor `soft` from Kinematics. It gives
the precise soft output on any Lorenz inputs, also
on our desired TT inputs.

The resulting gate laws can be sent back through
the frame change intact (including the prescribed
coefficient scaling).

## Choices

We determine the constants to be nonzero by a forward
limit (for the write patterns) followed by a soft
limit (for logic approaching a write pattern).
In the forward limit we look at the crossed number via
one cubic sub-output, and normalize by the vanishing
denominator. At the limit there is an inner pair with
opposite frequencies and opposite helicities. It
produces a nonzero constant tensor of rank one, by
the collinear identity. This interacts with the third
wave, giving a nonzero multiple of that wave, by the
constant-input binary identity. Pairing with the
fourth gives a nonzero number. This and the soft
limit allow us to make choices among the kinematic
configurations with the desired nonvanishing.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Cc

open Finset Filter Branching.EAlg SmoothBranching.EAlg EAlg.Reduced SmoothBranching.WJ
open scoped Topology ContDiff Matrix
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "η" => eta 4
local notation "G" => Ten ℝ
local notation "X" => V 4

variable {α : Type}

/-! ## Conservation at mixed coefficients -/

structure Conservation [Fintype α] (k : α → X) (g e : Masks α → X → G) : Prop where
  gm : Mode k g
  em : Mode k e
  base : g 0 0 = body mink
  law : ∀ᶠ t in 𝓝 0, dvg (j1 (g t) 0) (j1 (e t) 0) = 0

namespace Conservation
open SmoothBranching.Extensions

def flux (j : Ix) : G →L[ℝ] G →L[ℝ] X :=
  (matCL 4 4).toContinuousLinearMap.bilinearComp mat (matCL _ _ (q j))

theorem flux_eq (j g e) : flux j g e = mat g *ᵥ q j *ᵥ e := rfl

theorem flux_apply (j g e i) :
    flux j g e i = ∑ b, dualMat e j b * g (ix i b) := by
  rw [flux_eq, Matrix.mulVec, dotProduct]
  simp only [q_mulVec, mat_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem flux_pd {g e : X → G} {x} (hg : DifferentiableAt ℝ g x)
    (he : DifferentiableAt ℝ e x) (j) :
    pd j (fun y => flux j (g y) (e y)) x =
      flux j (g x) (pd j e x) + flux j (pd j g x) (e x) := by
  have hf : DifferentiableAt ℝ (fun y => flux j (g y)) x :=
    (flux j).differentiableAt.comp x hg
  rw [pd_clm_apply hf he, pd_clm_comp _ hg, add_comm]

theorem balance {g e : X → G} {x} (hg : DifferentiableAt ℝ g x)
    (he : DifferentiableAt ℝ e x) (hd : (mat (g x)).det ≠ 0)
    (h : dvg (j1 g x) (j1 e x) = 0) (i) :
    (2 : ℝ) • ((∑ j, pd j (fun y => flux j (g y) (e y)) x) i) =
      dotProductB (pd i g x) (e x) := by
  have hm := lower_dvg (g := j1 g x) hd (j1 e x) i
  rw [h, Matrix.mulVec_zero, Pi.zero_apply] at hm
  rw [smul_eq_mul, mul_comm, dotProductB_apply, dotProduct_comm, ← eq_div_iff two_ne_zero]
  simp only [flux_pd hg he, Finset.sum_apply, Pi.add_apply, flux_apply, ← sum_add_distrib]
  exact sub_eq_zero.mp hm.symm

variable [Fintype α] {k : α → X} {g e : Masks α → X → G}

theorem fm (h : Conservation k g e) (j) :
    Mode k (fun t x => flux j (g t x) (e t x)) :=
  (h.gm.pair h.em).map (f := fun z => flux j z.1 z.2)
    (((flux j).contDiff.contDiffAt.comp _ contDiffAt_fst).clm_apply contDiffAt_snd)

theorem pd_base (h : Conservation k g e) (i) : pd i (g 0) 0 = 0 := by
  rw [show g 0 = fun _ => g 0 0 from funext h.gm.zero]
  simp [pd]

variable [DecidableEq α]

theorem mx_balance (h : Conservation k g e) (S) (i) :
    (2 : ℝ) • ((∑ j, freq k S j • mx (fun t => flux j (g t 0) (e t 0)) S) i) =
      mx (fun t => dotProductB (pd i (g t) 0) (e t 0)) S := by
  let f j t := pd j (fun y => flux j (g t y) (e t y)) 0
  have he : (fun t => (2 : ℝ) • ((∑ j, f j t) i)) =ᶠ[𝓝 0]
      fun t => dotProductB (pd i (g t) 0) (e t 0) := by
    have hc : ContinuousAt (fun t => (mat (g t 0)).det) 0 :=
      (mat.continuous.continuousAt.comp h.gm.reg.continuousAt).matrix_det
    filter_upwards [h.gm.smooth 1, h.em.smooth 1,
      hc.eventually_ne (by rw [h.base]; exact mink_good.det_ne), h.law]
      with t hg he hd hb
    exact balance (hg.differentiableAt (by simp)) (he.differentiableAt (by simp)) hd hb i
  have hf (j) : Cc.Reg (f j) := ((h.fm j).deriv j).reg
  have hs : Cc.Reg (fun t => ∑ j, f j t) := ContDiffAt.sum fun j _ => hf j
  rw [← mx_congr he, mx_csmul, mx_apply hs, mx_sum (fun j _ => hf j)]
  simp only [f, (h.fm _).mx_pd]

/-- If stress vanishes on strict subsets then the contracted
derivative of stress has zero coefficient. -/
theorem contracted (h : Conservation k g e) {S}
    (hz : ∀ A, A ⊂ S → mx (fun t => e t 0) A = 0) :
    (symGauge (freq k S))ᵀ *ᵥ mx (fun t => e t 0) S = 0 := by
  let v := mx (fun t => e t 0) S
  have he : (2 : ℝ) • ∑ j, freq k S j • (mat (body mink) *ᵥ q j *ᵥ v) = 0 := by
    funext i
    have hb := h.mx_balance S i
    simp only [mx_bilinear_top _ h.gm.reg h.em.reg hz,
      mx_bilinear_top _ (h.gm.deriv i).reg h.em.reg hz, h.base, h.pd_base, map_zero,
      zero_apply] at hb
    simp only [flux_eq] at hb
    exact hb
  have hs (j) : freq k S j • (mat (body mink) *ᵥ q j *ᵥ v) =
      mat (body mink) *ᵥ (freq k S j • q j) *ᵥ v := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
  simp only [hs, ← Matrix.mulVec_sum, ← Matrix.sum_mulVec, sum_q] at he
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_inv_smul₀ two_ne_zero] at he
  exact (mulVec_injective_iff_det_ne.mpr mink_good.det_ne)
    (he.trans (Matrix.mulVec_zero _).symm)

/-- At frequency zero we instead get the crossing relation.
Only need vanishing through two below full size. -/
theorem reciprocity (h : Conservation k g e) (ht : freq k univ = 0)
    (hz : ∀ A, A.card < Fintype.card α - 1 → mx (fun t => e t 0) A = 0) :
    ∑ a, (mx (fun t => g t 0) {a} ⬝ᵥ mx (fun t => e t 0) (univ \ {a})) • k a = 0 := by
  funext i
  have hb := (h.mx_balance univ i).symm
  simp only [ht, Pi.zero_apply, zero_smul, sum_const_zero, smul_zero] at hb
  change mx (fun t => dotProductB.flip (e t 0) (pd i (g t) 0)) univ = 0 at hb
  rw [mx_bilinear_one _ h.em.reg (h.gm.deriv i).reg _ (h.pd_base i)] at hb
  · rw [Pi.zero_apply, ← hb, Finset.sum_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, h.gm.mx_pd, freq_single, map_smul, ContinuousLinearMap.flip_apply,
      dotProductB_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  · exact fun A _ hA => hz A (by rw [card_univ] at hA; omega)

end Conservation

/-! ## Constraint and stress -/

/-- Constraint for the pure equation. -/
def constraint (u : X → G) (x : X) := C (0, j1 u x)

/-- Physical metric (for σ = 0). -/
def metric (u : X → G) (x : X) := phys 0 (u x)

/-- Stress via the identity expressing it through
reduced residual and constraint. -/
def stress (u : X → G) (x : X) :=
  normE (u x) *ᵥ R u x - B (0, u x) (j1 (constraint u) x)

def PureBianchi : Prop :=
  ∀ u : X → G, Good (u 0) → ContDiffAt ℝ 3 u 0 →
    dvg (j1 (metric u) 0) (j1 (stress u) 0) = 0

section

variable {v : G}

theorem pure_const (h : Good v) : C (0, v, 0) = 0 := by
  rw [C_sum h]
  change ∑ i, sC v (Pi.single i 1) *ᵥ 0 +
    (PDE.Ein.gaugeBase (PDE.Ein.target 0) (mat (body v)) - 0) = 0
  simp [PDE.Ein.gaugeBase_target]

theorem pure_deriv (h : Good v) (ζ k) :
    fderiv ℝ C (0, v, 0) (0, expJet1 ζ k) = sC v ζ *ᵥ k := by
  have hc : fderiv ℝ C (0, v, 0) (0, k, 0) = 0 := by
    have hd : ContDiffAt ℝ 1 C (0, v, 0) := C_cd contDiffAt_id h
    have l := Varies.line v k
    refine (((Varies.const 0).prodMk (l.prodMk (Varies.const 0))).map
      (hd.differentiableAt one_ne_zero)).unique ((Varies.const 0).congr ?_)
    filter_upwards [l.tendsto.eventually (isOpen_good.eventually_mem h)]
      using fun _ hv => (pure_const hv).symm
  rw [show ((0, expJet1 ζ k) : Param × Jet1 G) =
      (0, k, 0) + (0, 0, fun i => ζ i • k) by simp [expJet1],
    map_add, hc, C_symbol h, zero_add]

theorem pure_B (ζ k) :
    B (0, v) (expJet1 ζ k) =
      -(dewitt (body v) *ᵥ symGauge ζ *ᵥ k) := by
  have he : (2 : ℝ) • ten (PDE.Ein.symGrad (fun i => ζ i • k)) = symGauge ζ *ᵥ k := by
    apply ten_ext
    intro i j
    simp [ten_ix, PDE.Ein.symGrad, symmMat_apply, symGauge_ix]
    ring
  rw [B_apply]
  change Bfun (PDE.Ein.target 0) (body v) (k, fun i => ζ i • k) = _
  rw [Bfun, PDE.Ein.feed_target, sub_zero, neg_smul, ← Matrix.mulVec_smul, he]

end

/-! ## Mask solutions -/

section

variable [Fintype α] {k : α → X} {Y Z : Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem Mode.sub {f g : Masks α → X → Y} (hf : Mode k f) (hg : Mode k g) :
    Mode k (fun t x => f t x - g t x) :=
  (hf.pair hg).map (contDiffAt_fst.sub contDiffAt_snd)

theorem Mode.apply {f : Masks α → X → Y →L[ℝ] Z} {g : Masks α → X → Y}
    (hf : Mode k f) (hg : Mode k g) :
    Mode k (fun t x => f t x (g t x)) :=
  (hf.pair hg).map (contDiffAt_fst.clm_apply contDiffAt_snd)

end

variable [Fintype α] [DecidableEq α]

structure Batch (k : α → X) (m : ℕ) (h : α → G) (u : Masks α → X → G) : Prop
    extends Solves Reduced.form mink k m h u where
  reson : Resonance η k m
  lor (a) : sC mink (k a) *ᵥ h a = 0

namespace Batch

variable {k : α → X} {m : ℕ} {h : α → G} {u : Masks α → X → G} (b : Batch k m h u)
include b

theorem good : Good (u 0 0) := b.base.symm ▸ mink_good

theorem mode_g : Mode k (fun t => metric (u t)) :=
  b.mode.map (FrameUse.phys_reg _ _)

theorem mode_r : Mode k (fun t => R (u t)) :=
  b.mode.two.map (f := fun z => Reduced.form.resid (0, z))
    (form_resid_cd (contDiffAt_const.prodMk contDiffAt_id) b.good)

theorem mode_c : Mode k (fun t => constraint (u t)) :=
  b.mode.one.map (f := fun z => C (0, z))
    (C_cd (contDiffAt_const.prodMk contDiffAt_id) b.good)

theorem mode_N : Mode k (fun t x => matCL _ _ (normE (u t x))) :=
  b.mode.map (f := fun z => matCL _ _ (normE z))
    ((matCL _ _).contDiff.contDiffAt.comp _ (normE_cd contDiffAt_id b.good))

theorem mode_B : Mode k (fun t x => B (0, u t x)) :=
  b.mode.map (f := fun z => B (0, z))
    (B_cd (contDiffAt_const.prodMk contDiffAt_id) b.good)

theorem mode_e : Mode k (fun t => stress (u t)) :=
  (b.mode_N.apply b.mode_r).sub (b.mode_B.apply b.mode_c.one)

theorem conserve (hb : PureBianchi) :
    Conservation k (fun t => metric (u t)) (fun t => stress (u t)) where
  gm := b.mode_g
  em := b.mode_e
  base := by rw [metric, b.base, mink_phys]
  law := by
    filter_upwards [b.mode.smooth 3,
      b.mode.reg.continuousAt.eventually (isOpen_good.eventually_mem b.good)]
      with t ht hg
    exact hb _ hg ht

theorem metric_leaf (a) :
    mx (fun t => metric (u t) 0) {a} = lift mink *ᵥ h a := by
  unfold metric
  rw [mx_singleton_comp a b.mode.reg (FrameUse.phys_reg _ _),
    phys_deriv, b.base, b.leaf, mink_theta, Real.exp_zero, one_smul]

/-- Coefficients of residual, constraint and stress. -/
def rc (u : Masks α → X → G) := mx (fun t => R (u t) 0)
def con (u : Masks α → X → G) := mx (fun t => constraint (u t) 0)
def ec (u : Masks α → X → G) := mx (fun t => stress (u t) 0)

theorem rc_zero (S) (hc : S.card < m) : rc u S = 0 := b.zero S hc

theorem base_j1 : j1 (u 0) 0 = (mink, 0) := by
  rw [← b.base]
  exact congrArg Prod.fst b.mode.base_j2

theorem con_empty : con u ∅ = 0 := by
  rw [con, mx_empty, constraint, b.base_j1, pure_const mink_good]

theorem con_leaf (a) : con u {a} = 0 := by
  let z := fun t => ((0 : Param), j1 (u t) 0)
  have hz : Cc.Reg z := contDiffAt_const.prodMk b.mode.one.reg
  have hC : ContDiffAt ℝ ∞ C (z 0) := C_cd contDiffAt_id b.good
  change mx (fun t => C (z t)) {a} = 0
  rw [mx_singleton_comp a hz hC]
  unfold z
  rw [mx_pair contDiffAt_const b.mode.one.reg, mx_const _ (singleton_nonempty _),
    b.mode.mx_j1, freq_single, b.leaf, b.base_j1, pure_deriv mink_good, b.lor]

omit b in
theorem vol : dvol (body mink) = 1 := by
  simp [dvol, mink_mat, eta, Matrix.det_diagonal]
local notation "g★" => body mink

theorem ec_eq {S : Finset α} (hc : S.card ≤ m)
    (hz : ∀ A, A ⊂ S → con u A = 0) :
    ec u S = dewitt g★ *ᵥ
      ((lift mink *ᵥ rc u S) + (symGauge (freq k S) *ᵥ con u S)) := by
  have hr (A) (ha : A ⊂ S) : rc u A = 0 :=
    b.rc_zero _ ((card_lt_card ha).trans_le hc)
  have hj (A) (ha : A ⊂ S) : mx (fun t => j1 (constraint (u t)) 0) A = 0 := by
    rw [b.mode_c.mx_j1, ← con, hz A ha]
    simp [expJet1]
    rfl
  change mx (fun t => matCL _ _ (normE (u t 0)) (R (u t) 0) -
    B (0, u t 0) (j1 (constraint (u t)) 0)) S = _
  rw [mx_sub (b.mode_N.apply b.mode_r).reg (b.mode_B.apply b.mode_c.one).reg,
    mx_clm_top b.mode_N.reg b.mode_r.reg hr,
    mx_clm_top b.mode_B.reg b.mode_c.one.reg hj,
    b.mode_c.mx_j1, b.base, pure_B, sub_neg_eq_add, Matrix.mulVec_add]
  rw [normE, mink_den, one_smul, Matrix.mulVec_mulVec (rc u S)]
  rfl

/-- Principal Bianchi relation at a subset, provided all lower
coefficients solve residual and constraint. -/
theorem principal (hb : PureBianchi) {S : Finset α} (hc : S.card ≤ m)
    (hz : ∀ A, A ⊂ S → con u A = 0)
    (he : ∀ A, A ⊂ S → ec u A = 0) :
    (sC mink (freq k S) *ᵥ rc u S) + charDen η k S • con u S = 0 := by
  have hf : (symGauge (freq k S))ᵀ *ᵥ ec u S = 0 :=
    (b.conserve hb).contracted he
  rw [b.ec_eq hc hz, Matrix.mulVec_mulVec, transpose_symGauge_dewitt,
    vol, one_smul, mink_mat, inv_eta, ← Matrix.mulVec_mulVec] at hf
  have hi := mulVec_injective_iff_det_ne.mpr (lorentz_eta 4).det_ne
  replace hf := hi (hf.trans (Matrix.mulVec_zero _).symm)
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    lorenz_symGauge mink_good.det_ne, mink_quad, Matrix.smul_mulVec, Matrix.one_mulVec] at hf
  exact hf

theorem below (hb : PureBianchi) {S : Finset α} (hc : S.card < m) :
    con u S = 0 ∧ ec u S = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hz : ∀ A, A ⊂ S → con u A = 0 :=
      fun A ha => (ih A ha ((card_lt_card ha).trans hc)).1
    have h₁ : con u S = 0 := by
      by_cases h₂ : 2 ≤ S.card
      · have hm := b.principal hb hc.le hz (fun A ha => (ih A ha ((card_lt_card ha).trans hc)).2)
        rw [b.rc_zero _ hc, Matrix.mulVec_zero, zero_add] at hm
        exact (smul_eq_zero.mp hm).resolve_left (b.reson.off _ h₂ hc)
      rcases S.eq_empty_or_nonempty with rfl | hs
      · exact b.con_empty
      obtain ⟨a, rfl⟩ := card_eq_one.mp (show S.card = 1 by have := hs.card_pos; omega)
      exact b.con_leaf a
    refine ⟨h₁, ?_⟩
    rw [b.ec_eq hc.le hz, h₁, b.rc_zero _ hc, Matrix.mulVec_zero, Matrix.mulVec_zero,
      add_zero, Matrix.mulVec_zero]

theorem root (hb : PureBianchi) {S : Finset α} (hc : S.card = m) :
    sC mink (freq k S) *ᵥ rc u S = 0 := by
  have hl (A) (ha : A ⊂ S) := b.below hb ((card_lt_card ha).trans_le hc.le)
  have hm := b.principal hb hc.le (fun A ha => (hl A ha).1) (fun A ha => (hl A ha).2)
  rwa [b.reson.root _ hc, zero_smul, add_zero] at hm

/-- Gauge contributions to the stress drop out when
paired against an opposite-frequency Lorenz leaf. -/
theorem pair (hb : PureBianchi) {S : Finset α} (hc : S.card = m)
    (a) (ha : freq k S = -k a) :
    (lift mink *ᵥ h a) ⬝ᵥ ec u S = h a ⬝ᵥ (tt mink *ᵥ rc u S) := by
  have hl (A) (hA : A ⊂ S) := (b.below hb ((card_lt_card hA).trans_le hc.le)).1
  have hL : lorenz g★ (-k a) *ᵥ lift mink *ᵥ h a = 0 := by
    rw [← neg_one_smul ℝ (k a), lorenz_smul, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec, ← sC, b.lor, smul_zero]
  have hz : (lift mink *ᵥ h a) ⬝ᵥ (dewitt g★ *ᵥ symGauge (-k a) *ᵥ con u S) = 0 := by
    rw [Matrix.mulVec_mulVec, dewitt_symGauge mink_good.det_ne, vol, one_smul,
      ← Matrix.mulVec_mulVec, dot_transpose_mulVec, hL, zero_dotProduct]
  rw [b.ec_eq hc.le hl, ha, Matrix.mulVec_add, dotProduct_add, hz, add_zero,
    tt, vol, inv_one, one_smul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    dot_transpose_mulVec, Matrix.mulVec_mulVec]

theorem cross (hb : PureBianchi) (hk : Crossing k)
    (hm : m = Fintype.card α - 1) (a a') :
    h a ⬝ᵥ (tt mink *ᵥ rc u (univ \ {a})) =
      h a' ⬝ᵥ (tt mink *ᵥ rc u (univ \ {a'})) := by
  subst m
  have he := (b.conserve hb).reciprocity hk.total (fun A hA => (b.below hb hA).2)
  have hc (i : α) : (univ \ {i}).card = Fintype.card α - 1 := by
    have := comp_card (mem_univ i)
    rw [card_univ] at this
    omega
  refine hk.unique (fun i => h i ⬝ᵥ (tt mink *ᵥ rc u (univ \ {i}))) ?_ a a'
  refine Eq.trans (sum_congr rfl (fun i _ => ?_)) he
  rw [b.metric_leaf, ← b.pair hb (hc i) i (hk.comp_freq i)]
  rfl

theorem output_real (hw : Shape Reduced.form mink) {S : Finset α} (hc : S.card = m) :
    output (tab mink) k (charDen η k) S (fun i => cc (h i)) = cc (rc u S) := by
  have ha : Reduced.form.a (0, mink) = η := mink_psym
  rw [← ha]
  exact b.toSolves.output_eq hw (ha.symm ▸ b.reson) hc

end Batch

theorem exists_batch {k : α → X} {m : ℕ} {h : α → G}
    (hw : Shape Reduced.form mink) (hr : Resonance η k m)
    (hl : ∀ a, sC mink (k a) *ᵥ h a = 0) :
    ∃ u, Batch k m h u := by
  obtain ⟨u, hu⟩ := exists_solves hw (k := k) (m := m) (by rwa [form_a, mink_psym]) h
  exact ⟨u, hu, hr, hl⟩

/-! ## Complex crossing -/

open Stab.Laser

local notation "Z" => Ten ℂ

section

theorem lor_iff {u ζ x} : Lorenz u ζ x ↔ lorOK u ζ x := Iff.rfl

theorem lor_scale {u ζ x} (hx : Lorenz u ζ x) (r : ℝ) :
    Lorenz u (r • ζ) x :=
  lor_iff.mpr ((lor_iff.mp hx).scale r)

theorem lor_neg {u ζ x} : Lorenz u (-ζ) x ↔ Lorenz u ζ x :=
  ⟨fun hx => by simpa using lor_scale hx (-1), fun hx => by simpa using lor_scale hx (-1)⟩

theorem lor_smul {u ζ x} (hx : Lorenz u ζ x) (c : ℂ) :
    Lorenz u ζ (c • x) :=
  lor_iff.mpr ((lor_iff.mp hx).smul c)

theorem read_cmul (u e x) :
    readTT u e x = cmul (screen e * lift u) x := rfl

theorem read_amp (u e x) : readTT u e x = screenAmp u e x :=
  cmul_mul (screen e) (lift u) x

theorem read_smul (u e) (c : ℂ) (x) :
    readTT u e (c • x) = c • readTT u e x :=
  (cmul _).map_smul c x

theorem cmul_cc {I J : Type} [Fintype J] (M : Matrix I J ℝ) (x) :
    cmul M (cc x) = cc (M *ᵥ x) := cmul_cVec ..

/-- Minkowski TT pairing, complexified. -/
def pair (x y : Z) : ℂ := x ⬝ᵥ cmul (tt mink) y

theorem cc_zero {I : Type} : cc (0 : I → ℝ) = 0 := by
  funext i
  exact Complex.ofReal_zero

def pairL (u : G) : Z →ₗ[ℂ] Z →ₗ[ℂ] ℂ :=
  (dotProductBilin ℂ ℂ).compl₂ (cmul (tt u)).toLinearMap

theorem pairL_apply (x y) : pairL mink x y = pair x y := rfl

theorem pair_smul (x) (c : ℂ) (y) : pair x (c • y) = c * pair x y :=
  (pairL mink x).map_smul c y

theorem pairL_cc (u x y) :
    pairL u (cc x) (cc y) = Complex.ofReal (x ⬝ᵥ (tt u *ᵥ y)) := by
  change cc x ⬝ᵥ cmul (tt u) (cc y) = _
  rw [cmul_cc]
  simp [dotProduct, cc]

theorem pair_screen {ζ e} (he : IsScreen (body mink) ζ e)
    (hne : ζ ≠ 0) (hn : bil η ζ ζ = 0)
    {x y} (hx : Lorenz mink ζ x) (hy : Lorenz mink ζ y) :
    pair x y = readTT mink e x ⬝ᵥ readTT mink e y := by
  rw [read_amp, read_amp]
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  exact screen_pairTT mink_good he hne (by rwa [mink_quad]) hx hy

omit [DecidableEq α] in
theorem SlotLinear.extend_lor {Y : Type} [AddCommMonoid Y] [Module ℂ Y]
    {S : Finset α} {f g : (α → Z) → Y}
    (hf : SlotLinear ℂ S f) (hg : SlotLinear ℂ S g)
    {k : α → X}
    (base : ∀ r : α → G, (∀ a, sC mink (k a) *ᵥ r a = 0) →
      f (fun a => cc (r a)) = g (fun a => cc (r a)))
    {h} (hl : ∀ a, Lorenz mink (k a) (h a)) :
    f h = g h := by
  refine hf.extend_real hg (fun a x => sC mink (k a) *ᵥ x = 0) base h fun a => ?_
  obtain ⟨hr, hi⟩ := lorOK_parts_iff.mp (lor_iff.mp (hl a))
  exact ⟨_, _, hr, hi, (vec_parts (h a)).symm⟩

end

/-- Minkowski `output` in pure normalization. -/
def out (k : α → X) (S) := output (tab mink) k (charDen η k) S

/-- Quantity common across the crossing, computed by
omitting leaf `a` and then pairing against that leaf. -/
def crossed (k : α → X) (a : α) (h : α → Z) :=
  pair (h a) (out k (univ \ {a}) h)

omit [DecidableEq α] in
theorem out_slot (k : α → X) (S) : SlotLinear ℂ S (out k S) :=
  output_slotLinear _ _ _

theorem crossed_slot (k : α → X) (a : α) : SlotLinear ℂ univ (crossed k a) :=
  (out_slot k (univ \ {a})).paired (pairL mink)

/-- Inputs to the pure-symbol argument. `c` is a fixed
nonzero normalization in the real collinear identity. We
only need the constant-input binary identity when that
input is lifted to a rank-one square. -/
structure Core (c : ℂ) : Prop where
  shape {v} : Good v → Shape Reduced.form v
  bianchi : PureBianchi
  natural : PureNatural
  ne : c ≠ 0
  collinear {ζ} : ζ ≠ 0 → bil η ζ ζ = 0 →
    ∀ {x y}, Lorenz mink ζ x → Lorenz mink ζ y →
      cmul (lift mink) (binary (tab mink) ζ (-ζ) x y) =
        (c * pair x y) • cc (sqTen ζ)
  constant {ζ} : bil η ζ ζ = 0 → ∀ ξ y,
    binary (tab mink) ζ 0 y (cc ((lift mink)⁻¹ *ᵥ sqTen ξ)) =
      bil η ξ ζ ^ 2 • y

namespace Core

variable {c : ℂ} (h : Core c) {k : α → X} {u v : α → Z}

include h

omit [DecidableEq α] in
theorem out_lorenz {m} (hr : Resonance η k m)
    (hl : ∀ a, Lorenz mink (k a) (u a))
    {S : Finset α} (hs : S.card = m) :
    Lorenz mink (freq k S) (out k S u) := by
  classical
  refine ((out_slot k S).post (cmul (sC mink (freq k S))).toLinearMap).extend_lor
    SlotLinear.zero (fun r hl => ?_) hl
  obtain ⟨w, hw⟩ := exists_batch (h.shape mink_good) hr hl
  change cmul _ (out k S (fun a => cc (r a))) = 0
  rw [out, hw.output_real (h.shape mink_good) hs, cmul_cc, hw.root h.bianchi hs, cc_zero]

omit h in
theorem comp_size (a : α) : (univ \ {a}).card = Fintype.card α - 1 := by
  have := comp_card (mem_univ a)
  rw [card_univ] at this
  omega

theorem comp_lorenz (hk : Crossing k)
    (hl : ∀ a, Lorenz mink (k a) (u a)) (a) :
    Lorenz mink (k a) (out k (univ \ {a}) u) := by
  have he := h.out_lorenz hk.reson hl (comp_size a)
  rwa [hk.comp_freq, lor_neg] at he

theorem reciprocity (hk : Crossing k)
    (hl : ∀ a, Lorenz mink (k a) (u a)) (a b) :
    crossed k a u = crossed k b u := by
  refine (crossed_slot k a).extend_lor (crossed_slot k b) (fun r hl => ?_) hl
  obtain ⟨w, hw⟩ := exists_batch (h.shape mink_good) hk.reson hl
  rw [crossed, crossed, out, out,
    hw.output_real (h.shape mink_good) (comp_size a),
    hw.output_real (h.shape mink_good) (comp_size b), ← pairL_apply, ← pairL_apply,
    pairL_cc, pairL_cc,
    hw.cross h.bianchi hk rfl a b]

theorem crossed_read (hk : Crossing k)
    (hl : ∀ a, Lorenz mink (k a) (u a)) (a) {e}
    (he : IsScreen (body mink) (k a) e) :
    crossed k a u =
      readTT mink e (u a) ⬝ᵥ readTT mink e (out k (univ \ {a}) u) :=
  pair_screen he (hk.ne a) (hk.null a) (hl a) (h.comp_lorenz hk hl a)

theorem crossed_descend (hk : Crossing k)
    {e : α → Fin 2 → X} (he : ∀ a, IsScreen (body mink) (k a) (e a))
    (hu : ∀ a, Lorenz mink (k a) (u a))
    (hv : ∀ a, Lorenz mink (k a) (v a))
    (ht : ∀ a, readTT mink (e a) (u a) = readTT mink (e a) (v a))
    (a) :
    crossed k a u = crossed k a v := by
  refine descend _ (fun a => Lorenz mink (k a))
    (fun a x y => readTT mink (e a) x = readTT mink (e a) y)
    (fun w hw b z hz ht => ?_) hu hv ht
  have hw' (i) : Lorenz mink (k i) (Function.update w b z i) := by
    by_cases hi : i = b
    · simpa [hi] using hz
    · simpa [hi] using hw i
  rw [h.reciprocity hk hw a b, h.reciprocity hk hw' a b,
    h.crossed_read hk hw b (he b), h.crossed_read hk hw' b (he b),
    Function.update_self, ht, (out_slot _ _).update_of_notMem (by simp)]

theorem crossed_factor (hk : Crossing k)
    {e : α → Fin 2 → X} (he : ∀ a, IsScreen (body mink) (k a) (e a))
    (hu : ∀ a, Lorenz mink (k a) (u a))
    (hv : ∀ a, Lorenz mink (k a) (v a))
    (z : α → ℂ)
    (ht : ∀ a, readTT mink (e a) (u a) = z a • readTT mink (e a) (v a))
    (a) :
    crossed k a u = (∏ i, z i) * crossed k a v := by
  rw [h.crossed_descend hk he hu (fun i => lor_smul (hv i) (z i)) (by simp [read_smul, ht])]
  exact (crossed_slot k a).bundled.map_smul_univ z v

end Core

/-! ## Normalized gates

We apply crossing to derive gate laws in Minkowski with
mismatch scaling 1. For logic, after adding a testing input
at the negative of the output covector, crossing gives
dependence only on TT data. For write, crossing at the
four inputs leads to factorization after lifting the
kernel: the crossed number determines the amplitude, and
the soft factor gives the remaining tensor.
-/

theorem MinkScreen.screen {ζ e} (he : MinkScreen ζ e) :
    IsScreen (body mink) ζ e :=
  ⟨he.dot, fun i j => by rw [mink_mat]; exact he.gram i j⟩

theorem MinkScreen.signed {ζ e} (he : MinkScreen ζ e) (r : ℝ) :
    IsScreen (body mink) (r • ζ) e :=
  ⟨fun i => by rw [smul_dotProduct, he.dot, smul_zero], he.screen.gram⟩

def plus (e : Fin 2 → X) (v : Z) : ℂ :=
  (helMatrix *ᵥ readTT mink e v) 0

theorem plus_smul (e) (r : ℂ) (v) : plus e (r • v) = r * plus e v := by
  rw [plus, plus, read_smul, Matrix.mulVec_smul]
  rfl

namespace Pattern
open SmoothBranching.Cc.Pattern

def kern (P : Pattern) (w : Bool) :=
  kernel (tab mink) P.four (denom η P.four w (P.phase none)) w

/-- Positive and negative slots get opposite helicities. -/
def unit (P : Pattern) (i) :=
  polarAmp mink (P.scr (some i)) (spinIn i 1)

def tester (P : Pattern) :=
  polarAmp mink (P.scr none) (helMatrix 0)

def tested (P : Pattern) (u : Fin 4 → Z) : Option (Fin 4) → Z
  | none => P.tester
  | some i => u i

def level (P : Pattern) (w : Bool) : ℂ :=
  plus (P.scr none) (P.kern w P.unit)

theorem logic_kern (P : Pattern) (u) :
    P.kern false u = out P.four univ u := kernel_logic _ _ _ _ _

theorem out_tested (P : Pattern) (u) :
    out P.five (univ \ {none}) (P.tested u) = P.kern false u := by
  let e : Fin 4 ↪ Option (Fin 4) := Function.Embedding.some
  rw [logic_kern, show univ \ {none} = univ.map e by decide]
  exact output_map e _ P.five_some (fun A _ _ => by
    rw [charDen, charDen, freq_map e P.five_some]) (fun _ => rfl)

namespace Good
open SmoothBranching.Cc.Pattern.Good

variable {P : Pattern} {w : Bool} (hp : P.Good w) {u : Fin 4 → Z}

include hp

theorem scr_five (i) : IsScreen (body mink) (P.five i) (P.scr i) :=
  (hp.scr i).signed _

theorem scr_four (i) : IsScreen (body mink) (P.four i) (P.scr (some i)) :=
  hp.scr_five (some i)

theorem unit_lor (i) : Lorenz mink (P.four i) (P.unit i) :=
  lorOK_polarAmp mink_good (hp.scr_four i) _

theorem unit_lor_raw (i) : Lorenz mink (P.phase (some i)) (P.unit i) :=
  lorOK_polarAmp mink_good (hp.scr (some i)).screen _

theorem unit_read (i) :
    readTT mink (P.scr (some i)) (P.unit i) = spinIn i 1 := by
  rw [read_amp, unit, screen_polarAmp mink_good (hp.scr_four i)]

theorem tested_lor (hl : ∀ i, Lorenz mink (P.four i) (u i)) :
    ∀ i, Lorenz mink (P.five i) (P.tested u i)
  | none => lorOK_polarAmp mink_good (hp.scr_five none) _
  | some i => hl i

theorem unit_factor (i) (s : ℂ) :
    s • readTT mink (P.scr (some i)) (P.unit i) = spinIn i s := by
  rw [hp.unit_read]
  funext j
  fin_cases j <;> simp [spinIn, mul_comm s]

end Good
end Pattern

namespace Core

variable {c : ℂ} (h : Core c) {P : Pattern} {u : Fin 4 → Z}
include h

/-- Computing the crossed quantity by pairing
at the negative-output leaf. -/
theorem crossed_tested (hp : P.Good false)
    (hl : ∀ i, Lorenz mink (P.four i) (u i)) :
    crossed P.five none (P.tested u) = plus (P.scr none) (P.kern false u) := by
  have he : readTT mink (P.scr none) (P.tested u none) = helMatrix 0 := by
    rw [read_amp]
    exact screen_polarAmp mink_good (hp.scr_five none) (helMatrix 0)
  rw [h.crossed_read hp.logic (hp.tested_lor hl) none (hp.scr_five none),
    P.out_tested, he]
  rfl

theorem plus_logic (hp : P.Good false)
    (hl : ∀ i, Lorenz mink (P.four i) (u i))
    {s : Fin 4 → ℂ}
    (ht : ∀ i, readTT mink (P.scr (some i)) (u i) = spinIn i (s i)) :
    plus (P.scr none) (P.kern false u) = P.level false * ∏ i, s i := by
  let z : Option (Fin 4) → ℂ := fun i => i.elim 1 s
  have hz : ∏ i, z i = ∏ i, s i := by simp [Fintype.prod_option, z]
  rw [Pattern.level, ← h.crossed_tested hp hl, ← h.crossed_tested hp hp.unit_lor,
    mul_comm, ← hz]
  refine h.crossed_factor hp.logic hp.scr_five
    (hp.tested_lor hl) (hp.tested_lor hp.unit_lor) z ?_ none
  rintro (_ | i)
  · simp [Pattern.tested, z]
  · exact (ht i).trans (hp.unit_factor i (s i)).symm

theorem lor_logic (hp : P.Good false)
    (hl : ∀ i, Lorenz mink (P.four i) (u i)) :
    Lorenz mink (P.phase none) (P.kern false u) := by
  have hb : freq P.four univ = P.phase none := hp.balance rfl
  rw [P.logic_kern, ← hb]
  exact h.out_lorenz hp.reson_logic hl (by simp)

omit h in
theorem lor_four (hl : ∀ i, Lorenz mink (P.phase (some i)) (u i)) (i) :
    Lorenz mink (P.four i) (u i) :=
  lor_scale (hl i) _

theorem logic_gate (hp : P.Good false) :
    GateLaw none mink P.phase P.scr (P.kern false) (P.level false) where
  lorenz _ hl := h.lor_logic hp (lor_four hl)
  logic _ _ _ hl ht := h.plus_logic hp (lor_four hl) ht
  write _ h := by cases h

omit h in
theorem cc_sum (x : Fin 4 → G) : cc (∑ i, x i) = ∑ i, cc (x i) :=
  map_sum cVec x univ

/-- Factorization of the soft graviton term. All four
pole terms get the same amplitude-dependent coefficient,
by crossing. The result is then the soft tensor on the
kinematic configuration, times this scalar and a constant. -/
theorem write_formula (hp : P.Good true)
    (hl : ∀ i, Lorenz mink (P.four i) (u i)) (a : Fin 4) :
    cmul (lift mink) (P.kern true u) =
      (c * crossed P.four a u) • cc (soft P.four (P.phase none)) := by
  have he (i : Fin 4) :
      cmul (lift mink) (binary (tab mink) (P.four i) (-(P.four i))
        (u i) (out P.four (univ \ {i}) u)) =
      (c * crossed P.four a u) • cc (sqTen (P.four i)) := by
    rw [h.reciprocity hp.write hl a i]
    exact h.collinear (hp.write.ne i) (hp.write.null i) (hl i)
      (h.comp_lorenz hp.write hl i)
  rw [Pattern.kern, kernel_write _ _ _ _ _ (Fintype.card_fin _), map_sum,
    soft, cc_sum, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hp.write.comp_freq, ← out, ContinuousLinearMap.map_smul_of_tower, he, cc_smul,
    smul_comm]

theorem lor_write (hp : P.Good true)
    (hl : ∀ i, Lorenz mink (P.four i) (u i)) :
    Lorenz mink (P.phase none) (P.kern true u) := by
  rw [lor_iff, lorOK_lift_iff, h.write_formula hp hl 0, map_smul, cmul_cc,
    soft_lorenz mink_mat hp.write hp.bil_out, cc_zero, smul_zero]

theorem read_write (hp : P.Good true)
    (hl : ∀ i, Lorenz mink (P.four i) (u i))
    {s : Fin 4 → ℂ}
    (ht : ∀ i, readTT mink (P.scr (some i)) (u i) = spinIn i (s i))
    (a : Fin 4) :
    readTT mink (P.scr none) (P.kern true u) =
      ((c * crossed P.four a P.unit) * ∏ i, s i) •
        cc (screen (P.scr none) *ᵥ soft P.four (P.phase none)) := by
  have he := h.crossed_factor hp.write hp.scr_four hl hp.unit_lor s
    (fun i => (ht i).trans (hp.unit_factor i (s i)).symm) a
  rw [read_cmul, cmul_mul, h.write_formula hp hl a, map_smul, cmul_cc, he,
    mul_comm (∏ i, _), mul_assoc]

omit h in
theorem cc_single (i : Fin 2) (r : ℝ) :
    cc (Pi.single i r : Fin 2 → ℝ) = Pi.single i (r : ℂ) := by
  funext j
  by_cases he : j = i <;> simp [cc, he]

theorem write_gate (hp : P.Good true) (axis : Fin 2) {r : ℝ}
    (hr : screen (P.scr none) *ᵥ soft P.four (P.phase none) = Pi.single axis r)
    (a : Fin 4) :
    GateLaw (some axis) mink P.phase P.scr (P.kern true)
      (c * crossed P.four a P.unit * r) where
  lorenz _ hl := h.lor_write hp (lor_four hl)
  logic h := by cases h
  write _ he u s hl ht := by
    cases he
    rw [h.read_write hp (lor_four hl) ht a, hr, cc_single, ← Pi.single_smul,
      smul_eq_mul, mul_right_comm]

end Core

theorem Pattern.level_ne {P : Pattern} (hp : P.Good true) {a : Fin 2} {z : ℂ}
    (hl : GateLaw (some a) mink P.phase P.scr (P.kern true) z) (hz : z ≠ 0) :
    P.level true ≠ 0 := by
  have he := hl.write a rfl P.unit (fun _ => 1) hp.unit_lor_raw hp.unit_read
  rw [Pattern.level, plus, he, hel_mulVec]
  fin_cases a <;> simp [hz]

/-! ## Restoring the frame -/

namespace FrameUse

def M (u : G) (b : ℝ) (F : Mat 4 4) := (cmul (wave u b F)).toLinearMap

variable {c : ℂ} {P : Pattern} {w : Bool} {u : G} {b : ℝ} {F : Mat 4 4}
    {ξ : Option (Fin 4) → X} {e : Option (Fin 4) → Fin 2 → X}
    (hf : FrameUse P u b F ξ e)

include hf

theorem M_lor (i v) :
    Lorenz mink (P.phase i) (M u b F v) ↔ Lorenz u (ξ i) v := by
  change Lorenz _ _ (cmul _ _) ↔ _
  rw [lor_iff, lor_iff, lorOK_parts_iff, lorOK_parts_iff,
    reVec_cmul, imVec_cmul, hf.wave_lorenz, hf.wave_lorenz]

theorem M_read (hp : P.Good w) (i) {v} (hl : Lorenz u (ξ i) v) :
    readTT mink (P.scr i) (M u b F v) = readTT u (e i) v := by
  obtain ⟨hr, hi⟩ := lorOK_parts_iff.mp (lor_iff.mp hl)
  change readTT _ _ (cmul _ _) = _
  rw [read_cmul, read_cmul, cmul_mul, cmul_mul]
  apply vec_ext
  · simp only [reVec_cmul]
    exact hf.wave_screen hp i hr
  · simp only [imVec_cmul]
    exact hf.wave_screen hp i hi

def gain (s r : ℝ) (w : Bool) : ℂ :=
  if w then Complex.ofReal (s⁻¹ * r⁻¹) else Complex.ofReal s⁻¹

theorem transform (hp : P.Good w) (hc : Core c)
    {z : Param × Jet2 G} (hz : z.2.1.1 = u) (r : ℝ) (h : Fin 4 → Z) :
    M u b F (kernel (taylor Reduced.form z) (signedInputs ξ)
      (denom (psym u) (signedInputs ξ) w (r • ξ none)) w h) =
      gain (ratio u b) r w • P.kern w (fun i => M u b F (h i)) := by
  have ht : tick (taylor Reduced.form z) = tick (tab u) := by
    subst u
    exact (hc.shape hf.good).tick_eq
  rw [kernel_congr (fun n _ => congrFun ht n) (fun _ _ _ => rfl)]
  have hi := hf.intertwines hc.natural (fun _ => hc.shape)
    (M u b F) (fun v => cmul_cc _ v)
  cases w with
  | false =>
    have hr : Resonance η P.four (Fintype.card (Fin 4)) := by
      rw [Fintype.card_fin]; exact hp.reson_logic
    have he := hi.logic hf.four_map ((hf.scales.resonance hf.four_map).mp hr)
      (r • ξ none) (P.phase none) h
    rw [Pattern.kern, he, gain, ite_eq_right (by decide), Complex.coe_smul,
      inv_smul_smul₀ hf.ratio_ne]
  | true =>
    have hr := (hf.scales.resonance hf.four_map).mp hp.reson_write
    have ht := hp.root_zero
    rw [hf.scales.charDen_eq hf.four_map] at ht
    have he := hi.write (Fintype.card_fin _) hf.four_map hr
      ((mul_eq_zero.mp ht).resolve_left hf.ratio_ne) (hf.mismatch_map r) h
    rw [kernel_write_smul _ _ _ _ _ (Fintype.card_fin _)] at he
    rw [Pattern.kern, gain, ite_eq_left rfl, Complex.coe_smul,
      mul_smul, he, inv_smul_smul₀ hf.ratio_ne]

theorem gate (hp : P.Good w)
    {axis : Option (Fin 2)} {K K' : (Fin 4 → Z) → Z} {s z : ℂ}
    (hgate : GateLaw axis mink P.phase P.scr K' z)
    (ht : ∀ h, M u b F (K h) = s • K' (fun i => M u b F (h i))) :
    GateLaw axis u ξ e K (s * z) := by
  let ok (h : Fin 4 → Z) := ∀ i, Lorenz u (ξ (some i)) (h i)
  have hl {h} (hh : ok h) (i) := (hf.M_lor _ _).mpr (hh i)
  have hout (h) (hh : ok h) : Lorenz u (ξ none) (K h) := by
    rw [← hf.M_lor, ht]
    exact lor_smul (hgate.lorenz _ (hl hh)) _
  have hi {h} {r : Fin 4 → ℂ} (hh : ok h)
      (he : ∀ i, readTT u (e (some i)) (h i) = spinIn i (r i)) (i) :=
    (hf.M_read hp _ (hh i)).trans (he i)
  refine ⟨hout, fun ha h r hh he => ?_, fun a ha h r hh he => ?_⟩
  · rw [← hf.M_read hp _ (hout h hh), ht, read_smul,
      Matrix.mulVec_smul, Pi.smul_apply, hgate.logic ha _ _ (hl hh) (hi hh he),
      smul_eq_mul, mul_assoc]
  · rw [← hf.M_read hp _ (hout h hh), ht, read_smul,
      hgate.write a ha _ _ (hl hh) (hi hh he), ← Pi.single_smul, smul_eq_mul, mul_assoc]

end FrameUse

theorem Core.strong {c : ℂ} (h : Core c) {P : Pattern} {axis : Option (Fin 2)}
    (hp : P.Good axis.isSome) {z : ℂ} (hz : z ≠ 0)
    (hgate : GateLaw axis mink P.phase P.scr (P.kern axis.isSome) z) :
    Strong P axis := by
  refine ⟨z, hz, ?_⟩
  intro u b F ξ e hf r hr k d z'
  refine ⟨hf.denom_ne hp hr, fun v hv => ?_⟩
  rw [show (if axis.isSome then z' / Complex.ofReal r else z') =
      FrameUse.gain (FrameUse.ratio u b) r axis.isSome * z by
    unfold FrameUse.gain FrameUse.ratio z'
    split <;> push_cast <;> ring]
  exact hf.gate hp hgate (hf.transform hp h hv r)

/-! ## Forward limit and final choices -/

theorem pair_polar {ζ e} (he : IsScreen (body mink) ζ e) (a b) :
    pair (polarAmp mink e a) (polarAmp mink e b) = a ⬝ᵥ b := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  have hm := pairTT_polarAmp mink_good he (polarAmp mink e a) b
  rwa [screen_polarAmp mink_good he] at hm

theorem pair_limit {x y : ℕ → Z} {x₀ y₀}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n => pair (x n) (y n)) atTop (𝓝 (pair x₀ y₀)) :=
  tendsto_finsetSum univ fun i _ => (tendsto_pi_nhds.mp hx i).mul
    (tendsto_pi_nhds.mp (((cmul (tt mink)).continuous.tendsto _).comp hy) i)

theorem plus_cont (e) : Continuous (plus e) := by
  exact (continuous_apply (0 : Fin 2)).comp (helMatrix.mulVecLin.continuous_of_finiteDimensional.comp
    (cmul (screen e * lift mink)).continuous)

namespace Rays

variable {p q : V 2} {b : ℝ} {p' q' : ℕ → V 2} {b' : ℕ → ℝ}

theorem pat_unit_limit (hb : Tendsto b' atTop (𝓝 b))
    (hp : Tendsto p' atTop (𝓝 p)) (hq : Tendsto q' atTop (𝓝 q))
    (s : ℕ → ℝ) (r : ℝ) :
    Tendsto (fun n => (pat (b' n) (s n) (p' n) (q' n)).unit) atTop
      (𝓝 (pat b r p q).unit) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hc : ContDiffAt ℝ 1 (fun e => polarAmp mink e (spinIn i 1)) (inpScr b p q i) :=
    cmul_cd contDiffAt_const (cmul_cd (polar_cd contDiffAt_const contDiffAt_id) contDiffAt_const)
  exact hc.continuousAt.tendsto.comp (inpScr_limit hb hp hq i)

theorem write_unit_limit (hp : Tendsto p' atTop (𝓝 p)) (hq : Tendsto q' atTop (𝓝 q)) :
    Tendsto (fun n => (write (p' n) (q' n)).unit) atTop (𝓝 (write p q).unit) :=
  pat_unit_limit tendsto_const_nhds hp hq (fun _ => 1) 1

theorem ray_ne (p) : ray 1 p ≠ 0 := by
  intro he
  simpa [ray_one] using congrFun he 0

theorem forward_pair02 (hp : UnitDir p) :
    pair ((write p p).unit 0) ((write p p).unit 2) = 2 := by
  have he := pair_polar (scr_good hp 1).screen (spinIn 0 1) (spinIn 2 1)
  refine he.trans ?_
  norm_num [dotProduct, Fin.sum_univ_two, spinIn, Hb.sign, Complex.I_mul_I]

theorem forward_pair31 (hp : UnitDir p) :
    pair ((write p p).unit 3) ((write p p).unit 1) = 2 := by
  have he := pair_polar (scr_good hp.neg 1).screen (spinIn 3 1) (spinIn 1 1)
  refine he.trans ?_
  norm_num [dotProduct, Fin.sum_univ_two, spinIn, Hb.sign, Complex.I_mul_I]

variable {c : ℂ} (h : Core c)
include h

theorem inner (hp : UnitDir p) :
    binary (tab mink) (ray 1 p) (-(ray 1 p))
      ((write p p).unit 0) ((write p p).unit 2) =
      (c * 2) • cc ((lift mink)⁻¹ *ᵥ sqTen (ray 1 p)) := by
  have h₀ : Lorenz mink (ray 1 p) ((write p p).unit 0) :=
    lorOK_polarAmp mink_good (scr_good hp 1).screen (spinIn 0 1)
  have h₂ : Lorenz mink (ray 1 p) ((write p p).unit 2) :=
    lorOK_polarAmp mink_good (scr_good hp 1).screen (spinIn 2 1)
  have he := h.collinear (ray_ne p) (ray_null hp 1).2 h₀ h₂
  apply_fun cmul (lift mink)⁻¹ at he
  rwa [← cmul_mul, mat_inv_mul (lift_det mink_good), cmul_one,
    map_smul, cmul_cc, forward_pair02 hp] at he

/-- Limiting normalized cubic, paired with the remaining
leaf. The two binary identities are used in succession:
inner pair collinear, then resulting constant wave
interacting with the third leaf. -/
theorem nested (hp : UnitDir p) :
    pair ((write p p).unit 3)
      (binary (tab mink) (ray 1 (-p)) 0 ((write p p).unit 1)
        (binary (tab mink) (ray 1 p) (-(ray 1 p))
          ((write p p).unit 0) ((write p p).unit 2))) = c * 16 := by
  rw [inner h hp, map_smul, h.constant (ray_null hp.neg 1).2, ray_oppo hp,
    pair_smul, ← Complex.coe_smul, pair_smul, forward_pair31 hp]
  push_cast
  ring

theorem forward_nonzero (hp : UnitDir p)
    (hp' : Tendsto p' atTop (𝓝 p)) (hq' : Tendsto q' atTop (𝓝 p))
    (hv : ∀ n, Valid (p' n) (q' n)) :
    ∃ n, crossed (write (p' n) (q' n)).four 3 (write (p' n) (q' n)).unit ≠ 0 := by
  have hu := write_unit_limit hp' hq'
  have ht := pair_limit (tendsto_pi_nhds.mp hu 3)
    (forward_limit (tab mink) hp hp' hq' hv hu)
  rw [nested h hp] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_ne (mul_ne_zero h.ne (by norm_num))).exists
  refine ⟨n, fun he => hn ?_⟩
  rw [← Complex.coe_smul, pair_smul]
  exact mul_eq_zero_of_right _ he

theorem write_choice (a : Fin 2) :
    ∃ p q, Valid p q ∧ Strong (write p q) (some a) ∧ (write p q).level true ≠ 0 := by
  obtain ⟨d, f, hd, hf, hf', hv⟩ := exists_dirs a
  obtain ⟨n, hn⟩ := forward_nonzero h hd hf hf' hv
  let p := f n
  let q := reflect a p
  have hp := write_good (hv n)
  have hg := h.write_gate hp a (r := det p q) (by rw [write_out]; exact soft_axis a p) 3
  have hz : c * crossed (write p q).four 3 (write p q).unit * det p q ≠ 0 :=
    mul_ne_zero (mul_ne_zero h.ne hn) (Complex.ofReal_ne_zero.mpr (hv n).ne)
  exact ⟨p, q, hv n, h.strong hp hz hg, Pattern.level_ne hp hg hz⟩

omit h in
theorem level_limit (hv : Valid p q) (hb : Tendsto b' atTop (𝓝 1)) (hb' : ∀ n, 1 < b' n) :
    Tendsto (fun n => (b' n ^ 2 - 1) • (logic (b' n) p q).level false) atTop
      (𝓝 ((write p q).level true)) := by
  have hu : Tendsto (fun n => (logic (b' n) p q).unit) atTop (𝓝 (write p q).unit) :=
    pat_unit_limit hb tendsto_const_nhds tendsto_const_nhds (fun n => b' n ^ 2 - 1) 1
  have hk := logic_limit (tab mink) hv hb hb' hu
  rw [Pattern.level, Pattern.kern, write_out]
  refine (((plus_cont redScreen).tendsto _).comp hk).congr (fun n => ?_)
  rw [Function.comp_apply, ← Complex.coe_smul, plus_smul, Pattern.level,
    Pattern.logic_kern, Complex.real_smul]
  rfl

theorem logic_choice : ∃ P : Pattern, P.Good false ∧ Strong P none := by
  obtain ⟨p, q, hv, -, hz⟩ := write_choice h 0
  obtain ⟨b, hb, hb', hr⟩ := rat_seq 1
  obtain ⟨n, hn⟩ := ((level_limit hv hb hb').eventually_ne hz).exists
  have hne : (logic (b n) p q).level false ≠ 0 := by
    intro he
    apply hn
    rw [he, smul_zero]
  have hp := logic_good hv (hb' n) (hr n)
  exact ⟨_, hp, h.strong hp hne (h.logic_gate hp)⟩

end Rays

/-- Conclusion given the pure-equation inputs of
`Core` (discharged separately). -/
theorem Core.result {c : ℂ} (h : Core c) : SymbolAPI where
  bank := by
    have he (axis : Option (Fin 2)) : ∃ P : Pattern, P.Good axis.isSome ∧ Strong P axis := by
      cases axis with
      | none => exact Rays.logic_choice h
      | some a =>
        obtain ⟨p, q, hv, hs, -⟩ := Rays.write_choice h a
        exact ⟨_, Rays.write_good hv, hs⟩
    choose B hg hs using he
    exact ⟨B, hg, hs⟩
  taylor_high hz _ _ hi := (h.shape hz).taylor_high hi
  taylor_two hz he _ _ hi := by
    rw [(h.shape hz).taylor_two hi,
      (h.shape (he ▸ hz)).taylor_two hi, he]

/-! ## Discharge of pure-equation inputs -/

variable [ReducedAPI]

theorem pure_shape {v} (h : Good v) : Shape Reduced.form v where
  smooth _ := form_smoothAt h
  near := .of_forall fun u => ⟨quad u, rhs_quad_zero u, fun p =>
    ⟨rfl, low (p, u), rhs_quad p u⟩⟩

theorem pure_bianchi [GeometryAPI] : PureBianchi := by
  intro u h hu
  have hs : stress u =ᶠ[𝓝 0] fun x => ein 0 (j2 (metric u) x) := by
    filter_upwards [hu.eventually (by decide),
      hu.continuousAt.tendsto.eventually (isOpen_good.eventually_mem h)] with x hx hg
    have hz : 0 =ᶠ[𝓝 x] params 0 0 0 0 := by rw [params_zero]
    have hw := ward hz contDiffAt_const contDiffAt_const (hx.of_le (by decide)) hg
    rw [Pi.zero_apply, Pi.zero_apply, map_zero, sub_zero] at hw
    exact sub_eq_iff_eq_add.mpr hw
  rw [j1_congr hs]
  exact dvg_ein (phys_cd contDiffAt_const hu) (h.phys_det 0) _

theorem pure_natural : PureNatural := by
  intro F hF σ u v hu hv hus hvs hm
  let φ := matCL 4 4 F
  have hd (i) : pd i φ = fun _ => F *ᵥ Pi.single i 1 :=
    funext fun _ => by rw [pd, φ.fderiv]; rfl
  have hj (x) : jacmat φ x = F := by
    ext i j
    simp [jacmat, hd]
  have hh (x) : hess φ x = 0 := by
    funext i j
    rw [hess, hd]; simp [pd]
  have hp : 0 =ᶠ[𝓝 0] pullSettings φ 0 :=
    .of_forall fun x => by rw [pullSettings, hh, Pi.zero_apply, Pi.zero_apply, pullS_zero]
  have he := resid_pull (s := 0) (σ := fun _ => σ) (τ := 0) (u := u) φ.contDiff.contDiffAt
    (by rw [hj]; exact hF) contDiffAt_const hp contDiffAt_const
    (by rw [map_zero]; exact hus.of_le (by decide)) (by rw [map_zero]; exact hu)
    contDiffAt_const (hvs.of_le (by decide)) hv (by
      filter_upwards [hm] with x hx
      rw [Pi.zero_apply, hx, mat_pullMat, Coord.pullback, hj]; rfl) 0
  have hp' : params 0 (fun _ => σ) 0 0 = 0 := by
    have hg : grad (fun _ : X => σ) = grad 0 := funext fun _ => funext fun _ => by simp [grad, pd]
    refine Eq.trans ?_ params_zero
    funext x
    rw [params, params, hg, zero_mul, zero_mul]
  rw [hp', params_zero, hj, map_zero, Pi.zero_apply] at he
  rw [multR_apply, multR_apply, R, R, he, residMap, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, mul_div_cancel₀ _ hv.den_pos.ne',
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, mv_inv (lift_det hv),
    ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]

theorem binary_formula {u} (h : Good u) (ζ ξ x y) :
    binary (tab u) ζ ξ (cc x) (cc y) =
      cc ((2 : ℝ) • quad u (modGrad ζ x) (modGrad ξ y) -
        (bil (fderiv ℝ psym u x) ξ ξ • y +
         bil (fderiv ℝ psym u y) ζ ζ • x)) := by
  have sh : QuadShape Reduced.form u quad :=
    ⟨pure_shape h, quad_cd h, .of_forall rhs_quad_zero⟩
  rw [tab, binary_real sh]
  simp only [interaction]
  rw [← quad_sym u (expJet1 ζ x).2, ← two_smul ℝ]
  rfl

theorem opp_real {u} (h : Good u) {ζ} (hn : quadChar (body u) ζ = 0)
    {x y} (hx : sC u ζ *ᵥ x = 0) (hy : sC u ζ *ᵥ y = 0) :
    binary (tab u) ζ (-ζ) (cc x) (cc y) =
      pairL u (cc x) (cc y) • cc (emit u ζ) := by
  have d : modGrad (-ζ) y = -modGrad ζ y := funext fun _ => by simp [modGrad]
  rw [binary_formula h, bil_neg_neg, fderiv_psym_lorenz h hn hx,
    fderiv_psym_lorenz h hn hy, zero_smul, zero_smul, add_zero, sub_zero,
    d, map_neg, quad_null h hn hx hy, ← neg_smul, smul_smul,
    neg_div, neg_neg, mul_div_cancel₀ _ two_ne_zero, cc_smul, pairL_cc, Complex.coe_smul]

omit [ReducedAPI] in
theorem split_vec (x : Z) :
    cc (reVec x) + Complex.I • cc (imVec x) = x := vec_parts x

/-- Collinear quadratic interaction of opposite frequencies,
at a general background. -/
theorem binary_opposite {u} (h : Good u) {ζ} (hn : quadChar (body u) ζ = 0)
    {x y} (hx : lorOK u ζ x) (hy : lorOK u ζ y) :
    binary (tab u) ζ (-ζ) x y = pairL u x y • cc (emit u ζ) := by
  obtain ⟨rx, ix⟩ := lorOK_parts_iff.mp hx
  obtain ⟨ry, iy⟩ := lorOK_parts_iff.mp hy
  rw [← split_vec x, ← split_vec y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    opp_real h hn rx ry, opp_real h hn rx iy, opp_real h hn ix ry, opp_real h hn ix iy,
    add_smul, smul_eq_mul, mul_smul]

theorem pure_core [GeometryAPI] : Core 2 where
  shape := pure_shape
  bianchi := pure_bianchi
  natural := pure_natural
  ne := two_ne_zero
  collinear := by
    intro ζ _ hn x y hx hy
    rw [← mink_quad] at hn
    have e := emit_lift mink_good ζ
    rw [mink_den, one_smul, ← sqTen_mat, ten_mat] at e
    rw [binary_opposite mink_good hn (lor_iff.mp hx) (lor_iff.mp hy),
      map_smul, cmul_cc, e, cc_smul, pairL_apply, two_smul ℝ,
      mul_comm, mul_smul, two_smul ℂ]
  constant := by
    intro ζ hn ξ y
    rw [← mink_quad] at hn
    have r (x) : binary (tab mink) ζ 0 (cc x) (cc ((lift mink)⁻¹ *ᵥ sqTen ξ)) =
        bil η ξ ζ ^ 2 • cc x := by
      have d (v : G) : modGrad 0 v = 0 := funext fun _ => by simp [modGrad]
      rw [binary_formula mink_good, d, map_zero, fderiv_psym_null mink_good hn,
        mv_inv (lift_det mink_good), sqTen_mat, bil_vecMulVec,
        invG, mink_mat, inv_eta, mink_den, ← cc_smul]
      simp [pow_two, bil]
    rw [← split_vec y, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, r, r, smul_add, smul_comm Complex.I]

theorem makeSymbolAPI [GeometryAPI] : SymbolAPI :=
  pure_core.result

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cc.makeSymbolAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cc
