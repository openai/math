module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.WaveDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Frames -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Indicial -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

-- internal

/-!
# Scaled comoving wave operator estimates

* Exact application: factor through a generic change of coordinates (jet at
  the output) and then a generic normalization of the coefficients.
* Exact scaled coefficients, **before** division by the axial cross
  coefficient (namespace `Splitting`). The principal coefficient is
  just contraction of `ell` against dual frame, scaled. For lower
  coefficients, see `tail_eq`.
* Symbol estimates. The delicate gains for the principal come directly from
  Frames (contact-jet vanishing in Heart); the tail gains manifestly.
  So up to gaining terms we have a linear expression (`lead`) in
  `ell` and aligned lower coefficients. With `Pass`, this splitting
  yields bounds. With `WaveInput` we freeze these coefficients to
  axial values; divide by the nonvanishing axial cross coefficient
  and this gives exactly the desired model (`approx`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open Cyl Source Wave

-- begin internal

open Filter Topology Frames

-- end internal

variable {ι : Type}

/-! ## Application -/

section
variable [Fintype ι] [DecidableEq ι] (b : Rates) (τc : ℝ) (L : LinearEq ι)
variable (A : ℝ → Coeff ι) {x : X 4} {u : X 4 → ι → ℝ}

-- begin internal

omit [DecidableEq ι] in
private theorem jet_some (i : Fin 4) :
    Wave.jet u (pd 0 u) x (some i) = pd i u x := by
  induction i using Fin.cases <;> simp [Wave.jet]

omit [DecidableEq ι] in
private theorem acc_trace (a : Coeff ι) (hu : CAt 2 u x) :
    pds [0, 0] u x - a.acc u x =
      (∑ i, ∑ j, a.p.ell i j • pds [i, j] u x) - a.lower (Wave.jet u (pd 0 u) x) := by
  rw [show a.acc u x = a.p.acc u x + _ from rfl, ← sub_sub]
  simp only [pds_cons, pds_nil, WP.acc_eq_trace _ hu]

private theorem trace_pull (a : Coeff ι) {φ : X 4 → X 4}
    (hu : CAt 2 u (φ x)) (hφ : CAt 2 φ x) (ht : (changeJet φ x).time) :
    pds [0, 0] u (φ x) - (a.pull (changeJet φ x)).acc u (φ x) =
      pds [0, 0] (u ∘ φ) x - a.acc (u ∘ φ) x := by
  rw [acc_trace _ hu, acc_trace _ (hu.comp x hφ), trace_comp _ hu hφ,
    Coeff.lower_pull, jet_comp (hu.diff (by decide)) (hφ.diff (by decide))]
  rw [show (a.pull (changeJet φ x)).p = a.p.pull (changeJet φ x) from rfl, WP.pull_ell _ ht,
      sub_sub_eq_add_sub]
  simp only [jet_some, Change.tr, changeJet]

omit [DecidableEq ι] in
private theorem normalized (a : Coeff ι) (hu : CAt 2 u x)
    {s : X 4} (hs : ∀ i, 0 < s i) (d : ℝ)
    (op : ShellOp ι)
    (hp : ∀ i j, op.1 i j = d * a.p.ell i j / (s i * s j))
    (hn : op.2 none = -d • a.low none)
    (hi : ∀ i, op.2 (some i) = (-d / s i) • a.low (some i)) :
    op.apply s u x = d • (pds [0, 0] u x - a.acc u x) := by
  have e (i j) : op.principal s i j = d * a.p.ell i j := by
    rw [ShellOp.principal, hp, mul_div_cancel₀ _ (mul_pos (hs i) (hs j)).ne']
  rw [acc_trace _ hu, ShellOp.apply, smul_sub, sub_eq_add_neg]
  congr 1
  · simp only [e, mul_smul, Finset.smul_sum]
  funext k
  rw [Pi.neg_apply, Pi.smul_apply, Coeff.lower, Fintype.sum_option]
  simp only [jet_some, show Wave.jet u (pd 0 u) x none = u x from rfl,
    hi, hn, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  simp only [neg_add_rev, ← Finset.sum_neg_distrib]
  have cancel (i) (a : ℝ) : -d / s i * a * s i = -d * a := by
    rw [mul_right_comm, div_mul_cancel₀ _ (hs i).ne']
  simp only [cancel]
  simp only [neg_mul, mul_assoc]

private theorem unc_time (y : X 4) : (changeJet (uncom focus b τc) y).time :=
  changeJet_time ((uncom_reg _ _ _ _).diff le_top) (.of_forall fun _ => time_uncom ..)

omit [DecidableEq ι] in
private theorem apply_smul (op : ShellOp ι) (s : X 4) (c : ℝ) :
    (c • op).apply s u x = c • op.apply s u x := by
  unfold ShellOp.apply ShellOp.principal
  rw [smul_add]
  congr 1
  · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, ← mul_smul]
    simp_rw [mul_left_comm c]
  · funext k
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

-- end internal

/-- Exact application of the scaled operator. -/
theorem scaledOp_apply (hu : CAt 2 u (com focus b τc x)) :
    let d := depth b τc (x 0)
    let y := com focus b τc x
    (scaledOp b τc L x).apply (sVec b d) (u ∘ com focus b τc) x =
      d • (pds [0, 0] u y - (L y).acc u y) := /-impl-/ by
  intro d y
  let w := u ∘ com focus b τc
  let φ := uncom focus b τc
  have hy : φ y = x := uncom_com ..
  have hr : CAt 2 w x := hu.chain ((com_reg _ _ _ _).lower le_top)
  rw [normalized ((L y).pull (changeJet φ y)) hr
    (s_pos b (depth_pos ..)) d _ (fun _ _ => rfl) rfl (fun _ => rfl)]
  have eq := trace_pull (L y) (u := w) (x := y) (φ := φ) (hy.symm ▸ hr)
    ((uncom_reg _ _ _ _).lower le_top) (unc_time ..)
  rw [hy, show w ∘ φ = u by ext; simp [w, φ]] at eq
  rw [eq]

theorem shellOp_apply (hu : CAt 2 u (com focus b τc x)) :
    let d := depth b τc (x 0)
    let y := com focus b τc x
    (shellOp b τc L A x).apply (sVec b d) (u ∘ com focus b τc) x =
      (d / crossCoeff (A (x 0))) • (pds [0, 0] u y - (L y).acc u y) := /-impl-/ by
  dsimp only
  rw [shellOp, apply_smul, scaledOp_apply _ _ _ hu, ← mul_smul, ← div_eq_inv_mul]

end

-- begin internal

/-! ## Exact formula -/

namespace Splitting
open scoped Entries PD
variable (b : Rates) (τ : ℝ) (y : X 4)

/- Formulae for the first and second derivatives of `uncom`.
Λ is the spatial inverse dilation; B the rates. -/

private def Λ (i : Fin 3) := depth b τ (y 0) ^ (-wt b i)

private def B (i : Fin 3) := b.κ * wt b i

-- Spatial velocity at aligned point.

private def V (i : Fin 3) := B b i * (y i.succ - focus i)

private theorem row_succ (i : Fin 3) (j : Fin 4) :
    jac (uncom focus b τ) y i.succ j = Λ b τ y i * (e i.succ j - V b y i * e 0 j) := by
  have h := jac_uncom b τ (uncom focus b τ y)
  simp only [tangent, com_uncom, time_uncom] at h
  have r : b.κ • (wt b * (X.tail y - focus)) = V b y := funext fun _ => (mul_assoc ..).symm
  have slip : Wedge.slip (V b y) i j = e i.succ j - V b y i * e 0 j := by
    induction j using Fin.cases <;> simp [Wedge.slip, axis_pi, e, Pi.single_apply]
  simp only [h, r, dual, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, slip,
    width_eq b (depth_pos ..), Λ, Real.rpow_neg (depth_pos ..).le]
  have := (s_pos b (depth_pos b τ (y 0)) i.succ).ne'
  rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ this, one_mul]

private theorem hess_pd (i k j : Fin 4) :
    (changeJet (uncom focus b τ) y).2 k i j = pd k (fun z => jac (uncom focus b τ) z i j) y := by
  have hr : CAt 1 (jac (uncom focus b τ)) y := jac_reg ((uncom_reg _ _ _ _).lower le_top)
  rw [pd_apply _ (f := fun z => jac (uncom focus b τ) z i) (by fun_prop), pd_apply _ hr.diff1]
  rfl

private theorem row_time : jac (uncom focus b τ) y 0 = e 0 := by
  have h := unc_time b τ y
  unfold Change.time changeJet at h
  dsimp only at h
  rw [h]; entries (defs := [Frames.e])

private theorem tr_time (p : WP) : (changeJet (uncom focus b τ) y).tr p 0 = 0 := by
  simp [Change.tr, hess_pd, row_time]

private theorem hess_succ (i : Fin 3) (k j : Fin 4) :
    (changeJet (uncom focus b τ) y).2 k i.succ j = Λ b τ y i * B b i *
      (V b y i * e 0 k * e 0 j - e i.succ k * e 0 j - e 0 k * e i.succ j) := by
  rw [hess_pd]
  simp only [row_succ, Λ, V, B, depth_rpow]
  pdiff
  have δ (a i : Fin 4) : axis (X 4) a i = e i a := by
    simp only [axis_pi, Frames.e, Pi.single_apply, eq_comm]
  simp only [δ]
  ring

private theorem tr_succ (p : WP) (i : Fin 3) :
    (changeJet (uncom focus b τ) y).tr p i.succ =
      Λ b τ y i * B b i * (V b y i - 2 * p.ell 0 i.succ) := by
  have e0 : p.ell 0 0 = 1 := rfl
  have e1 : p.ell i.succ 0 = p.ell 0 i.succ := by simp [WP.ell]
  unfold Change.tr
  simp only [hess_succ, mul_sub, Finset.sum_sub_distrib]
  simp [Frames.e, Pi.single_apply, e0, e1]
  ring

variable [DecidableEq ι]

private theorem pull_time (a : Coeff ι) :
    (a.pull (changeJet (uncom focus b τ) y)).low (some 0) = a.low (some 0) := by
  ext k j
  change (∑ z, jac (uncom focus b τ) y 0 z * a.low (some z) k j) -
      (if k = j then (changeJet (uncom focus b τ) y).tr a.p 0 else 0) = _
  simp [tr_time, row_time, Frames.e, Pi.single_apply]

/-- Pair of aligned `ell` and lower coefficients. Uses only the ambient
vector space of `ShellOp`, not its frame or sign convention. -/
private def bundle (a : Coeff ι) : ShellOp ι := (a.p.ell, a.low)

private def diag (i : Fin 3) (k j : ι) : ℝ := if k = j then B b i else 0

private def column (w : ShellOp ι) (i : Fin 3) (k j : ι) : ℝ :=
  -(w.2 (some i.succ) k j) - 2 * diag b i k j * w.1 0 i.succ

private theorem pull_succ (a : Coeff ι) (i : Fin 3) (k j : ι) :
    (a.pull (changeJet (uncom focus b τ) y)).low (some i.succ) k j =
    -(Λ b τ y i) * (column b (bundle a) i k j +
      V b y i * (a.low (some 0) k j + diag b i k j)) := by
  change (∑ z, jac (uncom focus b τ) y i.succ z * a.low (some z) k j) -
      (if k = j then (changeJet (uncom focus b τ) y).tr a.p i.succ else 0) = _
  simp [column, bundle, diag, row_succ, tr_succ, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Frames.e, Pi.single_apply]
  split_ifs <;> ring

variable (x : X 4) (L : LinearEq ι)

/-- Spatial first-order coefficients: factor d/width; terms involving
velocity vanish in the model; remaining expression `column`. -/
private theorem low_succ (i : Fin 3) (k j : ι) :
    let d := depth b τ (x 0)
    let a := L (com focus b τ x)
    (scaledOp b τ L x).2 (some i.succ) k j =
      d / width d i * (column b (bundle a) i k j +
        tangent b τ x i * (a.low (some 0) k j + diag b i k j)) := by
  intro d a
  change (-d / sVec b d i.succ) * ((a.pull _).low _ k j) = _
  have v : tangent b τ x i = V b (com focus b τ x) i := (mul_assoc ..).symm
  rw [pull_succ, v, width_eq b (depth_pos ..), Λ, time_com,
    Real.rpow_neg (depth_pos ..).le]
  dsimp only [d]
  ring

private abbrev Low (ι : Type) := Option (Fin 4) → ι → ι → ℝ

private def ind (w : ShellOp ι) : Low ι := fun r k j =>
  if r = some 1 then column b w 0 k j else 0

variable [Fintype ι]

/-- Retain principal blocks, and just the vertical column of the
lower coefficients (including the indicial contribution). -/
private def lead : ShellOp ι →L[ℝ] ShellOp ι :=
  LinearMap.toContinuousLinearMap
    { toFun w := (covModel w.1, ind b w)
      map_add' := by
        intro v w
        refine Prod.ext (map_add modelL v.1 w.1) ?_
        funext r k j
        simp [ind, column]; split_ifs <;> ring
      map_smul' := by
        intro c w
        refine Prod.ext (map_smul modelL c w.1) ?_
        funext r k j
        simp [ind, column]; split_ifs <;> ring }

/-- Remaining lower coefficients. Gain √d everywhere except in the
vertical column, where there is instead a factor of chart velocity. -/
private def tailLow (d : ℝ) (v : X 3) (w : ShellOp ι) : Low ι
  | none => -d • w.2 none
  | some r => Fin.cases (-d • w.2 (some 0)) (fun i k j =>
      let a := v i * (w.2 (some 0) k j + diag b i k j)
      if i = 0 then a else rt d * (column b w i k j + a)) r

omit [Fintype ι] in
private theorem principal :
    (scaledOp b τ L x).1 =
      Frames.con (depth b τ (x 0)) (tangent b τ x) (L (com focus b τ x)).p.ell := by
  funext i j
  change depth b τ (x 0) *
    ((L _).p.pull (changeJet (uncom focus b τ) _)).ell i j / _ = _
  rw [WP.pull_ell _ (unc_time ..), con_com]
  rfl

omit [Fintype ι] in
private theorem tail_eq :
    let w := bundle (L (com focus b τ x))
    (scaledOp b τ L x).2 - ind b w =
      tailLow b (depth b τ (x 0)) (tangent b τ x) w := by
  intro w
  funext r k j
  simp only [Pi.sub_apply, ind]
  rcases r with _ | j'
  · rw [ite_eq_right (by decide), sub_zero]; rfl
  induction j' using Fin.cases with
  | zero =>
    rw [ite_eq_right (by decide), sub_zero]
    simp [scaledOp, tailLow, w, bundle, pull_time, sVec]
  | succ i =>
    simp only [low_succ, tailLow, Fin.cases_succ]
    induction i using Fin.cases with
    | zero =>
      simp [width, (depth_pos ..).ne', w, bundle]
    | succ i =>
      have r := rt_sq (depth_pos b τ (x 0))
      have p := rt_pos (depth_pos b τ (x 0))
      rw [ite_eq_right (by fin_cases i <;> decide), ite_eq_right i.succ_ne_zero, sub_zero,
        width, X.cons_succ, (div_eq_iff p.ne').mpr r.symm]
      rfl

private theorem model_eq (a : Coeff ι) (ha : crossCoeff a ≠ 0) :
    ShellOp.model (modelA a) (indicial b a) =
      (crossCoeff a)⁻¹ • lead b (bundle a) := by
  change _ = _ • ((covModel a.p.ell, ind b (bundle a)) : ShellOp ι)
  rw [cross_eq] at ha
  have z : a.p.ell 0 1 ≠ 0 := right_ne_zero_of_mul ha
  unfold modelA ShellOp.model
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, cross_eq]
    have e : a.p.ell 1 0 = a.p.ell 0 1 := rfl
    have e' : (a.p.ell 0 1)⁻¹ * a.p.ell 1 0 = 1 := inv_mul_cancel₀ z
    entries (defs := [covModel]) [z, e, e']
  · funext r k j
    by_cases h : r = some 1
    · subst r
      simp [ind, column, diag, bundle, B, indicial, cross_eq]
      split_ifs <;> field_simp <;> ring
    · simp [h, ind]

end Splitting
open Splitting

-- end internal

variable [Fintype ι]

/-! ## Symbol estimates on the shell -/

namespace Shell
open scoped Dominance Est

variable {n : ℕ} {T : Shell n} (hT : T.Ok)
variable {g g₀ : ℋ (X n → GField)}
variable {L : ℋ (X n → LinearEq ι)} {A : ℋ (X n → ℝ → Coeff ι)}
include hT

-- begin internal

open Meter Gauge
open scoped EstAuto

section
omit [Fintype ι] hT

private def orig (T : Shell n) (L : ℋ (X n → LinearEq ι)) : ℋ (Inputs n → Coeff ι) :=
  fun z => L z.1 (com focus T.b T.τc z.2)

private def seed (_T : Shell n) (A : ℋ (X n → ℝ → Coeff ι)) : ℋ (Inputs n → Coeff ι) :=
  fun z => A z.1 (z.2 0)

private def operation [DecidableEq ι] (T : Shell n) (L : ℋ (X n → LinearEq ι)) :
    ℋ (Inputs n → ShellOp ι) :=
  fun z => scaledOp T.b T.τc (L z.1) z.2

private theorem eq_orig (hp : T.Principal g L) :
    Ev (∀ᶠ z in 𝓝 T.fm.x, (T.orig L z).p = wpOf (T.point (fun _ => g) false z)) := by
  evt [hp] with h
  have ct : ContinuousAt (fun z => (z.1, T.map z.2)) T.fm.x :=
    continuousAt_fst.prodMk ((com_reg _ _ _ _).continuousAt.comp continuousAt_snd)
  exact ct.eventually h

/-- Aligned coefficients seen at event with the actual metric.
Pairs with `Splitting.bundle` via `Principal`. -/
private def signal (T : Shell n) (g : ℋ (X n → GField)) (L : ℋ (X n → LinearEq ι)) :
    ℋ (Inputs n → ShellOp ι) :=
  fun z => ((wpOf (T.point (fun _ => g) false z)).ell, (T.orig L z).low)

end

private theorem sym_tail [DecidableEq ι] {s : ℋ ℝ} (hs : T.G.Dom (1 : ℋ ℝ) s)
    {w : ℋ (Inputs n → ShellOp ι)} (hw : T.fm.S w s) :
    T.fm.S (fun z => tailLow T.b (T.dep z) (T.vel z) (w z)) (T.gain * s) := by
  have h1 : T.G.Dom T.d T.gain := by dominance! only [hT.sizes]
  have h2 : T.G.Dom (rt T.d) T.gain := by unfold rt; dominance! only [hT.sizes]
  have h3 := hT.gain
  have hv := (hT.vel_gain (s := 1)).single false
  have hr := (hT.root_power (s := 1)).single false
  have hd := (hT.dep (s := 1)).single false
  refine Sym.pi fun r => ?_
  rcases r with _ | j
  · simp only [tailLow]; est
  induction j using Fin.cases with
  | zero => simp only [tailLow, Fin.cases_zero]; est
  | succ i =>
    simp only [tailLow, Fin.cases_succ, column]
    split_ifs <;> est

/-- The raw coefficients split as the linear leading expression at the
signal, plus gaining error. -/
private theorem Pass.split [DecidableEq ι] (hg : T.Pass 0 g)
    (hp : T.Principal g L) {s : ℋ ℝ} (hs : T.G.Dom (1 : ℋ ℝ) s)
    (hl : T.fm.S (fun z => (T.orig L z).low) s) :
    T.fm.S (T.signal g L) s ∧
    T.fm.S (fun z => T.operation L z - lead T.b (T.signal g L z)) (T.gain * s) := by
  let pair : ℋ (Two n) := fun _ => g
  have hw : T.fm.S (T.signal g L) s :=
    ((hg.check.ell.single false).mono hs).prodMk hl
  refine ⟨hw, ?_⟩
  have cr : T.G.Dom T.gain (T.gain * s) := by dominance only [hs]
  have principal : T.fm.S
      (fun z => T.con pair false z - covModel (T.signal g L z).1)
      (T.gain * s) :=
    ((hg.check.con_error hT).single false).mono cr
  refine (principal.prodMk (sym_tail hT hs hw)).congr ?_
  evt [eq_orig hp] with e
  filter_upwards [e] with z hz
  have he : bundle (T.orig L z) = T.signal g L z := by rw [bundle, hz]; rfl
  have hv : tangent T.b T.τc z.2 = T.vel z := tangent_eq _ hT.rates.pos.ne' _ _
  refine Prod.ext ?_ ?_
  · unfold operation
    rw [Prod.fst_sub, Splitting.principal, hv]
    unfold orig at hz
    rw [hz]; rfl
  · rw [← he, ← hv]
    exact tail_eq ..

-- end internal

/-- Raw operator estimate. Size of lower coefficients free, at least one. -/
theorem Pass.scaledOp [DecidableEq ι] (hg : T.Pass 0 g)
    (hp : T.Principal g L)
    {s : ℋ ℝ} (hs : T.G.Dom (1 : ℋ ℝ) s)
    (hl : T.FieldSym (fun p x => (L p (T.map x)).low) s) :
    T.FieldSym (fun p => Wedge.scaledOp T.b T.τc (L p)) s := /-impl-/ by
  change T.fm.S (T.operation L) s
  obtain ⟨w, r⟩ := hg.split hT hp hs hl
  have h : T.G.Dom (T.gain * s) s := by dominance! only [hT.gain]
  simpa using (r.mono h).add (w.clm (lead T.b))

/-- Spatial principal size also before the dual-frame transformation. -/
theorem Pass.raw_ell (hg : T.Pass 0 g) (i j : Fin 3) :
    T.FieldSym (fun p x => (wpOf (g p (T.map x))).ell i.succ j.succ)
      (T.d ^ (wt T.b i + wt T.b j - 1)) := /-impl-/ by
  exact (hg.check.spatial hT i j).single false

/-! ## Freezing to leading order -/

namespace WaveInput

variable (hw : T.WaveInput g g₀ L A)
include hw

-- begin internal

omit hT hw in
private theorem axial_cross {m : Mat 4} (h : Axial m) :
    0 < 2 * (wpOf m).ell 0 1 := by
  have p := axialE_pos h.temporal
  rw [axialE, show contact m 0 = 0 from congrFun h.zero 0, sub_zero] at p
  exact mul_pos (by norm_num) p

omit hT hw in
private theorem axial_pos {m : Mat 4} (h : Axial m) :
    Mat.PosDef ((2 * (wpOf m).ell 0 1)⁻¹ • -wing (wpOf m).ell) :=
  (wing_ell_pos h.temporal h.zero).smul (inv_pos.mpr (axial_cross h))

-- end internal

set_option linter.unusedSectionVars false in -- hT retained for API
/-- Axis positivity and angular model positive definiteness. -/
theorem positive :
    Ev (0 < crossCoeff (A T.p (T.x 0)) ∧ (modelA (A T.p (T.x 0))).PosDef) ∧
      ordinary.Dom (1 : ℋ ℝ) (crossCoeff (A T.p (T.x 0))) ∧
      ordinary.Dom (modelA (A T.p (T.x 0))).inv 1 := /-impl-/ by
  have eq : Ev ((A T.p (T.x 0)).p = wpOf (g₀ T.p T.root)) := by
    evt [hw.axis] with h; exact h.self_of_nhds
  have model (a : Coeff ι) : modelA a = (crossCoeff a)⁻¹ • -wing a.p.ell := by
    ext; simp [modelA, wing, div_eq_inv_mul]
  simp only [model, cross_eq]
  constructor
  · evt [hw.metric.main.axial, eq] with h e
    rw [e]
    exact ⟨axial_cross h, axial_pos h⟩
  obtain ⟨m, cv, h⟩ := hw.metric.main.limit
  have ce : Cv (A T.p (T.x 0)).p.ell (wpOf m).ell := by
    refine (cv.post (ell_reg h.temporal).continuousAt).congr_ev ?_
    evt [eq] with e; rw [e]
  have cc : Cv (2 * (A T.p (T.x 0)).p.ell 0 1) (2 * (wpOf m).ell 0 1) :=
    cv_const.mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ce 0) 1)
  have wing' : Cv (wing (A T.p (T.x 0)).p.ell) (wing (wpOf m).ell) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun _ =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ce _) _
  have p := (axial_cross h).ne'
  have u := (cc.inv₀ p).smul wing'.neg
  exact ⟨cc.lower_dom p, (Cv.post u (Mat.continuousAt_inv (axial_pos h).det)).dom⟩

-- begin internal

omit hT in
private theorem ell : T.clock.S (fun z => (A z.1 z.2).p.ell) 1 := by
  obtain ⟨m, cv, h⟩ := hw.metric.main.limit
  have ms : T.clock.S (fun z => g₀ z.1 (X.cons z.2 focus)) 1 := hw.metric.main.regular.time
  refine (Poised.smooth ms ⟨m, cv, ell_reg h.temporal⟩).congr ?_
  evt [hw.axis] with e
  filter_upwards [e] with z hz using congrArg WP.ell hz

-- end internal

set_option linter.unusedSectionVars false in -- hT retained for API
theorem cross : T.TimeSym (fun p t => crossCoeff (A p t)) 1 := /-impl-/ by
  unfold TimeSym Function.uncurry
  simp only [cross_eq]
  have := hw.ell
  est

theorem inv_cross : T.TimeSym (fun p t => (crossCoeff (A p t))⁻¹) 1 := /-impl-/ by
  obtain ⟨p, c, -⟩ := hw.positive hT
  simpa using! (hw.cross hT).inv (by
    exact c.of_ordinary.trans (.of_le (by evt []; simp)))
    (by evt [p] with h; exact h.1.ne')

theorem modelA : T.TimeSym (fun p t => Wedge.modelA (A p t)) 1 := /-impl-/ by
  have hi := hw.inv_cross hT
  unfold TimeSym Function.uncurry at hi ⊢
  have := hw.ell
  unfold Wedge.modelA
  simp only [div_eq_inv_mul]
  est

variable [DecidableEq ι]

theorem indicial : T.TimeSym (fun p t => Source.indicial T.b (A p t)) 1 := /-impl-/ by
  have hi := hw.inv_cross hT
  have hl := hw.low
  unfold TimeSym Function.uncurry at hi hl ⊢
  unfold Source.indicial
  est

theorem symm :
    Ev (let op := shellOp T.b T.τc (L T.p) (A T.p) T.x
        op.1.Symm ∧ 0 < op.1 0 0) := /-impl-/ by
  evt [(hw.positive hT).1, hw.principal, hw.metric.precision.tame.temporal] with p e h
  dsimp only
  unfold shellOp
  have eq : (L T.p (com focus T.b T.τc T.x)).p = wpOf (g T.p T.y) := e.self_of_nhds
  rw [Prod.smul_fst, Splitting.principal, eq]
  constructor
  · exact ((h.self_of_nhds.wpOf_good.ell_symm.pull _).smul _).smul _
  · rw [Pi.smul_apply, Pi.smul_apply, con_tt]
    exact mul_pos (inv_pos.mpr p.1) (depth_pos ..)

-- begin internal

/-- Freeze in `Pass.split` using linearity and signal–seed closeness. -/
private theorem raw :
    T.fm.S (fun z => T.operation L z - lead T.b (bundle (T.seed A z))) T.gain := by
  have dl : T.fm.S (fun z => (T.orig L z).low - (T.seed A z).low) T.gain := hw.error
  have de : T.fm.S (fun z => (T.signal g L z).1 - (T.seed A z).p.ell) T.gain := by
    refine ((hw.metric.toMatch.ell_advance hT).single false).congr ?_
    evt [hw.axis] with h
    have c : ContinuousAt (fun z => (z.1, z.2 0)) T.fm.x := by fun_prop
    filter_upwards [c.eventually h] with z hz
    rw [seed, hz]
    rfl
  have diff : T.fm.S (fun z => T.signal g L z - bundle (T.seed A z)) T.gain :=
    de.prodMk dl
  have la : T.fm.S (fun z => (T.seed A z).low) 1 := TimeSym.field hw.low hT
  have lo : T.fm.S (fun z => (T.orig L z).low) 1 := by simpa using (dl.mono hT.gain).add la
  have tail := ((hw.metric.pass hT).split hT hw.principal Dom.refl lo).2
  simp only [mul_one] at tail
  simpa using tail.add (diff.clm (lead T.b))

-- end internal

/-- The error from the leading operator gains. -/
theorem approx :
    T.FieldSym (fun p x =>
      let a := A p (x 0)
      shellOp T.b T.τc (L p) (A p) x -
        ShellOp.model (Wedge.modelA a) (Source.indicial T.b a)) T.gain := /-impl-/ by
  have cr : T.fm.S (fun z => crossCoeff (T.seed A z)) 1 :=
    TimeSym.field (hw.cross hT) hT
  have ci : T.fm.S (fun z => (crossCoeff (T.seed A z))⁻¹) 1 :=
    TimeSym.field (hw.inv_cross hT) hT
  have e := ci.smul (hw.raw hT)
  simp only [one_mul] at e
  refine e.congr ?_
  evt [cr.uc.continuous, (hw.positive hT).1] with c p
  filter_upwards [c.eventually_ne p.1.ne'] with z hz
  change crossCoeff (A z.1 (z.2 0)) ≠ 0 at hz
  dsimp only [Function.uncurry, shellOp]
  rw [model_eq _ _ hz, smul_sub]
  rfl

end WaveInput

end Shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
