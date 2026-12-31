module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverSettlement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.Spot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Recovering the missing rows and the initial defect

Two contraction arguments for defect:

* Remaining metric-wave errors. Bianchi controls the angular
  oscillation of a divergence; this controls the angular derivative
  of defect, the leading term. The comparison pair here is between
  the full divergence and a model keeping only the leading symbol
  at the host metric. Use a power saving on their difference to
  bootstrap at each point.
* The defect part of the metric field on the initial face, via the
  tension relation there (using fading).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public noncomputable section

open scoped Dominance Est

open ER Filter Topology

open Phase

variable {P ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

variable {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)} {b : ℋ (P → Incoming)}
  {q : ℋ (P → State)} {x : ℋ (X 4)} {j : ℕ}

local notation "A" => (Fuse T p x)
local notation "ℓ" => (T.s.ℓ)
local notation "R" => (T.R)
local notation "d" => (T.s.dep x)
local notation "W" => (T.s.W R x)
local notation "F" => (fee T)

local notation "D" => (purse T x j)
local notation "Pu" => (pRad T x j)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : ℋ ℝ}

local notation "M" => (Match T p x)
local notation "Q" => (alternatives q)

lemma negl_loop {K : Scale} {r c : ℋ ℝ} (hc : ¬ K.Lo 0 c) (h : ¬ K.Negl r) :
    ∃ n : ℕ, K.g.Dom (c ^ n) r := by
  obtain ⟨e, he⟩ := Scale.not_negl_iff.mp h
  obtain ⟨u, hu, hb⟩ := Scale.not_lo_iff.mp hc
  obtain ⟨n, hn⟩ := exists_nat_gt (e / u)
  have hnu := (div_lt_iff_of_neg hu).mp hn
  exact ⟨n, by dominance only [he, hb, hnu]⟩

namespace Ash

variable {f : ℋ (P → CirclePt → E)}

lemma shrink (v : T.Valid) (h : (A).J f a)
    (step : ∀ (k : ℋ ℝ), ¬ T.K.Negl k → (A).J f (a*k) → (A).J f (a*k/R)) :
    Ash T p x f a := by
  intro k hk
  have hc : ¬ T.K.Lo 0 R⁻¹ := by dominance only [v.sep]
  obtain ⟨n, hn⟩ := negl_loop hc hk
  have hi (m : ℕ) : (A).J f (a * R⁻¹ ^ m) := by
    induction m with
    | zero => exact h.mono (by dominance only)
    | succ m ih => exact (step _ (by dominance only [v.sep]) ih).mono (by dominance only)
  exact (hi n).mono (by dominance only [hn])

end Ash

/-! ## Recovering the missing metric rows

Suppose at a fixed point that we have the following negligible:

* mean of met;
* TT and gauge projections of the oscillation of met;
* oscillation of cw.

We recover negligible met including defect by the divergence identity.
We work locally only, in the fused class at one spot.
-/

/-! ### Leading part in divergence -/

section
variable (s : Span) (g : Tube)

/-- Leading angular piece of dD. -/
def peak (u : CirclePt → E) (z : CirclePt) (i : Fin 4) :=
  ∑ k, (g.frm z.1).inv k i • fast s g u z k

lemma dD_tail {z : CirclePt} (hr : Tube.Regular s g z.1)
    (u : CirclePt → E) (i : Fin 4) :
    g.dD s u z i - peak s g u z i =
      ∑ k, (g.frm z.1).inv k i • (g.eD s u z - fast s g u z) k := by
  have hM : Mat.mm (g.djFrame s z.1) (g.frm z.1).inv = g.dj s z.1 := by
    rw [Tube.djFrame, Mat.mm_assoc, Mat.mm_inv hr.point.frame_det, Mat.mm_one]
  simp only [peak, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  rw [sub_left_inj]
  simp only [Tube.eD, Tube.applyCols, hM]
  rfl

def highFreq (y : X 4) :=
  (g.frm y).inv.tp.mv (Pi.single 0 (fastCoef s g y))

lemma peak_eq (u : CirclePt → E) (z : CirclePt) (i : Fin 4) :
    peak s g u z i = highFreq s g z.1 i • spin u z := by
  simp only [peak, fast, highFreq, Mat.mv, Mat.tp, Pi.single_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · rw [mul_smul]
  · rw [smul_zero, mul_zero, zero_smul]

/-- Background trace reversal and insertion. -/
def reverseMap (y : X 4) : Ten ℝ →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun v := Raw.rev (g.G' y 0) (g.U' y 0) ((s.dep y)⁻¹ • g.put y v)
    map_add' := by intros; rw [map_add, smul_add, (Raw.rev_linear ..).map_add]
    map_smul' := by intros; rw [map_smul, smul_comm, (Raw.rev_linear ..).map_smul]; rfl }

def reverse (u : CirclePt → Ten ℝ) (z : CirclePt) :=
  reverseMap s g z.1 (u z)

lemma reverse_spin {u : CirclePt → Ten ℝ} {z : CirclePt} (hu : CAt 1 u z)
    (hr : CAt 1 (reverse s g u) z) :
    spin (reverse s g u) z = reverseMap s g z.1 (spin u z) :=
  (spin_deriv hr).unique ((reverseMap s g z.1).hasFDerivAt.comp_hasDerivAt _ (spin_deriv hu))

lemma div_null_connection (u v : Ten ℝ) (w : GradTen) :
    Raw.div u 0 v w = Raw.div u 0 0 w := by
  funext
  simp only [Raw.div, Pi.zero_apply, show unpack (0 : Ten ℝ) = 0 from rfl, zero_mul]

lemma divergence_peak {u : CirclePt → Ten ℝ} {z : CirclePt}
    (h : Tube.Regular s g z.1) (hu : CAt 1 u z) (hr : CAt 1 (reverse s g u) z) :
    tie s g z.1 (Raw.div (g.U' z.1 0) 0 (reverse s g u z)
      (peak s g (reverse s g u) z)) = -(fastCoef s g z.1 • whirl u z) := by
  have hi : Raw.IsInv (g.host z.1) (g.inv z.1) := invTen_isInv h.point.metric
  rw [div_null_connection, funext (peak_eq s g _ z), reverse_spin s g hu hr]
  change s.dep z.1 • (g.frm z.1).tp.mv (Raw.div _ _ _ (fun i => _ •
    Raw.rev (g.G' z.1 0) (g.U' z.1 0) ((s.dep z.1)⁻¹ • g.put z.1 (spin u z)))) = _
  rw [Tube.U'_zero, Tube.G'_zero]
  rw [symbol_rev hi, ← symC_inFrame h.point.frame_det, h.point.inFrame_inv,
    (inFrame_linear _).map_smul, h.point.inFrame_put, highFreq, ← Mat.mm_mv, ← Mat.tp_mm,
    Mat.inv_mm_self h.point.frame_det, Mat.tp_one, Mat.one_mv, symC_axis,
    defect_linear.map_smul, smul_comm (-_), smul_inv_smul₀ (s.dep_ne _), neg_smul,
    whirl, spin, spin, pd_clm _ _ hu.diff1]
  rfl

end

local notation "ε" => (ℓ ^ (0.6 : ℝ))

namespace Spot
variable [fι : Fintype ι] (S : Spot T p g b q x j)
include fι S

lemma peak_err {u : ℋ (P → CirclePt → E)} (h : (A).J u a) :
    (A).J (fun v z => (g v).dD T.s (u v) z - peak T.s (g v) (u v) z)
      (a * R^5 * W) := by
  intro t
  refine .arr fun i => ?_
  apply Box.J.near _ (((S.regular_around).spec t).mono fun h =>
    h.mono fun _ hr => dD_tail _ _ hr _ i)
  refine .total _ fun k _ => ?_
  apply ((((S.frm_inv (S.sky t)).proj k).proj i).smul ((S.eD_error h t).proj k)).mono
  dominance only [S.budget]

lemma peak_match {u : ℋ (Bool → P → CirclePt → E)} (h : M ε u a) :
    M ε (fork (fun v => (g v).dD T.s (u false v))
      (fun v => peak T.s (g v) (u true v))) (a * R / ℓ^2) := by
  refine .build false ((S.dD_bound (h.one false)).mono ?_) ?_ ?_
  · dominance only [S.budget]
  · refine (((S.dD_bound h.gap).mono ?_).add ((S.peak_err (h.one true)).mono ?_)).congr ?_
    · dominance only [S.budget]
    · dominance only [S.budget]
    evt [(h.one false).cat 1, (h.one true).cat 1] with h k
    filter_upwards [h, k] with z h k
    rw [dD_sub _ _ h k, sub_add_sub_cancel]
    rfl
  · dominance only [S.budget]

lemma Γ_pair :
    M ε (pairZero (fun v => (g v).connection T.s (q v).total)) ((ℓ^2)⁻¹) := by
  refine .build true Phase.J.zero (((S.connection_alt.one false).mono ?_).sub Phase.J.zero) ?_
  · dominance only [S.budget]
  · dominance only [S.budget]

end Spot

variable (T g q) in
def revAlt : ℋ (Bool → P → CirclePt → Ten ℝ) :=
  fun i v z =>
    Raw.rev ((g v).G' z.1 (Q i v z)) ((g v).U' z.1 (Q i v z))
      ((T.s.dep z.1)⁻¹ • (g v).put z.1 ((g v).met T.s (q v).toFields z))

local notation "met" => (fun v => Tube.met (g v) T.s (State.toFields (q v)))
local notation "rev" => (revAlt T g q)

namespace Spot
variable [fι : Fintype ι] (S : Spot T p g b q x j)
include fι S

lemma rev_match (h : (A).J met a) :
    M ε rev (R^6 * a / d) := by
  have hp : T.K.g.Dom Pu ε := by dominance only [S.budget]
  intro t
  unfold revAlt Box.Duo
  est_core [S.G_alt.rel hp t, S.U_alt.rel hp t, S.idep (S.sky t), S.put (S.sky t), h t]
  dominance only [S.budget]

lemma rev_full (h : (A).J met a) :
    (A).J (fun v => (g v).revMet T.s (q v).toFields) (R^6 * a / d) :=
  (S.rev_match h).one false

lemma recovery_err (h : (A).J met a) :
    (A).J (fun v z =>
      tie T.s (g v) z.1 ((g v).dop T.s (q v).total ((g v).revMet T.s (q v).toFields) z) +
      fastCoef T.s (g v) z.1 • whirl ((met) v) z)
      (a * ℓ ^ (-1.5 : ℝ)) := by
  have hp : T.K.g.Dom Pu ε := by dominance only [S.budget]
  let Γ := @pairZero _ _ (fun [Cur] v => (g v).connection T.s (q v).total)
  let w := @fork _ (fun [Cur] v => (g v).dD T.s ((rev) false v))
    (fun [Cur] v => peak T.s (g v) ((rev) true v))
  have hi : M ε (fun i v z =>
      Raw.div ((g v).U' z.1 (Q i v z)) (Γ i v z) ((rev) i v z) (w i v z))
      (R^9 * a / d / ℓ^2) := by
    intro t
    unfold Box.Duo Γ w
    est_core [S.U_alt.rel hp t, S.Γ_pair t, S.rev_match h t, S.peak_match (S.rev_match h) t]
    dominance only [S.budget]
  refine ((S.tied hi.gap).mono ?_).congr ?_
  · dominance only [S.budget]
  evt [S.regular_around, h.cat 1, ((S.rev_match h).one true).cat 1] with hr hm hv
  filter_upwards [hr, hm, hv] with z hr hm hv
  rw [map_sub]
  rw [← sub_neg_eq_add, ← divergence_peak _ _ hr hm hv]
  rfl

end Spot

/-! ### Recover via Bianchi -/

local notation "cw" => (fun v => Tube.cw (g v) T.s (q v))

lemma Spot.met_per (S : Spot T p g b q x j) : Ev (∀ v, Cyc.Per (met v)) := by
  evt [S.h_per] with h
  exact fun v => Tube.per_met _ _ (h v)

namespace Stem
variable [fι : Fintype ι] (S : Stem T p g b q x j)
include fι S

/-- Divergence, subtracting an explicit angular-constant term. -/
lemma divergence :
    Ash T p x (fun v z =>
      (g v).dop T.s (q v).total ((g v).revMet T.s (q v).toFields) z -
      Cyc.mean (cw v) z.1) (D / d) := by
  intro k hk
  refine (((S.cSolved x S.mem j hk).mono ?_).add
    ((S.cop (S.replacement.stash S.valid hk 5)).mono ?_)).congr ?_
  · dominance only [S.budget]
  · dominance only [S.budget]
  evt [S.regular_around, S.total.cat 3, S.valid_metric, S.rhs_full.cat 1,
    (S.rev_full S.met_bound).cat 1, S.tension.cat 2, S.c_add.cat 2] with h ht hv hr hm hu hc
  filter_upwards [h, ht, hv, hr, hm, hu, hc] with z h ht hv hr hm hu hc
  rw [h.recovery ht hv hr hm hu hc, add_sub_right_comm]
  rfl

omit fι in
lemma per_defect : Ev (∀ v, Cyc.Per (fun z => defectL (met v z))) := by
  evt [S.met_per] with h
  intro v y t
  exact congrArg _ (h v y t)

lemma dry :
    (A).Dry (fun v z => fastCoef T.s (g v) z.1 • whirl (met v) z) := by
  evt [(per_defect S), (S.met_bound.clm defectL).line (per_defect S) 2] with h hm
  filter_upwards [hm] with z hz
  exact ((tone_spin (h _) hz).smul (fastCoef T.s (g z.1) z.2)).congr (fun _ => rfl)

local notation "coarseBill" => (D / ℓ ^ 10)

lemma shrink_whirl (k : ℋ ℝ) (hk : ¬ T.K.Negl k) (hm : (A).J met (coarseBill * k)) :
    (A).J (fun v => whirl (met v)) (coarseBill * k / R) := by
  have ht : (A).J (fun v z => fastCoef T.s (g v) z.1 • whirl (met v) z)
      (coarseBill * k * ℓ ^ (-1.5 : ℝ)) := by
    refine S.dry.sharpen ((S.recovery_err hm).sub ((S.tied (S.divergence hk)).mono ?_))
      (fun v y => -tie T.s (g v) y (Cyc.mean (cw v) y)) ?_
    · dominance only [S.budget]
    evt []
    filter_upwards with z
    rw [map_sub]
    abel
  refine ((S.fast_inv_bound.lift.smul ht).mono ?_).congr ?_
  · unfold Span.lam
    dominance only [S.budget, S.valid.sep]
  evt [S.fast_nonzero] with hn
  filter_upwards [hn] with z hn
  rw [inv_smul_smul₀ hn]

lemma solved : Ash T p x met D := by
  have h : Ash T p x met coarseBill := by
    apply Ash.shrink S.valid S.met_bound
    intro k hk hm
    have hd := (hm.clm defectL).osc_of_spin (per_defect S) (S.shrink_whirl k hk hm)
    have hr : T.K.g.Dom (D * k) (coarseBill * k / R) := by dominance only [S.budget]
    have ht := ((S.ttSolved.2 x S.mem j hk).clm onlyTTL).mono hr
    have hg := ((S.gaugeSolved.2 x S.mem j hk).clm onlyGaugeL).mono hr
    refine (((ht.add hg).add (hd.clm onlyDefectL)).add ((S.mean_gone hk).lift.mono ?_)).congr ?_
    · dominance only [hr, S.twice]
    evt [(hm.cont S.met_per).lift] with hc
    filter_upwards [hc] with z hz
    simp only [Cyc.osc, Cyc.mean_clm hz, ← map_sub]
    exact ((congrArg (· + _) (ten_split _)).trans (sub_add_cancel ..)).symm
  intro k hk
  exact (h.stash S.valid hk 10).mono (by dominance only)

lemma residual (n : ℕ) :
    (Core T p x).J (fun v => (g v).residWave T.s (q v).toFields)
      (T.s.dt (x 3) / d * T.K.val ^ (-(n : ℤ))) := by
  apply fuse_core S.valid S.mem
  have hn : ¬ T.K.Negl (T.K.val ^ (-(n : ℤ))) := by dominance only
  intro t
  apply Box.J.near _ (show Ev (∀ᶠ z in _, _ = _) from
    (((S.regular_around).spec t).and (S.ν'_inv.1.spec t)).mono fun h =>
      (h.1.and h.2).mono fun _ hz => hz.1.resid_eq hz.2)
  unfold Box.J
  est_core [S.ν'_inv.2 t, S.idep (S.sky t), S.put (S.sky t), S.solved.stash S.valid hn 1 t]
  unfold purse
  dominance +defeq only [S.budget, purse_aux S.valid S.mem]

end Stem

local notation "lo" => (T.s.lo)
local notation "dtLo" => (T.s.dt lo)

open ER.Raw

/-! ## Initial face

At the early end, the fading hypotheses leave only the one-dimensional
derivative in the Lorenz operator seen by the tension constraint.
First the lower-order constraint error becomes negligible (the most
delicate term is frozen slope change; each product of dj and a "put"
derivative has a fading factor). Then negligible constraint at the
fixed point implies negligible one-dimensional derivative of defect.
Within that derivative, the phase derivative dominates by a power;
recover negligible defect itself using periodicity and zero mean.
-/

private lemma pd_put {s : Span} {g : Tube} {x : X 4}
    (reg : Tube.Regular s g x) (hf : CAt 1 g.frm x)
    (hi : CAt 1 (fun y => (g.frm y).inv) x)
    (i : Fin 4) (v : Ten ℝ) :
    let n := (g.frm x).inv
    let m := (g.frm x).dInv (pd i g.frm x)
    pd i g.put x v = pack (m.tp.mm (Mat.mm (unpack v) n) + n.tp.mm (Mat.mm (unpack v) m)) := by
  have he (y) : unpack (g.put y v) = Mat.pull (unpack v) (g.frm y).inv := by
    rw [Tube.put_eq]
    exact unpack_inFrame ..
  have h := congrArg (fun r => pd i r x) (funext he)
  rw [pd_pull _ (differentiableAt_const _) hi.diff1, pd_mat_inv _ hf.diff1 reg.point.frame_det,
    pd_const, Mat.zero_pull, zero_add,
    pd_unpack,
    pd_eval _ (reg.put.diff (by decide)) (differentiableAt_const _), pd_const, map_zero, add_zero] at h
  rw [← pack_unpack (pd i g.put x v)]
  exact congrArg pack h

namespace Spot

variable (S : Spot T p g b q x j) (early : Ev (x 3 = T.s.lo)) {k : ℋ ℝ}
include S early

lemma deep_lo : T.K.Negl d :=
  S.valid.good.lo_deep.congr (early.mono fun h => congrArg _ h.symm)

lemma fades {u : ℋ (P → X 4 → E)} (h : T.Fades p u) (hk : ¬ T.K.Negl k) :
    (A).Base u k := by
  obtain ⟨n, hn⟩ := negl_base hk
  apply Box.J.thin _ hn
  apply (h x S.mem early n).cost
  rintro (i|i)
  · exact Gauge.Dom.refl
  · exact (S.valid.caps S.at_time i).2.2.2.1

lemma djFrame_fade (i m) (h : ¬ (i = 0 ∧ m = 0)) (hk : ¬ T.K.Negl k) :
    (A).Base (fun v y => (g v).djFrame T.s y i m) k :=
  S.fades early (S.geo.fades_dj i m h) hk

lemma dj_fade (i) (hi : i ≠ 0) (hk : ¬ T.K.Negl k) :
    (A).Base (fun v y => (g v).dj T.s y i) k := by
  have h : (A).Base (fun v y => (g v).djFrame T.s y i) (k*ℓ) :=
    Box.J.arr fun m => S.djFrame_fade early i m (mt And.left hi)
      (by dominance only [S.horizon, hk])
  have hr : (A).Base (fun v y =>
      ((g v).frm y).inv.tp.mv ((g v).djFrame T.s y i)) k := by
    unfold Phase.Base Box.J
    est_core [S.frm_inv S.ground]
    dominance only [S.basic]
  refine hr.congr ?_
  evt [S.regular_base] with hk
  filter_upwards [hk] with z hz
  rw [Tube.djFrame_eq, ← Mat.mm_mv, ← Mat.tp_mm, Mat.mm_inv hz.point.frame_det,
    Mat.tp_one, Mat.one_mv]

lemma pd_put_fade (hk : ¬ T.K.Negl k) :
    (A).Base (fun v => pd 0 (g v).put) k := by
  have hf : (A).Base (fun v => (g v).frm) F := S.frm S.ground
  have hi : (A).Base (fun v y => ((g v).frm y).inv) F := S.frm_inv S.ground
  have hp : (A).Base (fun v => pd 0 (g v).frm) (k*ℓ) :=
    S.fades early S.geo.fades_frm (by dominance only [hk, S.horizon])
  apply Box.j_clm
  intro e
  have h : (A).Base (fun v y =>
      let n := ((g v).frm y).inv
      let m := ((g v).frm y).dInv (pd 0 (g v).frm y)
      pack (m.tp.mm (Mat.mm (unpack e) n) + n.tp.mm (Mat.mm (unpack e) m))) k := by
    dsimp only [Mat.dInv]
    unfold Phase.Base Box.J
    est_core
    dominance only [S.budget]
  refine h.congr ?_
  evt [hf.cat 1, hi.cat 1, S.regular_base] with hf hi hr
  filter_upwards [hf, hi, hr] with z hf hi hr
  exact pd_put hr hf hi _ _

omit S early in
lemma frozen_slope_change (s : Span) (g : Tube) (q : State) (z : CirclePt) (m : Fin 4) :
    (g.p' z.1 (q.total z) - g.p' z.1 (q.p z.1)) m =
      ∑ i, (s.dep z.1)⁻¹ • g.dj s z.1 i m • pd i g.put z.1 (q.h z) := by
  rw [show q.total z = q.p z.1 + q.h z from rfl]
  rw [Tube.p'_scaled _ s, Tube.p'_scaled _ s, add_sub_add_left_eq_sub, ← smul_sub,
    Pi.smul_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  simp only [map_add, smul_add, add_sub_cancel_left, Finset.smul_sum]

variable [Fintype ι]

lemma p'_fade (hk : ¬ T.K.Negl k) :
    (A).J (fun v z => (g v).p' z.1 ((q v).total z) - (g v).p' z.1 ((q v).p z.1))
      (D * k / d) := by
  apply J.arr
  intro m
  have eq [Cur] := frozen_slope_change T.s
  simp only [eq]
  intro t
  apply Box.J.total
  intro i _
  unfold Box.J
  by_cases hi : i = 0
  · subst i
    est_core [S.idep (S.sky t), S.dj (S.sky t), (S.pd_put_fade early hk).lift t, S.h t]
    dominance only [S.budget]
  est_core [S.idep (S.sky t), (S.dj_fade early i hi hk).lift t, S.pdput (S.sky t) i, S.h t]
  dominance only [S.budget]

lemma pot_fade_gap (hk : ¬ T.K.Negl k) :
    (A).J (fun v z =>
      (g v).tensionPot z.1 ((q v).total z) - (g v).tensionPot z.1 ((q v).p z.1))
      (F ^ 10 * (D * k / d)) := by
  intro t
  have L := (S.total_p.pair t).loosen (a := D * k / d)
    (by dominance only [S.budget, hk, S.deep_lo early])
  refine (L.tensionPot ?_).gap
  exact (S.p'_fade early hk t).thin (by dominance only [S.budget])

lemma con_err_fade : Ash T p x (fun v => conErr T.s (g v) (q v)) D := by
  intro k hk
  have h := S.tied (S.pot_fade_gap early (k := k*ℓ) (by dominance only [S.horizon, hk]))
  exact S.con_err_of
    (((h.mono (by dominance only [S.budget])).add
      (S.twist_bound.mono (by dominance only [S.budget, S.deep_lo early, hk]))).sub
      ((S.tied S.c).mono (by dominance only [S.budget, S.deep_lo early, hk])))

end Spot

/-! ### Initial leading operator -/

/-- Just the e-slot of `eD`, just the u derivative (including phase). -/
def axialPart (s : Span) (g : Tube) (f : CirclePt → Ten ℝ) (z : CirclePt) : GradTen :=
  Pi.single 0 (g.djFrame s z.1 0 0 • cov s 0 f z)

lemma axial_lorenz (s : Span) (g : Tube) {f : CirclePt → Ten ℝ} {z : CirclePt}
    (hf : CAt 1 f z) :
    lorenzL (axialPart s g f z) =
      -(g.djFrame s z.1 0 0 • cov s 0 (fun w => defectL (f w)) z) := by
  rw [axialPart, lorenz_single, neg_smul, cov_clm _ _ hf]
  rfl

lemma axial_leftover (s : Span) (g : Tube) (f : CirclePt → Ten ℝ) (z : CirclePt) (m : Fin 4) :
    (g.eD s f z - axialPart s g f z) m =
      ∑ i, (if i = 0 ∧ m = 0 then 0 else g.djFrame s z.1 i m) • cov s i f z := by
  simp only [Pi.sub_apply, Tube.eD, axialPart, Pi.single_apply, Fin.sum_univ_four]
  by_cases h : m = 0
  · simp [h]
    abel
  · simp [h]

namespace Stem
variable [Fintype ι] (S : Stem T p g b q x j) (early : Ev (x 3 = T.s.lo))
include S early

lemma axial_leftover_fade :
    Ash T p x (fun v z =>
      (g v).eD T.s (q v).h z - axialPart T.s (g v) (q v).h z) D := by
  intro k hk
  apply J.arr
  intro m
  simp only [axial_leftover]
  intro t
  apply Box.J.total
  intro i _
  by_cases hi : i = 0 ∧ m = 0
  · simp only [ite_eq_left hi, zero_smul]; exact Gauge.Sym.zero
  simp only [hi, ↓reduceIte]
  exact (((S.djFrame_fade early i m hi
    (k := k * ℓ) (by dominance only [S.horizon, hk])).lift t).smul (S.cov_bound S.h i t)).mono
    (by dominance only [S.budget, S.speed_price i])

lemma flat_fade : Ash T p x (fun v => flat T.s (g v) (q v).h) D :=
  (S.con_small.sub (S.con_err_fade early)).congr <| by
    evt []
    exact .of_forall fun _ => (sub_sub_cancel ..).symm

lemma axial_defect_fade :
    Ash T p x (fun v => cov T.s 0 (fun w => defectL ((q v).h w))) D := by
  have hi : (A).J (fun v z => ((g v).djFrame T.s z.1 0 0)⁻¹) F :=
    fun t => S.djFrame_inv (S.sky t)
  intro k hk
  have h := ((S.axial_leftover_fade early).stash S.valid hk 1).clm lorenzL
  refine ((hi.smul (h.sub ((S.flat_fade early).stash S.valid hk 1))).mono ?_).congr ?_
  · dominance only [S.budget]
  evt [S.regular_around, S.h.cat 1] with r h
  filter_upwards [r, h] with z hr hh
  rw [map_sub, axial_lorenz _ _ hh, sub_neg_eq_add, flat, add_sub_cancel_left,
    inv_smul_smul₀ hr.point.e_transv]

lemma initial_defect : Ash T p x (fun v z => defectL ((q v).h z)) D := by
  let u : ℋ (P → CirclePt → X 4) := fun v z => defectL ((q v).h z)
  have hd : (A).Dry u := (S.h.dry S.h_mean).map _
  have hp : Ev (∀ v, Cyc.Per (u v)) := by
    evt [S.h_per] with h
    exact fun v y t => congrArg defectL (h v y t)
  have h : (A).J u D := S.h_defect.mono (by dominance only [S.budget])
  apply Ash.shrink S.valid h
  intro k hk hu
  apply hd.from_osc
  apply hu.osc_of_spin hp
  have hsp := ((S.axial_defect_fade early hk).scale T.s.lam)
  refine ((hsp.mono ?_).sub (((hu.derive (.inl 0)).scale T.s.lam).mono ?_)).equal ?_
  · unfold Span.lam
    dominance only [S.valid.sep]
  · change T.K.g.Dom (T.s.lam * (D * k * T.s.edge R x 0)) _
    unfold Span.lam
    dominance only [S.spatial 0, S.valid.sep]
  evt [S.valid.lam_pos] with hl
  intro v z
  change _ = T.s.lam • cov T.s 0 (u v) z - _
  rw [cov, ξ, Pi.single_eq_same, smul_add, smul_inv_smul₀ hl.ne', add_sub_cancel_left]

end Stem

section
variable (s : Span) (b : Incoming)

lemma incoming_split (z : X 3 × ℝ) :
    s.dt s.lo • b.field z =
      onlyTT (plusIn s b z + minusIn s b z) + onlyGauge (gaugeIn s b z) := by
  unfold plusIn minusIn gaugeIn Incoming.field Incoming.tt
  rw [mul_smul_comm, mul_smul_comm, ← smul_add, onlyTT_linear.map_smul, onlyGauge_linear.map_smul, smul_add]

end

namespace Settled
variable [fι : Fintype ι] (k : Settled T p g b q)
include fι k

theorem initial :
    Trace T p (fun v z => (q v).h (insert lo z) - dtLo • (b v).field z) := by
  have h := trace_of k.valid (fun x hx he j => (k.stem hx j).initial_defect he)
  apply (((k.ttSolved.1.clm onlyTTL).add
    (k.gaugeSolved.1.clm onlyGaugeL)).add (h.clm onlyDefectL)).equal
  intro _ v z
  rw [map_sub, map_sub, sub_add_sub_comm, sub_add_eq_add_sub, incoming_split]
  exact congrArg (· - _) (ten_split _).symm

end Settled

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
