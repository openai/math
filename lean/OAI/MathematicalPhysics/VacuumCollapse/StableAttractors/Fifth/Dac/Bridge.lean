module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Hardware
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthHenselFit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bridge from central scalar DAC kernel to trace Hensel solver

A `Bridge` lifts from the central scalar kernel into the trace tape
power ball, transferring the approximate fixed point and the Neumann
preconditioner. Given the corresponding comparison estimate for a return
map, we obtain the Hensel property (`Bridge.Good.hensel`). `Loop` packages
solutions with their stability / sync properties.

`Machine` internalizes all data around one hardware specification.
From `Live` hypotheses we study the **pared** oscillator around any one
site center (grating anchored there). The solution at the cut is
`Machine.pulse`. It produces `Machine.before` and `Machine.after`,
the site-output contributions before and after the blur, each with
the tilt of the center factored out.

Single-site plots are robust even under fine center-motion: one must view
them in recentered labels (`Moving`). For lack of uniform
regularity in the raw central operator, we bootstrap its needed covariance
from hardware and then reframe the Hensel comparison.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

noncomputable section
open scoped Price
set_option autoImplicit false

open scoped Accelerate FastAdditive
open FitTape (bd_zero)
open Neumann

section
open scoped Dominance

open Scale
open Ep (K RefTime)

variable {a b d δ q : ℝ} {v : ℋ (X 3)}

/-! ## General bridge construction -/

/-- Translate by a vector in label space. -/
def shift (v : X 3) : Scalar →ₗ[ℂ] Scalar where
  toFun f x := f (x + v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pays_shift {g : ℋ Scalar} (hg : K.Pays b g) (v : ℋ (X 3)) :
    K.Pays b (shift v g) :=
  fun z => hg (z + v)

theorem shift_rapid {f : ℋ Scalar} (hv : K.Bd 0 v) (hf : K.Rapid d b f) :
    K.Rapid d b (shift v f) := by
  refine Rapid.of_decay fun n => (hf.decay n).translate ?_
  rintro x hx
  refine ⟨hx, ?_⟩
  change K.g.Dom ((1 + ‖x + v‖) ^ n)⁻¹ ((1 + ‖x‖) ^ n)⁻¹
  have h : Ev (‖x‖ ≤ ‖x + v‖ + ‖v‖) := by
    evt []
    simpa only [add_sub_cancel_right] using norm_sub_le (x + v) v
  dominance only [hv, h]

@[simp] theorem shift_zero (f : Scalar) : shift 0 f = f := by
  funext x
  exact congrArg f (add_zero x)

@[simp] theorem shift_neg (f : Scalar) (v : X 3) :
    shift v (shift (-v) f) = f :=
  funext fun x => congrArg f (add_neg_cancel_right x v)

@[simp] theorem shift_neg' (f : Scalar) (v : X 3) :
    shift (-v) (shift v f) = f := by
  simpa only [neg_neg] using shift_neg f (-v)

def head (x : Tape) : PStream := fun n => x n 1

@[simp] theorem head_asTape (x : PStream) : head (asTape x) = x :=
  funext fun _ => fundamental_one _

variable [Epoch]

section
variable [Cur] (s : Socket) (v : X 3)

/-- Lift a scalar history in recentered coordinates to a tape in actual coordinates. -/
def up : ScalarSeq →ₗ[ℝ] Tape where
  toFun f n := fundamental (s.liftPos (shift (-v) (f n)))
  map_add' _ _ := funext fun _ => by
    simp only [Pi.add_apply, map_add, Socket.liftPos_add, fundamental_add]
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, LinearMap.map_smul_of_tower, Socket.liftPos_smul,
      fundamental_smul, RingHom.id_apply]

/-- Extract the positive component of the fundamental mode and recenter. -/
def dn : Tape →ₗ[ℝ] ScalarSeq where
  toFun x n := shift v (s.pos (x n 1))
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply, map_add]
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, LinearMap.map_smul_of_tower, RingHom.id_apply]

theorem up_apply (f : ScalarSeq) (n : ℤ) :
    up s v f n = fundamental (s.liftPos (shift (-v) (f n))) := rfl

theorem dn_apply (x : Tape) (n : ℤ) :
    dn s v x n = shift v (s.pos (x n 1)) := rfl

@[simp] theorem dn_up (f : ScalarSeq) : dn s v (up s v f) = f := by
  funext n
  rw [dn_apply, up_apply, fundamental_one, Socket.pos_liftPos, shift_neg]

end

/-- Data for one solve; `v` is how much to translate scalar profiles in
lifting to tape. Typically zero. -/
structure Bridge where
  S : Central
  s : Socket
  c : X 3
  k : ℤ
  p : ScalarSeq
  v : X 3

namespace Bridge

section
variable [Cur] (w : Bridge)

def pilot : Tape := up w.s w.v w.p

/-- Central return lifted to tape. -/
def image (x : Tape) : Tape :=
  up w.s w.v (fun n => w.S.ret w.c (dn w.s w.v x (n - w.k)))

/-- Lifted slope. -/
def lin : Tape →ₗ[ℝ] Tape :=
  (up w.s w.v).comp ((w.S.linAt w.c w.k w.p).comp (dn w.s w.v))

def N : Tape →ₗ[ℝ] Tape := neumann w.lin rounds

theorem lin_eq (x : Tape) :
    w.lin x = up w.s w.v (w.S.linAt w.c w.k w.p (dn w.s w.v x)) := rfl

theorem corr_eq (j : ℕ) (x : Tape) :
    corr w.lin j x =
      up w.s w.v (corr (w.S.linAt w.c w.k w.p) j (dn w.s w.v x)) := by
  rw [lin, corr_lift _ _ _ (dn_up _ _)]
  rfl

end

structure Good (w : ℋ Bridge) (d : ℝ) : Prop where
  cap : Ep.m ≤ d
  delay : Ev (0 ≤ w.k)
  scalar : Central.Pilot w.S w.c w.k w.p
  offset : K.Bd 0 w.v

end Bridge

variable {s : ℋ Socket} {x y : ℋ Tape} {g : ℋ ScalarSeq}

variable [Ep.SplitGood]

theorem up_fit (hv : K.Bd 0 v) (hg : ∀ n : ℋ ℤ, K.Rapid d a (g n)) :
    FitTape s δ d a (up s v g) :=
  fun n => ((shift_rapid hv.neg (hg n)).fit_liftPos s).fundamental

theorem dn_rapid (hv : K.Bd 0 v) (hx : FitTape s δ d a x) (n : ℋ ℤ) :
    K.Rapid d a (dn s v x n) :=
  shift_rapid hv (hx n).one.rapid_pos

namespace Bridge.Good

variable {w : ℋ Bridge} (h : Bridge.Good w d)
include h

theorem pilot : FitTape w.s δ d 0 w.pilot :=
  up_fit h.offset (fun n => (h.scalar.rapid n).mono h.cap le_rfl)

theorem dn_bound (hx : FitTape w.s δ d a x) :
    Central.SeqBound a (dn w.s w.v x) :=
  .of_rapid (dn_rapid h.offset hx)

theorem lin (hx : FitTape w.s δ d a x) : FitTape w.s δ d a (w.lin x) :=
  up_fit h.offset fun n => (h.scalar.lin_rapid (h.dn_bound hx) n).mono h.cap le_rfl

theorem corr_fit (j : ℋ ℕ) (hx : FitTape w.s δ d a x) :
    FitTape w.s δ d a (corr w.lin j x) := by
  simp only [corr_eq]
  exact up_fit h.offset fun n => (h.scalar.corr_rapid (h.dn_bound hx) j n).mono h.cap le_rfl

theorem corr_err (hx : (FitTape.ball w.s δ d).Bd 0 x) :
    (FitTape.ball w.s δ d).Negl (corr w.lin rounds x - corr w.lin K.slowSteps x) := by
  refine ((h.corr_fit _ hx).negl_sub_iff (h.corr_fit _ hx)).mpr ?_
  simp only [corr_eq]
  intro n
  simp only [up_apply]
  refine (Similar.liftPos ?_ _).fundamental
  exact fun z => h.scalar.corr_err (h.dn_bound hx) n (z + -w.v)

theorem affine (hq : 0 ≤ q) (hx : FitTape w.s δ d q x) (n : ℋ ℤ) :
    SplitTrace w.s δ (2 * q) (w.image (w.pilot + x) n - w.pilot n - w.lin x n) := by
  simp only [Bridge.image, Bridge.pilot, lin_eq, map_add, dn_up, up_apply,
    ← fundamental_sub, ← Socket.liftPos_sub, ← map_sub]
  refine (split_liftPos ?_).fundamental
  exact fun z => h.scalar.affine hq (h.dn_bound hx) n (z + -w.v)

/-- Transfer the estimates about the scalar pilot. The true return need only
be close on the ball (in split payment), not close in derivative. -/
theorem hensel {R : ℋ (Tape → Tape)} (hδ : 0 ≤ δ) (hq : 0 < q)
    (unit : ∀ x : ℋ Tape, FitTape w.s δ d 0 x → FitTape w.s δ d 0 (R x))
    (arc : ∀ x : ℋ (ℝ → Tape), (∀ t : ℋ ℝ, K.Bd 0 t → FitTape w.s δ d 0 (x t)) →
      K.TPlots .arc x → K.TPlots .arc (fun t => R (x t)))
    (close : ∀ x : ℋ Tape, FitTape w.s δ d 0 x →
      ∀ n : ℋ ℤ, SplitTrace w.s δ (2 * q) (R x n - w.image x n)) :
    (FitTape.ball w.s δ d).Hensel q w.pilot R w.N := by
  refine .of_neumann w.lin K.slowSteps hq (bd_zero.mpr h.pilot)
    (fun x hx => bd_zero.mpr (unit x (bd_zero.mp hx))) ?_
    (fun _ _ => h.lin) (fun _ _ => h.corr_fit _) (fun _ => h.corr_err) ?_
  · intro x xp xb
    simp only [bd_zero] at xb
    exact FitTape.plot (fun t ht => unit _ (xb t ht)) (arc x xb (FitTape.plots xp))
  · intro z hz
    have hz' := (FitTape.of_bd hz).mono le_rfl hq.le
    have hp := h.pilot.add hz'
    have coarse := ((unit _ hp).sub h.pilot).sub (h.lin hz')
    refine FitTape.bd (fun n => (coarse n).renew hδ ?_)
    refine ((close _ hp n).add (h.affine hq.le (FitTape.of_bd hz) n)).congr ?_
    evt []
    rw [← add_sub_assoc, ← add_sub_assoc, sub_add_cancel]
    rfl

omit [Ep.SplitGood] in
theorem causal (n : ℋ ℤ) : PowerBall.MaskCausal (fun i => i ≤ n) w.N := by
  apply PowerBall.MaskCausal.neumann
  evt [h.delay] with hk
  intro x y he i hi
  simp only [Bridge.lin_eq, up_apply, Central.linAt, Central.lin, LinearMap.coe_mk,
    AddHom.coe_mk, dn_apply, he (i - w.k) ((sub_le_self i hk).trans hi)]

end Bridge.Good

/-! ## Oscillator solver -/

@[price_unfold] abbrev roughCap : ℝ := 0.051 - Ep.a

/-- Solve using a common coarse ball, to benefit from all levels of estimates available. -/
def solve (q : ℝ) : ℋ (Bridge → (Tape → Tape) → Tape) :=
  fun w R => (FitTape.ball default 0 roughCap).henselSolve q 2 w.pilot R w.N

/-- Hensel-solved oscillator loop. -/
structure Loop (q δ d : ℝ) (w : ℋ Bridge) (R : ℋ (Tape → Tape)) (x : ℋ Tape) : Prop where
  good : Bridge.Good w d
  small : δ ≤ 1
  hensel : (FitTape.ball w.s δ d).Hensel q w.pilot R w.N
  solves : (FitTape.ball w.s δ d).Solves q w.pilot R x
  through (n : ℋ ℤ) {y z : ℋ Tape}
    (hy : FitTape w.s δ d 0 y) (hz : FitTape w.s δ d 0 z) (he : K.TThrough n y z) :
    K.TThrough n (R y) (R z)

namespace Loop

variable {w : ℋ Bridge} {R S : ℋ (Tape → Tape)}

theorem of_solve (hg : Bridge.Good w d) (hδ : δ ≤ 1) (hd : d ≤ roughCap)
    (hh : (FitTape.ball w.s δ d).Hensel q w.pilot R w.N)
    (ht : ∀ n : ℋ ℤ, ∀ y z : ℋ Tape,
      FitTape w.s δ d 0 y → FitTape w.s δ d 0 z → K.TThrough n y z → K.TThrough n (R y) (R z)) :
    Loop q δ d w R (solve q w R) :=
  ⟨hg, hδ, hh,
    PowerBall.Hensel.solves_fit (s := fun _ => w.s) hh (fun _ => default) hd,
    fun n => ht n _ _⟩

variable (h : Loop q δ d w R x)
include h

section
omit [Ep.SplitGood]

theorem close : FitTape w.s δ d q (x - w.pilot) := FitTape.of_bd h.solves.near.bd

theorem of_close (hy : FitTape w.s δ d q (y - w.pilot)) : FitTape w.s δ d 0 y :=
  bd_zero.mp (h.hensel.near_bd hy.bd)

theorem fit : FitTape w.s δ d 0 x := h.of_close h.close

theorem unit (hy : FitTape w.s δ d 0 y) : FitTape w.s δ d 0 (R y) :=
  bd_zero.mp (h.hensel.unit y (bd_zero.mpr hy))

end

theorem residual : K.TSimilar x (R x) :=
  (h.fit.negl_sub_iff (h.unit h.fit)).mp h.solves.residual

omit [Ep.SplitGood] in
theorem respects (n : ℋ ℤ) :
    FitTrace.respects (fun _ => w.s) δ d (fun i => i ≤ n) R :=
  fun _ _ hy hz => h.through n (bd_zero.mp hy) (bd_zero.mp hz)

theorem close_of_safe
    (hy : ∀ i : ℋ ℤ, Ep.Safe d a (y i) ∧ K.TrReal (y i))
    (he : K.TPays (q + 2) (y - x)) :
    FitTape w.s δ d q (y - w.pilot) :=
  FitTape.of_bd (PowerBall.Hensel.near_of_safe (s := fun _ => w.s)
    h.hensel h.small h.solves hy he)

theorem stable (n : ℋ ℤ) (hy : FitTape w.s δ d q (y - w.pilot))
    (he : K.TPaysThrough n a (y - R y)) :
    K.TPaysThrough n (a - 3) (y - x) :=
  PowerBall.Hensel.stable_pays (s := fun _ => w.s) h.hensel _ (h.respects n) (h.good.causal n)
    h.small hy.bd h.solves he

theorem stable_same (n : ℋ ℤ) (hy : FitTape w.s δ d q (y - w.pilot))
    (he : K.TThrough n y (R y)) : K.TThrough n y x :=
  PowerBall.Hensel.stable_same (s := fun _ => w.s) h.hensel _
    (h.respects n) (h.good.causal n) h.small hy.bd h.solves he

theorem sync (hy : Loop q δ d w S y) (τ : RefTime)
    (hp : Ev (∀ i, w.p (i + τ.epochs) = w.p i))
    (hs : ∀ u v : ℋ Tape,
      FitTape w.s δ d 0 u → FitTape w.s δ d 0 v → τ.TSync u v → τ.TSync (R u) (S v)) :
    τ.TSync x y := by
  let z : ℋ Tape := fun i => y (i + τ.epochs)
  have hz : FitTape w.s δ d q (z - w.pilot) := by
    intro i
    refine (hy.close (i + τ.epochs)).congr ?_
    evt [hp]
    simp only [Pi.sub_apply, Bridge.pilot, up_apply, hp]
    rfl
  have hzy := hs z y (h.of_close hz) hy.fit (fun _ _ => .refl)
  intro n hn
  refine (h.stable_same n hz ?_ n (Ev.all le_rfl)).symm
  intro i hi
  exact (hy.residual _).trans (hzy i (hn.epoch hi)).symm

omit h

theorem plots {m : PlotKind} {R : ℋ (ℝ → Tape → Tape)} {x : ℋ (ℝ → Tape)}
    (hl : ∀ t : ℋ ℝ, K.PlotDom m t → Loop q δ d w (R t) (x t))
    (hp : ∀ y : ℋ (ℝ → Tape),
      (∀ t : ℋ ℝ, K.PlotDom m t → FitTape w.s δ d 0 (y t)) →
      K.TPlots m y → K.TPlots m (fun t => R t (y t))) :
    K.TPlots m x := by
  refine FitTape.plots (PowerBall.Hensel.plot (fun t ht => (hl t ht).hensel) ?_
    (fun t ht => (hl t ht).solves))
  intro y yp yb
  simp only [bd_zero] at yb
  exact FitTape.plot (fun t ht => (hl t ht).unit (yb t ht)) (hp y yb (FitTape.plots yp))

end Loop

end

/-!
## Pared operations

Each pared block is local modulo negligible on its unit input ball,
at a reach given by its output cap. This and oddness imply that it
preserves localization about a site. We give this property and the
other estimates also for the pared return, including the grating phases.
-/

open Scale
open Ep (K RefTime)

variable {ι : Type} {x y : ℋ Profile} {g : ℋ Scalar}
variable {d b q v δ : ℝ} {s s' : ℋ Socket}

theorem similar_times (hg : K.Pays b g) (h : K.Similar x y) :
    K.Similar (times g x) (times g y) :=
  fun z => (hg z).modt.smul_negl_sub (x := x z) (y := y z) (h z)

theorem Band.pays (hg : Band d 0 g) : K.Pays 0 g := by
  intro z
  rw [neg_zero]
  exact hg.bd.all_val z

/-- Supported on a halo, in powers. -/
def Localized {E : Type} [Norm E] (d : ℝ) (c : ℋ (X 3)) (f : ℋ (X 3 → E)) : Prop :=
  ∀ z : ℋ (X 3), ¬ Halo d z c → K.Negl (f z)

variable {c : ℋ (X 3)}

theorem Localized.times (h : Localized d c x) (hg : K.Pays b g) :
    Localized d c (times g x) :=
  fun z hz => (hg z).modt.smul_negl (h z hz)

theorem Localized.mono {E : Type} [Norm E] {f : ℋ (X 3 → E)}
    (h : Localized d c f) (hb : b ≤ d) : Localized b c f :=
  fun z hz => h z (fun hz' => hz (hz'.mono hb))

variable [Epoch]

theorem split_times (hg : K.Pays 0 g) (hx : Split s δ q x) : Split s δ q (times g x) := by
  have h (z : ℋ (X 3)) : Split s δ q (g z • x) := by
    simpa only [neg_zero, sub_zero] using hx.smul (hg z)
  exact ⟨fun z => (h z).pos z, fun z => (h z).neg z, fun z => (h z).debris z⟩

theorem fit_times (hg : Band d 0 g) (hx : Fit s δ d q x) : Fit s δ d q (times g x) :=
  ⟨split_times hg.pays hx.toSplit, rapid_smul_band hx.rapid hg⟩

/-- Locality and oddness for an operation on the unit input ball. -/
structure LocalOdd (s : ℋ Socket) (d : ℝ) (op : ℋ (Profile → Profile)) : Prop where
  loc {x y : ℋ Profile} (hx : PUnit s x) (hy : PUnit s y) (z : ℋ (X 3))
    (he : ∀ u : ℋ (X 3), Halo d u z → K.Negl (x u - y u)) :
    K.Negl (op x z - op y z)
  odd {x : ℋ Profile} (hx : PUnit s x) : K.Similar (op (-x)) (-op x)

namespace LocalOdd

variable {op : ℋ (Profile → Profile)} (h : LocalOdd s d op)
include h

theorem respects (hx : PUnit s x) (hy : PUnit s y) (he : K.Similar x y) :
    K.Similar (op x) (op y) :=
  fun z => h.loc hx hy z (fun u _ => he u)

theorem zero : K.Vanish (op 0) := by
  have he := h.odd Fit.zero
  simp only [neg_zero] at he
  intro z
  refine ((K.const_bd (2⁻¹ : ℝ)).modt.smul_negl (he z)).congr ?_
  evt []
  rw [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]

theorem loc_zero (hx : PUnit s x) (z : ℋ (X 3))
    (he : ∀ u : ℋ (X 3), Halo d u z → K.Negl (x u)) :
    K.Negl (op x z) := by
  have h₀ := h.loc hx Fit.zero z (fun u hu => by simpa only [Pi.zero_apply, sub_zero] using he u hu)
  simpa only [sub_add_cancel] using h₀.add (h.zero z)

theorem localized (hx : PUnit s x) (hl : Localized d c x) :
    Localized d c (op x) :=
  fun z hz => h.loc_zero hx z (fun _ hu => hl _ (fun hu' => hz (hu.symm.trans hu')))

theorem times (hg : K.Pays b g) : LocalOdd s d (fun x => times g (op x)) := by
  constructor
  · intro x y hx hy z he
    exact (hg z).modt.smul_negl_sub (h.loc hx hy z he)
  · intro x hx
    refine (similar_times hg (h.odd hx)).congr (Ev.all rfl) ?_
    evt []
    exact funext fun _ => smul_neg ..

omit h in
theorem sum (t : Finset ι) {u : ℋ (ι → Profile → Profile)}
    (hu : ∀ i ∈ t, LocalOdd s d (u i)) :
    LocalOdd s d (fun x => ∑ i ∈ t, u i x) := by
  constructor
  · intro x y hx hy z he a
    simp only [Finset.sum_apply, ← Finset.sum_sub_distrib]
    exact Bd.sum _ (fun i hi => (hu i hi).loc hx hy z he a)
  · intro x hx
    simp only [← Finset.sum_neg_distrib]
    exact Similar.sum _ (fun i hi => (hu i hi).odd hx)

end LocalOdd

variable {f f' : ℋ LF} {n : ℋ ℤ} {μ : ℋ (Scalar → Scalar)} {α : ℋ ParedOp}

theorem ParedGood.mono (h : ParedGood q s s' d α μ) (hb : b ≤ q) :
    ParedGood b s s' d α μ :=
  { h with
    approx := fun hv hf n _ hx => (h.approx hv hf n hx).mono hb (add_le_add_left hb _) }

theorem HWGood.mono {l : ℋ Layout} {a : ℋ Hardware} (h : HWGood q l s s' a) (hb : b ≤ q) :
    HWGood b l s s' a :=
  { h with
    approx := fun hf _ hx n => (h.approx hf hx n).mono hb (add_le_add_left hb _)
    term := fun j => (h.term j).mono hb
    column := h.column.mono hb
    blur := h.blur.mono hb }

/-- Machine data: hardware and some associated sockets and layout. -/
structure Machine extends Hardware where
  s : Socket
  dst : Socket
  layout : Layout

/-- Local operating conditions layered on top of the hardware specification. -/
structure Live (q r : ℝ) (m : ℋ Machine) : Prop where
  hw : HWGood (2 * q) m.layout m.s m.dst m.toHardware
  cal : Central.Calibrated m.central r
  pos : 0 < q
  small : q ≤ Ep.ε / 4

/-- Sharp LF at low cap. -/
structure Sharp (v : ℝ) (f : ℋ LF) : Prop where
  low : Low v
  good : SharpLF v f

structure Family (k : PlotKind) (v : ℝ) (f : ℋ (ℝ → LF)) : Prop where
  low : Low v
  good (t : ℋ ℝ) : K.PlotDom k t → SharpLF v (f t)
  plot : Ep.lfView.Plot k f

theorem Family.sharp {k : PlotKind} {f : ℋ (ℝ → LF)} (h : Family k v f)
    {t : ℋ ℝ} (ht : K.PlotDom k t) : Sharp v (f t) :=
  ⟨h.low, h.good t ht⟩

theorem lfConst {k : PlotKind} (hf : Ep.LFGood d b f) :
    Ep.lfView.Plot k (fun _ => f) :=
  fun z hz => .const (View.bd_of.mp hf.bd z hz).modt

theorem Sharp.family {k : PlotKind} (h : Sharp v f) : Family k v (fun _ => f) :=
  ⟨h.low, fun _ _ => h.good, lfConst h.good⟩

theorem Sharp.zero (hv : Low v) : Sharp v 0 :=
  ⟨hv, View.Band.zero⟩

theorem ParedGood.loc (h : ParedGood q s s' d α μ)
    (hf : Sharp v f) (n : ℋ ℤ) : LocalOdd s d (α f n) :=
  ⟨h.locality hf.low hf.good n, h.odd hf.low hf.good n⟩

theorem ParedGood.sync' (h : ParedGood q s s' d α μ) (hf : Sharp v f) (hf' : Sharp v f')
    (τ : RefTime) (he : τ.Agrees Ep.lfView f f') (hn : τ.has (Ep.mark n))
    (hx : PUnit s x) (hy : PUnit s y) (hxy : K.Similar x y) :
    K.Similar (α f n x) (α f' (n + τ.epochs) y) :=
  ((h.loc hf n).respects hx hy hxy).trans (h.sync hf.low hf.good hf'.good τ he n hn hy)

namespace Machine

variable [Cur] (m : Machine)

/-- Grated pared action on one epoch. -/
def act (c : X 3) : ParedOp :=
  fun f n x => ∑ j, times (fun y => grate j (y - c)) (m.term j f n x)

/-- Same feedback on tapes. -/
def pared (c : X 3) (f : LF) (x : Tape) : Tape :=
  fun n => fundamental (m.act c f n (x (n - m.back) 1))

/-- Lifted central counterpart to `act`. -/
def refAct (c : X 3) (x : Profile) : Profile :=
  m.s.liftPos (m.central.ret c (m.s.pos x))

omit [Epoch] [Cur] in
theorem times_sub (g : Scalar) (x y : Profile) :
    times g (x - y) = times g x - times g y :=
  funext fun _ => smul_sub ..

theorem liftPos_times (s : Socket) (g h : Scalar) :
    s.liftPos (fun y => g y * h y) = times g (s.liftPos h) :=
  funext fun y => congrFun (s.liftPos_smul h (g y)) y

theorem refAct_eq (c : X 3) (x : Profile) :
    m.refAct c x = ∑ j, times (fun y => grate j (y - c))
      (m.s.liftPos (m.central.term j (m.s.pos x))) := by
  simp only [refAct, ← liftPos_times, ← Socket.liftPos_sum]
  rw [Finset.sum_fn]
  rfl

end Machine

namespace Live

variable {m : ℋ Machine} {r : ℝ} (h : Live q r m)
include h

theorem act_loc (hf : Sharp v f) (c : ℋ (X 3)) (n : ℋ ℤ) :
    LocalOdd m.s Ep.m (m.act c f n) :=
  .sum _ fun j _ => ((h.hw.term j).loc hf n).times (grate_band c j).pays

theorem act_fit (hf : Sharp v f) (hx : PUnit m.s x) (c : ℋ (X 3)) (n : ℋ ℤ) :
    PUnit m.s (m.act c f n x) :=
  Fit.sum _ fun j _ => fit_times (grate_band c j) ((h.hw.term j).fit hf.low hf.good n hx)

theorem act_approx (hf : Sharp v f) (hx : PUnit m.s x) (c : ℋ (X 3)) (n : ℋ ℤ) :
    Split m.s 0.95 (2 * q) (m.act c f n x - m.refAct c x) := by
  simp only [Machine.act, Machine.refAct_eq, ← Finset.sum_sub_distrib, ← Machine.times_sub]
  exact Split.sum _ fun j _ =>
    split_times (grate_band c j).pays ((h.hw.term j).approx hf.low hf.good n hx)

theorem act_sync (hf : Sharp v f) (hf' : Sharp v f')
    (τ : RefTime) (he : τ.Agrees Ep.lfView f f') (hn : τ.has (Ep.mark n))
    (hx : PUnit m.s x) (hy : PUnit m.s y) (hxy : K.Similar x y) (c : ℋ (X 3)) :
    K.Similar (m.act c f n x) (m.act c f' (n + τ.epochs) y) :=
  Similar.sum _ fun j _ =>
    similar_times (grate_band c j).pays
      ((h.hw.term j).sync' hf hf' τ he hn hx hy hxy)

section
variable {k : PlotKind} {f : ℋ (ℝ → LF)} {x : ℋ (ℝ → Profile)}

theorem act_plots (hf : Family k v f)
    (hx : ∀ t : ℋ ℝ, K.PlotDom k t → PUnit m.s (x t)) (hp : K.Plots k x)
    (c : ℋ (X 3)) (n : ℋ ℤ) : K.Plots k (fun t => m.act c (f t) n (x t)) := by
  intro z
  simp only [Machine.act, Finset.sum_apply, times]
  refine Plot.sum _ (fun j _ => ?_)
  exact (Plot.const ((grate_band c j).pays z).modt).smul
    ((h.hw.term j).plots hf.low hf.good hf.plot n hx hp z)

end

end Live

/-- Plots after translation back to a fixed frame. -/
def Moving {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℋ (X 3)) (f : ℋ (ℝ → X 3 → E)) : Prop :=
  K.Plots .arc (fun t y => f t (y + t • u))

def MovingTape (u : ℋ (X 3)) (x : ℋ (ℝ → Tape)) : Prop :=
  ∀ n i : ℋ ℤ, Moving u (fun t => x t n i)

variable {u : ℋ (X 3)}

theorem ParedGood.moving (h : ParedGood q s s' d α μ)
    {f : ℋ (ℝ → LF)} {x : ℋ (ℝ → Profile)}
    (hf : Family .arc v f) (hu : K.Fine v u)
    (hx : ∀ t : ℋ ℝ, K.Bd 0 t → PUnit s (x t)) (hp : Moving u x)
    (n : ℋ ℤ) : Moving u (fun t => α (f t) n (x t)) :=
  h.translate hf.low hf.good hf.plot n hx u hu hp

omit [Epoch] in
theorem Moving.fundamental {x : ℋ (ℝ → Profile)} (hp : Moving u x) (i : ℋ ℤ) :
    Moving u (fun t => fundamental (x t) i) := by
  intro z
  refine (Plots.fundamental hp i z).congr ?_
  intro t _
  evt []
  simp only [Fifth.fundamental, pulse, HTrace.flip, Pi.add_apply]
  split_ifs <;> rfl

abbrev Tight (s : ℋ Socket) := FitTape s 0.95 Ep.m 0

variable {m : ℋ Machine} {r : ℝ}

namespace Live

variable (h : Live q r m)
include h

theorem act_moving {f : ℋ (ℝ → LF)} {x : ℋ (ℝ → Profile)}
    (hf : Family .arc v f) (hu : K.Fine v u)
    (hx : ∀ t : ℋ ℝ, K.Bd 0 t → PUnit m.s (x t)) (hp : Moving u x)
    (c : ℋ (X 3)) (n : ℋ ℤ) : Moving u (fun t => m.act (c + t • u) (f t) n (x t)) := by
  intro z
  simp only [Machine.act, Finset.sum_apply, times, add_sub_add_right_eq_sub]
  refine Plot.sum _ (fun j _ => ?_)
  exact (Plot.const ((grate_band c j).pays z).modt).smul
    ((h.hw.term j).moving hf hu hx hp n z)

theorem pared_fit (hf : Sharp v f) {x : ℋ Tape} (hx : Tight m.s x)
    (c : ℋ (X 3)) : Tight m.s (m.pared c f x) :=
  fun n => (h.act_fit hf (hx (n - m.back)).one c n).fundamental

theorem pared_plots {k : PlotKind} {f : ℋ (ℝ → LF)} {x : ℋ (ℝ → Tape)}
    (hf : Family k v f)
    (hx : ∀ t : ℋ ℝ, K.PlotDom k t → Tight m.s (x t)) (hp : K.TPlots k x)
    (c : ℋ (X 3)) : K.TPlots k (fun t => m.pared c (f t) (x t)) :=
  fun n => (h.act_plots hf (fun t ht => (hx t ht _).one) (hp (n - m.back) 1) c n).fundamental

theorem pared_moving {f : ℋ (ℝ → LF)} {x : ℋ (ℝ → Tape)}
    (hf : Family .arc v f) (hu : K.Fine v u)
    (hx : ∀ t : ℋ ℝ, K.Bd 0 t → Tight m.s (x t)) (hp : MovingTape u x)
    (c : ℋ (X 3)) : MovingTape u (fun t => m.pared (c + t • u) (f t) (x t)) :=
  fun n => (h.act_moving hf hu (fun t ht => (hx t ht _).one) (hp (n - m.back) 1) c n).fundamental

theorem back : Ev (0 ≤ m.back) := h.hw.timing.mono (fun h => h.1)

theorem ahead : Ev (0 ≤ m.ahead) := h.hw.timing.mono (fun h => h.2.2)

variable {x y : ℋ Tape}

theorem pared_through (hf : Sharp v f) (hx : Tight m.s x) (hy : Tight m.s y)
    (he : K.TThrough n x y) (c : ℋ (X 3)) :
    K.TThrough n (m.pared c f x) (m.pared c f y) := by
  intro i hi
  have hj : Ev (i - m.back ≤ n) := by
    evt [hi, h.back] with hi hb
    exact (sub_le_self i hb).trans hi
  exact ((h.act_loc hf c i).respects (hx (i - m.back)).one (hy (i - m.back)).one
    (he _ hj 1)).fundamental

theorem pared_sync (hf : Sharp v f) (hf' : Sharp v f')
    (τ : RefTime) (he : τ.Agrees Ep.lfView f f')
    (hx : Tight m.s x) (hy : Tight m.s y) (hs : τ.TSync x y) (c : ℋ (X 3)) :
    τ.TSync (m.pared c f x) (m.pared c f' y) := by
  intro i hi
  simp only [Machine.pared, add_sub_right_comm]
  have hj : Ev (i - m.back ≤ i) := h.back.mono (fun hb => sub_le_self i hb)
  exact (h.act_sync hf hf' τ he hi (hx _).one (hy _).one
    (hs _ (hi.epoch hj) 1) c).fundamental

end Live

/-!
## The pared single-site oscillator
-/

namespace Machine

variable [Cur] (m : Machine)

/-- Use the stationary site pilot at `c`. May be shifted by `v` in lift to tapes. -/
def frame (c v : X 3) : Bridge where
  S := m.central
  s := m.s
  c := c
  k := m.back
  p _ := m.central.site c
  v := v

def base (c : X 3) : Profile :=
  m.s.liftPos (m.central.site c)

theorem pilot_frame (c : X 3) (n : ℤ) :
    (m.frame c 0).pilot n = fundamental (m.base c) := by
  simp only [Bridge.pilot, up_apply, frame, neg_zero, shift_zero, base]

theorem image_frame (c : X 3) (x : Tape) (n : ℤ) :
    (m.frame c 0).image x n = fundamental (m.refAct c (x (n - m.back) 1)) := by
  simp only [Bridge.image, up_apply, dn_apply, frame, neg_zero, shift_zero, refAct]

/-- Pared oscillator solution tape. `q` may be external; this solver must
remain internal in `m`, center and LF. -/
def tape (q : ℝ) (c : X 3) (f : LF) : Tape :=
  solve q (m.frame c 0) (m.pared c f)

/-- The corrected pared single-site oscillator. -/
def pulse (q : ℝ) (c : X 3) (f : LF) : PStream :=
  head (m.tape q c f)

end Machine

namespace Live

variable (h : Live q r m)
include h

theorem frame (hc : Ev (‖c‖ ≤ r)) (hu : K.Bd 0 u) :
    Bridge.Good (m.frame c u) Ep.m :=
  ⟨le_rfl, h.back, h.cal.site_pilot hc _, hu⟩

variable [Ep.SplitGood] [Ladder]

theorem tape_loop (hf : Sharp v f) (hc : Ev (‖c‖ ≤ r)) :
    Loop q 0.95 Ep.m (m.frame c 0) (m.pared c f) (m.tape q c f) := by
  have hg := h.frame hc Bd.zero
  refine Loop.of_solve hg (by norm_num) (by price only) ?_
    (fun _ _ _ hx hy he => h.pared_through hf hx hy he c)
  refine hg.hensel (by norm_num) h.pos (fun _ hx => h.pared_fit hf hx c)
    (fun _ hx hp => h.pared_plots (k := .arc) hf.family hx hp c) ?_
  intro x hx n
  simp only [Machine.image_frame, Machine.pared, ← fundamental_sub]
  exact (h.act_approx hf (hx _).one c n).fundamental

theorem pulse_fit (hf : Sharp v f) (hc : Ev (‖c‖ ≤ r)) (n : ℋ ℤ) :
    PUnit m.s (m.pulse q c f n) :=
  ((h.tape_loop hf hc).fit n).one

theorem pulse_close (hf : Sharp v f) (hc : Ev (‖c‖ ≤ r)) (n : ℋ ℤ) :
    Fit m.s 0.95 Ep.m q (m.pulse q c f n - m.base c) := by
  simpa only [Pi.sub_apply, Machine.pilot_frame, fundamental_one] using!
    ((h.tape_loop hf hc).close n).one

theorem pulse_ret (hf : Sharp v f) (hc : Ev (‖c‖ ≤ r)) (n : ℋ ℤ) :
    K.Similar (m.pulse q c f n) (m.act c f n (m.pulse q c f (n - m.back))) := by
  simpa only [Pi.sub_apply, Machine.pared, fundamental_one] using!
    (h.tape_loop hf hc).residual n 1

theorem pulse_plots {k : PlotKind} {f : ℋ (ℝ → LF)} (hf : Family k v f)
    (hc : Ev (‖c‖ ≤ r)) (n : ℋ ℤ) :
    K.Plots k (fun t => m.pulse q c (f t) n) :=
  Loop.plots (fun _ ht => h.tape_loop (hf.sharp ht) hc)
    (fun _ hx hp => h.pared_plots hf hx hp c) n 1

theorem pulse_sync (hf : Sharp v f) (hf' : Sharp v f') (hc : Ev (‖c‖ ≤ r))
    (τ : RefTime) (he : τ.Agrees Ep.lfView f f') (hn : τ.has (Ep.mark n)) :
    K.Similar (m.pulse q c f n) (m.pulse q c f' (n + τ.epochs)) :=
  ((h.tape_loop hf hc).sync (h.tape_loop hf' hc) τ (Ev.all (fun _ => rfl))
    (fun _ _ hx hy hs => h.pared_sync hf hf' τ he hx hy hs c)) n hn 1

end Live

/-- Iteration from the pilot. -/
def Bridge.iter [Cur] (w : Bridge) (R : Tape → Tape) (j : ℕ) : Tape :=
  (PowerBall.henselStep R w.N)^[j] w.pilot

theorem Bridge.iter_zero [Cur] (w : Bridge) (R : Tape → Tape) :
    w.iter R 0 = w.pilot := rfl

theorem Bridge.iter_succ [Cur] (w : Bridge) (R : Tape → Tape) (j : ℕ) :
    w.iter R (j + 1) = R (w.iter R j) - corr w.lin K.slowSteps (w.iter R j - R (w.iter R j)) := by
  rw [iter, Function.iterate_succ_apply', ← iter, PowerBall.henselStep, N, rounds, id_corr,
    ← sub_sub, sub_sub_cancel]

namespace Loop

variable {w : ℋ Bridge} {R : ℋ (Tape → Tape)} {x : ℋ Tape}
  (h : Loop q δ d w R x)
include h

theorem iter_fit (j : ℕ) : FitTape w.s δ d 0 (w.iter R j) :=
  bd_zero.mp (h.hensel.near_bd (h.hensel.iterate_near j))

theorem iter_err (j : ℕ) : K.TPays (q * j - 1) (x - w.iter R j) :=
  (FitTape.of_bd (h.hensel.iterate_bd h.solves j)).pays

end Loop

theorem liftPos_eq_at [Cur] (s : Socket) {g g' : Scalar} {z : X 3} (he : g z = g' z) :
    s.liftPos g z = s.liftPos g' z :=
  congrArg (fun a => (s.splitter z).mount (Amp.positive a)) he

theorem liftPos_eq_zero [Cur] (s : Socket) {g : Scalar} {z : X 3} (he : g z = 0) :
    s.liftPos g z = 0 := by
  rw [liftPos_eq_at s (g' := 0) he, Socket.liftPos_zero, Pi.zero_apply]

omit [Epoch] in
theorem exists_step (hq : 0 < q) (a : ℝ) : ∃ j : ℕ, -(q * j - 1) ≤ a := by
  obtain ⟨n, hn⟩ := Archimedean.arch (1 - a) hq
  rw [nsmul_eq_mul, mul_comm] at hn
  exact ⟨n, by rwa [neg_sub, sub_le_comm]⟩

namespace Live

variable (h : Live q r m)
include h

theorem base_off {z : ℋ (X 3)} (hz : ¬ Halo Ep.m z c) :
    Ev (m.base c z = 0) :=
  (h.cal.site_off hz).mono (fun he => liftPos_eq_zero m.s he)

theorem corr_off {z : ℋ (X 3)} (hz : ¬ Halo Ep.m z c)
    (x : ℋ Tape) (n : ℋ ℤ) : Ev (corr (m.frame c 0).lin K.slowSteps x n 1 z = 0) := by
  simp only [Bridge.corr_eq, up_apply, Machine.frame, fundamental_one, neg_zero, shift_zero]
  exact (h.cal.site_corr_off hz _ _ _).mono (fun he => liftPos_eq_zero m.s he)

/-- Localized by iteration: the pared return preserves localization, and
so does preconditioning (the correction itself vanishes off the halo). -/
theorem pulse_loc [Ladder] [Ep.SplitGood] (hf : Sharp v f) (hc : Ev (‖c‖ ≤ r))
    (n : ℋ ℤ) : Localized Ep.m c (m.pulse q c f n) := by
  have hl := h.tape_loop hf hc
  have hh (j : ℕ) (n : ℋ ℤ) :
      Localized Ep.m c ((m.frame c 0).iter (m.pared c f) j n 1) := by
    induction j generalizing n with
    | zero =>
      simp only [Bridge.iter_zero, Machine.pilot_frame, fundamental_one]
      intro z hz
      exact Negl.zero.congr ((h.base_off hz).mono Eq.symm)
    | succ j ih =>
      let x : ℋ Tape := (m.frame c 0).iter (m.pared c f) j
      have hu : Localized Ep.m c (m.pared c f x n 1) := by
        simp only [Machine.pared, fundamental_one]
        exact (h.act_loc hf c n).localized (hl.iter_fit j _).one (ih _)
      intro z hz
      simp only [Bridge.iter_succ, Pi.sub_apply]
      exact (hu z hz).sub (Negl.zero.congr ((h.corr_off hz (x - m.pared c f x) n).mono Eq.symm))
  intro z hz a
  obtain ⟨j, hj⟩ := exists_step h.pos a
  simpa only [Pi.sub_apply, sub_add_cancel] using!
    ((hl.iter_err j n 1 z).mono hj).add (hh j n z hz a)

end Live

/-!
## Moving-center plots

With a sufficiently fine shift we can recenter the site using a fixed
scalar bridge (frame moving in the lift). This is needed to transfer center-motion
analyticity through Hensel correction.
-/

section
variable [Ep.SplitGood]

theorem Moving.pos {x : ℋ (ℝ → Profile)} (h : Moving u x)
    (hu : K.Fine 0 u) (s : ℋ Socket) :
    Moving u (fun t => s.pos (x t)) := by
  intro z
  have hL := plot_shift_band_all (Ep.SplitGood.read s) z (hu.mono (max_self _).le)
  exact (hL.bilin (h z) (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ)).eval Hel.pos

theorem Moving.liftPos {g : ℋ (ℝ → Scalar)} (h : Moving u g)
    (hu : K.Fine 0 u) (s : ℋ Socket) :
    Moving u (fun t => s.liftPos (g t)) := by
  intro z
  have hL := plot_shift_band_all (Ep.SplitGood.mount s) z (hu.mono (max_self _).le)
  exact hL.bilin ((h z).map (Amp.positive.restrictScalars ℝ))
    (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ)

omit [Epoch] [Ep.SplitGood] in
theorem moving_shift {g : ℋ (ℝ → Scalar)} (h : K.Plots .arc g) :
    Moving u (fun t => shift (-(t • u)) (g t)) := by
  intro z
  refine (h z).congr (fun t _ => ?_)
  evt []
  exact congrArg (g t) (add_neg_cancel_right _ _).symm

theorem moving_up {g : ℋ (ℝ → ScalarSeq)} (hu : K.Fine 0 u)
    (hg : ∀ n : ℋ ℤ, K.Plots .arc (fun t => g t n)) (s : ℋ Socket) :
    MovingTape u (fun t => up s (t • u) (g t)) :=
  fun n => ((moving_shift (hg n)).liftPos hu s).fundamental

theorem MovingTape.dn {x : ℋ (ℝ → Tape)} (h : MovingTape u x)
    (hu : K.Fine 0 u) (s : ℋ Socket) (n : ℋ ℤ) :
    K.Plots .arc (fun t => dn s (t • u) (x t) n) :=
  (h n 1).pos hu s

/-- A linear endomorphism bounded on rapid scalar streams preserves plots.
We can reuse the tape-ball apparatus by conjugating. -/
theorem plots_scalar_map (L : ℋ (ScalarSeq →ₗ[ℝ] ScalarSeq))
    (hL : ∀ y : ℋ ScalarSeq, (∀ n : ℋ ℤ, K.Rapid d 0 (y n)) →
      ∀ n : ℋ ℤ, K.Rapid d 0 (L y n))
    {g : ℋ (ℝ → ScalarSeq)}
    (hg : ∀ t : ℋ ℝ, K.Bd 0 t → ∀ n : ℋ ℤ, K.Rapid d 0 (g t n))
    (hp : ∀ n : ℋ ℤ, K.Plots .arc (fun t => g t n)) (n : ℋ ℤ) :
    K.Plots .arc (fun t => L (g t) n) := by
  let s : ℋ Socket := default
  let B := FitTape.ball s 0 d
  let L' : ℋ (Tape →ₗ[ℝ] Tape) :=
    (up s 0).comp (L.comp (dn s 0))
  have hx : B.Plot .arc (fun t => up s 0 (g t)) := by
    refine FitTape.plot (fun t ht => up_fit Bd.zero (hg t ht)) ?_
    intro i
    simp only [up_apply, neg_zero, shift_zero]
    exact ((hp i).liftPos s).fundamental
  have hy : B.Plot .arc (fun t => up s 0 (L (g t))) := by
    have hm (x : ℋ Tape) (hx : B.Bd 0 x) : B.Bd 0 (L' x) :=
      bd_zero.mpr (up_fit Bd.zero (hL _ (dn_rapid Bd.zero (bd_zero.mp hx))))
    simpa only [L', LinearMap.comp_apply, dn_up] using hx.map L' hm
  simpa only [up_apply, fundamental_one, Socket.pos_liftPos, neg_zero, shift_zero] using
    (FitTape.plots hy n 1).pos s

end

omit [Epoch] in
theorem MovingTape.sub {x y : ℋ (ℝ → Tape)}
    (hx : MovingTape u x) (hy : MovingTape u y) :
    MovingTape u (fun t => x t - y t) :=
  fun n i z => (hx n i z).sub (hy n i z)

variable [Ep.SplitGood]

omit [Epoch] [Ep.SplitGood] in
theorem fine_scale_bd (hu : K.Fine 0 u) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    K.Bd 0 (t • u) :=
  (hu.smul ht).bd.mono neg_zero.le

namespace Live

variable (h : Live q r m)
include h

theorem pilot_moving (hc : Ev (‖c‖ ≤ r)) (hu : K.Fine 0 u) :
    MovingTape u (fun t => (m.frame c (t • u)).pilot) :=
  moving_up (g := fun _ _ => m.central.site c) hu
    (fun _ z => .const ((h.cal.site_rapid hc).pays z).modt) _

theorem corr_moving (hc : Ev (‖c‖ ≤ r)) (hu : K.Fine 0 u)
    {x : ℋ (ℝ → Tape)} (hx : ∀ t : ℋ ℝ, K.Bd 0 t → Tight m.s (x t))
    (hp : MovingTape u x) :
    MovingTape u (fun t => corr (m.frame c (t • u)).lin K.slowSteps (x t)) := by
  simp only [Bridge.corr_eq, Machine.frame]
  refine moving_up hu (plots_scalar_map _ ?_ ?_ (hp.dn hu m.s) (d := Ep.m)) m.s
  · exact fun _ hy => (h.cal.site_pilot hc _).corr_rapid (.of_rapid hy) _
  · exact fun t ht => dn_rapid (fine_scale_bd hu ht) (hx t ht)

end Live

/-- Test operation: pared return on scalar component, in recentered frame. -/
def Machine.probe [Cur] (m : Machine) (c : X 3) (g : Scalar) (u : X 3) : Scalar :=
  shift u (m.s.pos (m.act (c + u) 0 0 (m.s.liftPos (shift (-u) g))))

namespace Live

variable (h : Live q r m)
include h

theorem probe_bd (hv : Low v) (hg : K.Rapid Ep.m 0 g) (hu : K.Bd 0 u)
    (z : ℋ (X 3)) : K.Bd 0 (m.probe c g u z) :=
  ((h.act_fit (.zero hv) ((shift_rapid hu.neg hg).fit_liftPos m.s)
    (c + u) 0).pos (z + u)).mono neg_zero.le

theorem probe_approx (hv : Low v) (hg : K.Rapid Ep.m 0 g) (hu : K.Bd 0 u) :
    K.Pays (2 * q) (m.probe c g u - shift u (m.central.ret (c + u) (shift (-u) g))) := by
  have h₀ := (h.act_approx (.zero hv) ((shift_rapid hu.neg hg).fit_liftPos m.s)
    (c + u) 0).pos
  simp only [map_sub, Machine.refAct, Socket.pos_liftPos] at h₀
  exact fun z => h₀ (z + u)

theorem probe_plots (hv : Low v) (hg : K.Rapid Ep.m 0 g) (hu : K.Fine v u) :
    K.Plots .arc (fun t => m.probe c g (t • u)) := by
  have hu' := hu.mono hv.1
  have hp : Moving u (fun t => m.s.liftPos (shift (-(t • u)) g)) :=
    Moving.liftPos (moving_shift (fun z => .const (hg.pays z).modt)) hu' m.s
  exact (h.act_moving (Sharp.zero hv).family hu
    (fun _ ht => (shift_rapid (fine_scale_bd hu' ht).neg hg).fit_liftPos m.s)
    hp c 0).pos hu' m.s

/-- Probe changes little under this fine shift. Use plot Lipschitz
bound with direction scaled up to `r₀ • u`. -/
theorem probe_close (hv : Low v) (hg : K.Rapid Ep.m 0 g)
    (hb : 0 < b) (hu : K.Bd (-v - 4 * b) u) :
    K.Pays (2 * b) (m.probe c g u - m.probe c g 0) := by
  let r₀ : ℋ ℝ := K.val ^ (2 * b)
  have hr := K.pow_mag (2 * b)
  have hw : K.Fine v (r₀ • u) := (hr.bd.smul hu).fine (by price only [hb])
  have hw' := hw.mono hv.1
  have hi : K.Bd 0 r₀⁻¹ := hr.inv.bd.mono (by price only [hb])
  intro z
  have h₀ := (h.probe_plots (c := c) hv hg hw z).lip
    (fun _ ht => h.probe_bd hv hg (fine_scale_bd hw' ht) z) hi Bd.zero
    (hr.inv.bd.sub Bd.zero)
  have hr₀ [Cur] : 0 < r₀ := Real.rpow_pos_of_pos K.pos _
  simpa only [zero_add, fun [Cur] => inv_smul_smul₀ hr₀.ne' u, zero_smul] using! h₀

end Live

/-- One offset at which we prove center comparison; `b` sets a lower
gain for the Hensel comparison than the ordinary `q`. -/
structure Move (q v b : ℝ) (u : ℋ (X 3)) : Prop where
  low : Low v
  pos : 0 < b
  small : b ≤ q
  fine : K.Bd (-v - 4 * b) u

omit [Ep.SplitGood] in
theorem Move.bd (h : Move q v b u) : K.Bd 0 u :=
  h.fine.mono (by price only [h.low.1, h.pos])

omit [Ep.SplitGood] in
theorem Move.gain (h : Move q v b u) : 2 * b ≤ 2 * q := by price only [h.small]

namespace Live

variable (h : Live q r m)
include h

/-- Hence also the recentered scalar return changes little, by comparison with probe. -/
theorem ret_close (hu : Move q v b u) (hg : K.Rapid Ep.m 0 g) :
    K.Pays (2 * b)
      (m.central.ret (c + u) (shift (-u) g) - shift (-u) (m.central.ret c g)) := by
  have h₁ := (h.probe_approx (c := c) hu.low hg hu.bd).mono hu.gain
  have h₂ := h.probe_close (c := c) hu.low hg hu.pos hu.fine
  have h₃ := (h.probe_approx (c := c) hu.low hg Bd.zero).mono hu.gain
  simpa only [neg_sub, sub_add_sub_cancel, add_zero, neg_zero, shift_zero, map_sub, shift_neg']
    using pays_shift ((h₁.neg.add h₂).add h₃) (-u)

theorem act_compare (hu : Move q v b u) (hf : Sharp v f) (hx : PUnit m.s x) :
    Split m.s 0.95 (2 * b)
      (m.act (c + u) f n x -
        m.s.liftPos (shift (-u) (m.central.ret c (shift u (m.s.pos x))))) := by
  have h₀ := (h.act_approx hf hx (c + u) n).mono (δ' := 0.95)
    hu.gain (by price only [hu.gain])
  have h₁ := h.ret_close (c := c) hu (shift_rapid hu.bd hx.rapid_pos)
  simp only [shift_neg'] at h₁
  have h₂ := h₀.add (split_liftPos h₁)
  simpa only [Socket.liftPos_sub, Machine.refAct, sub_add_sub_cancel] using h₂

/-- The shifted central pilot is admissible and has small residual at
the new center, hence is close to the new pilot by scalar stability. -/
theorem site_close (hu : Move q v b u)
    (hc : Ev (‖c‖ ≤ r)) (hc' : Ev (‖c + u‖ ≤ r)) :
    K.Pays (2 * b) (m.central.site (c + u) - shift (-u) (m.central.site c)) := by
  refine h.cal.site_stable hc' ?_ ?_
  · exact (h.cal.site_admissible hc).mono fun ha => ha.shift
  · have h₁ := h.ret_close (c := c) hu (h.cal.site_rapid hc)
    have h₂ := pays_shift (((h.cal.site_pilot hc 0).ret 0).vanish.pays (2 * b)) (-u)
    simpa only [map_sub, sub_add_sub_cancel] using! h₁.add h₂

theorem pilot_close (hu : Move q v b u)
    (hc : Ev (‖c‖ ≤ r)) (hc' : Ev (‖c + u‖ ≤ r)) :
    FitTape m.s 0.95 Ep.m b
      ((m.frame (c + u) 0).pilot - (m.frame c u).pilot) := by
  intro n
  have h₁ : Tight m.s (m.frame (c + u) 0).pilot := (h.frame hc' Bd.zero).pilot
  have h₂ : Tight m.s (m.frame c u).pilot := (h.frame hc hu.bd).pilot
  refine ((h₁.sub h₂) n).renew (by norm_num) ?_
  simp only [Pi.sub_apply, Bridge.pilot, up_apply, Machine.frame, neg_zero, shift_zero,
    ← fundamental_sub, ← Socket.liftPos_sub]
  exact (split_liftPos ((h.site_close hu hc hc').mono (by price only [hu.pos]))).fundamental

variable [Ladder]

/-- Reframe the shifted site solution in a fixed scalar frame. -/
theorem reframe (hu : Move q v b u) (hf : Sharp v f)
    (hc : Ev (‖c‖ ≤ r)) (hc' : Ev (‖c + u‖ ≤ r)) :
    Loop b 0.95 Ep.m (m.frame c u) (m.pared (c + u) f) (m.tape q (c + u) f) := by
  have hl := h.tape_loop hf hc'
  have hg := h.frame hc hu.bd
  refine ⟨hg, hl.small, ?_, ⟨?_, hl.solves.residual⟩, hl.through⟩
  · refine hg.hensel (by norm_num) hu.pos (fun _ hx => h.pared_fit hf hx _)
      (fun _ hx hp => h.pared_plots (k := .arc) hf.family hx hp _) ?_
    intro x hx n
    simp only [Machine.pared, Bridge.image, up_apply, dn_apply, Machine.frame,
      ← fundamental_sub]
    exact (h.act_compare hu hf (hx _).one).fundamental
  · have he : FitTape m.s 0.95 Ep.m b (m.tape q (c + u) f - (m.frame (c + u) 0).pilot) :=
      hl.close.mono le_rfl hu.small
    simpa only [sub_add_sub_cancel] using! (he.add (h.pilot_close hu hc hc')).bd

end Live

/-- Centers remain in calibration range along the plotted shift. -/
def Along (r : ℝ) (c u : ℋ (X 3)) : Prop :=
  ∀ t : ℋ ℝ, K.Bd 0 t → Ev (‖c + t • u‖ ≤ r)

omit [Epoch] [Ep.SplitGood] in
theorem Along.start (h : Along r c u) : Ev (‖c‖ ≤ r) := by
  simpa only [zero_smul, add_zero] using h 0 Bd.zero

variable [Ladder]

namespace Live

variable (h : Live q r m)
include h

/-- Shifted-center plots of the pared site solution. -/
theorem pulse_moving {f : ℋ (ℝ → LF)} (hf : Family .arc v f)
    (hu : K.Fine v u) (hc : Along r c u) (n : ℋ ℤ) :
    Moving u (fun t => m.pulse q (c + t • u) (f t) n) := by
  obtain ⟨e, he, heu⟩ := hu.exists_bd
  let b := min q ((e - v) / 4)
  have hb : 0 < b := lt_min h.pos (by price only [he])
  have hmove {t : ℋ ℝ} (ht : K.Bd 0 t) : Move q v b (t • u) :=
    ⟨hf.low, hb, min_le_left _ _, (ht.smul heu).mono
      (by price only [show b ≤ (e - v) / 4 from min_le_right _ _])⟩
  let R : ℋ (ℝ → Tape → Tape) := fun t => m.pared (c + t • u) (f t)
  have hl {t : ℋ ℝ} (ht : K.Bd 0 t) :
      Loop b 0.95 Ep.m (m.frame c (t • u)) (R t) (m.tape q (c + t • u) (f t)) :=
    h.reframe (hmove ht) (hf.sharp ht) hc.start (hc t ht)
  let y (j : ℕ) : ℋ (ℝ → Tape) := fun t => (m.frame c (t • u)).iter (R t) j
  have hu' := hu.mono hf.low.1
  -- Iterate the reframed loop: since the correction uses a fixed
  -- operator in the scalar frame, these iterates have moving plots.
  have hp (j : ℕ) : MovingTape u (y j) := by
    induction j with
    | zero => exact h.pilot_moving hc.start hu'
    | succ j ih =>
      have hy (t : ℋ ℝ) (ht : K.Bd 0 t) : Tight m.s (y j t) :=
        (hl ht).iter_fit j
      have hR : MovingTape u (fun t => R t (y j t)) := h.pared_moving hf hu hy ih c
      have hdiff (t : ℋ ℝ) (ht : K.Bd 0 t) : Tight m.s (y j t - R t (y j t)) :=
        (hy t ht).sub ((hl ht).unit (hy t ht))
      simp only [y, Bridge.iter_succ]
      exact hR.sub (h.corr_moving hc.start hu' hdiff (ih.sub hR))
  -- Pass to the original solution in powers.
  intro z
  refine Plot.of_approx (fun a => ?_)
  obtain ⟨j, hj⟩ := exists_step hb a
  refine ⟨_, hp j n 1 z, fun t ht => ?_⟩
  exact ((hl ht).iter_err j n 1 (z + t • u)).mono hj

end Live

/-!
## Site output path
-/

namespace Machine

variable [Cur] (m : Machine)

/-- Contribution to the delivery epoch before blurring. We take out
the tilt at the site center. -/
def before (q : ℝ) (c : X 3) (f : LF) (n : ℤ) : Profile :=
  times (fun y => tilt (y - c))
    (m.column f n (m.pulse q c f (n - m.ahead)))

/-- After blurring. -/
def after (q : ℝ) (c : X 3) (f : LF) (n : ℤ) : Profile :=
  m.blur f n (m.before q c f n)

end Machine

namespace Live

variable (h : Live q r m)
include h

theorem before_fit (hf : Sharp v f) (hc : Ev (‖c‖ ≤ r)) (n : ℋ ℤ) :
    PUnit m.via (m.before q c f n) :=
  fit_times (tilt_band c) (h.hw.column.fit hf.low hf.good n (h.pulse_fit hf hc _))

theorem after_fit (hf : Sharp v f) (hc : Ev (‖c‖ ≤ r)) (n : ℋ ℤ) :
    Fit m.dst 0.95 M 0 (m.after q c f n) :=
  h.hw.blur.fit hf.low hf.good n (h.before_fit hf hc n)

theorem before_loc (hf : Sharp v f) (hc : Ev (‖c‖ ≤ r)) (n : ℋ ℤ) :
    Localized Ep.m c (m.before q c f n) :=
  ((h.hw.column.loc hf n).localized
    (h.pulse_fit hf hc _) (h.pulse_loc hf hc _)).times (tilt_band c).pays

theorem after_loc (hf : Sharp v f) (hc : Ev (‖c‖ ≤ r)) (n : ℋ ℤ) :
    Localized M c (m.after q c f n) :=
  (h.hw.blur.loc hf n).localized
    (h.before_fit hf hc n) ((h.before_loc hf hc n).mono (by price only))

theorem before_sync (hf : Sharp v f) (hf' : Sharp v f') (hc : Ev (‖c‖ ≤ r))
    (τ : RefTime) (he : τ.Agrees Ep.lfView f f') (hn : τ.has (Ep.mark n)) :
    K.Similar (m.before q c f n) (m.before q c f' (n + τ.epochs)) := by
  simp only [Machine.before, add_sub_right_comm]
  exact similar_times (tilt_band c).pays (h.hw.column.sync' hf hf'
    τ he hn (h.pulse_fit hf hc _) (h.pulse_fit hf' hc _)
    (h.pulse_sync hf hf' hc τ he (hn.epoch (h.ahead.mono fun ha => sub_le_self n ha))))

theorem after_sync (hf : Sharp v f) (hf' : Sharp v f') (hc : Ev (‖c‖ ≤ r))
    (τ : RefTime) (he : τ.Agrees Ep.lfView f f') (hn : τ.has (Ep.mark n)) :
    K.Similar (m.after q c f n) (m.after q c f' (n + τ.epochs)) :=
  h.hw.blur.sync' hf hf' τ he hn
    (h.before_fit hf hc _) (h.before_fit hf' hc _) (h.before_sync hf hf' hc τ he hn)

variable {k : PlotKind} {f : ℋ (ℝ → LF)}

theorem before_plots (hf : Family k v f) (hc : Ev (‖c‖ ≤ r)) (n : ℋ ℤ) :
    K.Plots k (fun t => m.before q c (f t) n) :=
  fun z => (Plot.const ((tilt_band c).pays z).modt).smul
    (h.hw.column.plots hf.low hf.good hf.plot n
      (fun _ ht => h.pulse_fit (hf.sharp ht) hc _) (h.pulse_plots hf hc _) z)

theorem after_plots (hf : Family k v f) (hc : Ev (‖c‖ ≤ r)) (n : ℋ ℤ) :
    K.Plots k (fun t => m.after q c (f t) n) :=
  h.hw.blur.plots hf.low hf.good hf.plot n
    (fun _ ht => h.before_fit (hf.sharp ht) hc n) (h.before_plots hf hc n)

theorem before_moving (hf : Family .arc v f) (hu : K.Fine v u)
    (hc : Along r c u) (n : ℋ ℤ) :
    Moving u (fun t => m.before q (c + t • u) (f t) n) := by
  intro z
  simp only [Machine.before, times, add_sub_add_right_eq_sub]
  exact (Plot.const ((tilt_band c).pays z).modt).smul
    (h.hw.column.moving hf hu (fun _ ht => h.pulse_fit (hf.sharp ht) (hc _ ht) _)
      (h.pulse_moving hf hu hc _) n z)

theorem after_moving (hf : Family .arc v f) (hu : K.Fine v u)
    (hc : Along r c u) (n : ℋ ℤ) :
    Moving u (fun t => m.after q (c + t • u) (f t) n) :=
  h.hw.blur.moving hf hu (fun _ ht => h.before_fit (hf.sharp ht) (hc _ ht) n)
    (h.before_moving hf hu hc n) n

end Live

section
omit [Ep.SplitGood] [Ladder]

/-- Central `column`, bundled. -/
def Central.columnLin (S : Central) : Scalar →ₗ[ℂ] Scalar :=
  { S.weight • S.pre with toFun := S.column }

theorem Central.Calibrated.column_off {S : ℋ Central} (h : Central.Calibrated S r)
    {z : ℋ (X 3)} (hz : ¬ Halo Ep.m z c) :
    Ev (S.columnLin (S.site c) z = 0) :=
  (h.site_pre_off hz).mono fun he => (congrArg (S.weight z * ·) he).trans (mul_zero _)

theorem Central.Good.column_bound {S : ℋ Central} (h : Central.Good S)
    (hg : K.Rapid d q g) : K.Pays q (S.columnLin g) := by
  have hp := h.pre.rapid (ev_cont hg) hg.pays
  intro z
  simpa only [neg_zero, zero_add] using! (h.weight.pays z).mul (hp.pays z)

theorem pos_times [Cur] (s : Socket) (g : Scalar) (x : Profile) (z : X 3) :
    s.pos (times g x) z = g z * s.pos x z :=
  congrFun (map_smul s.pos (g z) x) z

theorem tilt_sub_one {z : ℋ (X 3)} (hz : K.Bd (-Ep.m) z) :
    K.Bd (-(Ep.ε / 4)) (tilt z - 1) := by
  have hh : K.Bd (-Ep.m) (z 0) := hz.mono_left (Ev.all (norm_le_pi_norm z 0))
  refine ((τ_mag.bd.mul hh).mono (by price only)).mono_left ?_
  evt []
  rw [tilt, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

end

theorem Live.column_compare (h : Live q r m) (hf : Sharp v f) (hc : Ev (‖c‖ ≤ r))
    (n i : ℋ ℤ) :
    K.Pays q (m.via.pos (m.column f n (m.pulse q c f i)) -
      m.central.columnLin (m.central.site c)) := by
  have h₀ := (h.hw.column.approx hf.low hf.good n (h.pulse_fit hf hc i)).pos
  simp only [map_sub, Socket.pos_liftPos] at h₀
  change K.Pays _ (_ - m.central.columnLin _) at h₀
  have hr := (h.pulse_close hf hc i).rapid_pos
  simp only [map_sub, Machine.base, Socket.pos_liftPos] at hr
  have h₁ := h.cal.good.column_bound hr
  simpa only [map_sub, sub_add_sub_cancel] using
    (h₀.mono (by price only [h.pos] : q ≤ 2 * q)).add h₁

/-- Sharp positive projection of the delivered column, before blurring.
The center-relative tilt is harmless at this stage because of halo locality. -/
theorem Live.before_compare (h : Live q r m) (hf : Sharp v f) (hc : Ev (‖c‖ ≤ r))
    (n : ℋ ℤ) :
    K.Pays q (m.via.pos (m.before q c f n) - m.central.columnLin (m.central.site c)) := by
  intro z
  have h₀ := ((tilt_band c).pays z).mul (h.column_compare hf hc n (n - m.ahead) z)
  rw [neg_zero, zero_add] at h₀
  have h₁ : K.Bd (-q) ((tilt (z - c) - 1) * m.central.columnLin (m.central.site c) z) := by
    by_cases hz : Halo Ep.m z c
    · exact ((tilt_sub_one hz).mul (h.cal.good.column_bound (h.cal.site_rapid hc) z)).mono
        (by price only [h.small])
    · refine Bd.zero.congr ?_
      evt [h.cal.column_off hz] with hh
      rw [hh, mul_zero]
  refine (h₀.add h₁).congr ?_
  evt []
  rw [Machine.before, Pi.sub_apply, Pi.sub_apply, pos_times, mul_sub, sub_mul, one_mul,
    sub_add_sub_cancel]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
