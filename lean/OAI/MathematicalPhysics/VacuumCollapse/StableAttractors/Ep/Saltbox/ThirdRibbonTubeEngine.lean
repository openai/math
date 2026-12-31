module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox.ThirdRibbonTubeScript
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Shutter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonWaistDisk
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym

/-!
# Tuning the planner

Estimates on the guide in oriented tube coordinates.

* At one step (`Well` provides geometric estimates),
  control the low metric produced by the inner approximation,
  via the waist potential lemma. The tuning updates both
  gain (`Air.refit`).
* At a near fixed point (`Stop`), read off the calibration:
  tiny geodesic defect and success of the high jets.
  These are linear probes (lower the geodesic equation).
* Thus can readily transfer this from the approximation to
  any graph solution of the inner problem (`Report`).
  Null defect by integration along guide.

Surroundings: `Season` gives near fixed point using the gain.

Throughout: plot parameter `P.p`, shutter label `u` (on the guide, `ax u`),
with the scale `shutter`; estimates using `K.g` (allow subpower).
Settings `S` (a plot) determine a tube and incoming.
Here `host` is already in oriented tube coordinates.
Everything with respect to that tube: mean correction `coat`,
frequency, etc., at points of the plot.
`Ladder` (scale hierarchy) used e.g. to warrant
the high accuracy of the approximate fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate FastAdditive
open Extensions
open scoped Dominance Price

open Ribbon DraftPlan Set _root_.Filter Topology

open Lens (ax Active accel)

variable [Epoch] {n : ℕ} {P : Saltbox n} {S : Plot n}
  {u : ℋ ℝ} {Q : ℋ (X n → Fields)}

/-! ## Jets on the guide

These are `Test.J`, written with `K.g` explicitly. -/

@[expose] section
variable (P : Saltbox n) (u : ℋ ℝ)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All shutter derivatives (cap cost `R`) and variation (plot prices). -/
abbrev Jet (f : ℋ (X n → ℝ → F)) (b : ℋ ℝ) :=
  K.g.Sym ⊤ (fun z => f z.1 z.2) (P.p, u) (Sum.elim P.pc (fun _ => P.R)) b Mask.simple.left

/-- Similar, for quantities defined at points of the tube, with costs `c`. -/
abbrev Bulk (f : ℋ (X n → X 4 → F)) (c : ℋ (X 4)) (b : ℋ ℝ) :=
  K.g.Sym ⊤ (fun z => f z.1 z.2) (P.p, ax u) (Sum.elim P.pc c) b Mask.simple.left

/-! Bulk costs for host and mean correction respectively. The latter
has the inverse waist scale cost in transverse directions. -/

def slow : ℋ (X 4) := fun _ => P.R

def fast : ℋ (X 4) := P.T.s.core P.R

end

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℋ (X n → X 4 → F)} {c : ℋ (X 4)} {b : ℋ ℝ}

lemma Bulk.ax (hf : P.Bulk u f c b)
    (hc : ∀ [Cur], c 0 = P.R := by intros; rfl) :
    P.Jet u (fun q v => f q (ax v)) b := by
  refine hf.fiber (g := fun z => Lens.ax z.2) (.xcons (f := Prod.snd) ?_ (.const 0))
  simp only [hc]
  exact Gauge.Fits.snd_proj

lemma Bulk.partialD (hf : P.Bulk u f c b) (i) :
    P.Bulk u (fun q => pd i (f q)) c (b * c i) :=
  hf.pd_fiber i le_top

lemma Jet.left {g : ℋ (X n → F)} (hg : K.g.Sym ⊤ g P.p P.pc b Mask.simple) :
    P.Jet u (fun q _ => g q) b := hg.extra _ _

lemma Jet.right {g : ℋ (ℝ → F)} (hg : K.g.Sym ⊤ g u (fun _ => P.R) b) :
    P.Jet u (fun _ => g) b :=
  hg.comp (f := Prod.snd) Gauge.Fits.snd_proj

lemma Jet.amt {g : ℋ (X n → ℝ → F)} (hg : P.Jet u g b) :
    K.g.Dom (g P.p u) b := hg.val

end

lemma Jet.half {f : ℋ (X n → ℝ → ℝ)} {b : ℋ ℝ} (hf : P.Jet u f b) :
    P.Jet u (fun q v => f q v / 2) b := by
  simp only [div_eq_mul_inv]
  exact (hf.mul (.fixed ((2 : ℝ)⁻¹))).mono (by dominance only)

lemma Jet.slot {g : ℋ (X n → ℝ → Mat 4)} {b : ℋ ℝ} (hg : P.Jet u g b) (i j) :
    P.Jet u (fun q v => g q v i j) b :=
  (hg.apply i).apply j

/-! ## Scales and targets -/

@[expose] section
variable (P : Saltbox n)

/-! Error scale after deep approximation, loss for the waist estimates,
shutter taper, shutter density W, cushioned denominator for jet update. -/

def depth : ℋ ℝ := P.T.s.err Context.count

def loss : ℋ ℝ := P.R ^ (10 ^ 35 : ℝ)

def fadeout : ℋ (ℝ → ℝ) := Shutter.T shutter P.ℓ

def lamp : ℋ (ℝ → ℝ) := Shutter.W shutter

def denom : ℋ (ℝ → ℝ) := fun y => lamp y + P.ℓ ^ (0.95 : ℝ)

end

section
variable (P : Saltbox n)

lemma depth_cost [Ladder] : K.g.Dom P.depth (H.val ^ (-20 : ℝ)) := by
  refine .of_le ?_
  evt []
  change ‖(R0 ^ (-0.01 : ℝ)) ^ Context.count‖ ≤ _
  unfold Context.count R0 σ0
  have hp := H.pos
  rw [← Real.rpow_mul hp.le, ← Real.rpow_mul_natCast hp.le, Real.norm_of_nonneg (by positivity)]
  refine (Real.rpow_le_rpow_of_exponent_le H.one_lt.le ?_).trans (le_abs_self _)
  price only

/-- Aperture scaling affordable through nonpadded harmonic range. -/
lemma zoom (j : ℕ) (hj : j < txJ) :
    K.g.Dom ((P.ℓ / aperture P.h) ^ j) (P.ℓ ^ (-0.001 : ℝ)) := by
  refine .of_le ?_
  evt [P.price] with hp
  change ‖(waist P.h / aperture P.h) ^ j‖ ≤ |waist P.h ^ (-0.001 : ℝ)|
  unfold aperture apε
  price +logs only [H.one_lt, hp, hj]

variable (u : ℋ ℝ)

lemma lamp_nn : Ev (0 ≤ lamp u) := .all (Shutter.W_nonneg shutter_pos _)

lemma denom_pos : Ev (0 < P.denom u) := by
  evt [lamp_nn u, P.waist_pos]
  unfold denom
  positivity

lemma covers : K.g.Dom (P.ℓ ^ (0.95 : ℝ)) (P.denom u) := by
  unfold denom; dominance only [P.waist_pos, lamp_nn u]

end

@[expose] def veer (P : Saltbox n) : ℋ (X n → ℝ → X 4) :=
  fun q => (P.C q).veer

namespace Well
variable (h : P.Well S)
include h

lemma scales :
    Ev (1 < P.R) ∧ Ev (0 < P.ℓ) ∧ K.g.Dom (P.R ^ (10 ^ 50 : ℝ)) P.ℓ⁻¹ :=
  ⟨show Ev (1 < P.T.R) by dominance only [h.test.sep],
    P.waist_pos,
    show P.T.K.g.Dom (P.T.R ^ (10 ^ 50 : ℝ)) P.T.s.ℓ⁻¹ by dominance only [h.test.sep]⟩

lemma upgrade : K.g.Dom shutter⁻¹ P.R :=
  show P.T.K.g.Dom P.T.s.r⁻¹ P.T.R by dominance only [h.test.sep]

lemma fast_max (i) : K.g.Dom (P.fast i) P.ℓ⁻¹ :=
  (h.test.core i).2.2

private lemma reg : Shutter.Reg K shutter P.ℓ := Shutter.reg h.test.good

variable (u : ℋ ℝ)

lemma fade : K.g.Dom (P.fadeout u) 1 := by
  refine .of_le ?_
  evt [h.reg.T_mag] with ht
  unfold fadeout
  rw [Real.norm_of_nonneg (le_trans (by positivity) (ht u).1), abs_one]
  exact (ht u).2

lemma fading :
    K.g.Dom ((P.fadeout u) ^ 2 / shutter) (lamp u + P.ℓ ^ 59) := h.reg.T_W _

lemma dark [Ladder] : K.g.Dom (P.fadeout entryU ^ 2) speck := by
  have he : Ev (lamp entryU = 0) := by
    evt []
    exact Shutter.W_eq_zero shutter_pos (by unfold entryU origin; price only [shutter_pos])
  unfold speck; dominance only [h.fading entryU, he, P.waist_pos, P.charge]

/-- Taper squared absorbed even after paying for a shutter width. -/
lemma opened :
    K.g.Dom ((P.fadeout u) ^ 2 / shutter) (P.denom u) := by
  unfold denom
  dominance only [h.fading u, h.scales, lamp_nn u]

lemma lamp_jet : P.Jet u (fun _ => lamp) (P.fadeout u ^ 2 / shutter) :=
  Jet.right ((h.reg.W_sym _).cost (fun _ => h.upgrade))

lemma inverse_jet : P.Jet u (fun _ v => (P.denom v)⁻¹) (P.denom u)⁻¹ :=
  Jet.right ((h.reg.inv_sym _).cost (fun _ => h.upgrade))

lemma lamp_strength : K.g.Dom (lamp u) P.R :=
  (h.lamp_jet u).amt.trans (by dominance only [h.upgrade, h.fade u])

lemma veer_taper : P.Jet u P.veer (P.fadeout u ^ 2 / shutter) := by
  have hk := (h.lamp_jet u).half.smul (Jet.left h.ann.w)
  exact ((Gauge.Sym.zero.prodMk (hk.prodMk .zero)).clm (ixtCLM ℝ)).mono (by dominance only)

/-- Calibration target matches the denominator needed below, up to a small power. -/
lemma aim_jet (j) :
    P.Jet u (fun q v => (P.C q).aimHess v j) (P.ℓ ^ (-0.001 : ℝ) * P.denom u) := by
  by_cases hj : j < txJ
  · have hc := ((Jet.left h.turn_factor).mul (h.lamp_jet u)).mul (.const (P.zoom j hj))
    exact (hc.smul (Jet.left (h.harmonic j))).mono (by dominance only [h.opened u])
  · simp only [Context.aimHess, Context.harmonic, dite_eq_right hj, smul_zero]
    exact Gauge.Sym.zero

end Well

/-! ## Tuner for motion -/

omit [Epoch] in
lemma response_apply (g) (a) (y) (i) :
    response g a y i = a y * (pd 0 g (ax y) 0 i - pd i g (ax y) 0 0 / 2)
      + deriv a y * g (ax y) i 0 := by
  unfold response Lens.lc
  ring

abbrev Grounds (n : ℕ) := ℋ (X n → X 4 → Mat 4)

@[expose] section
variable (P : Saltbox n) (S : Plot n)

/-- Mean metric correction from deep approximation. -/
def coat : Grounds n := fun q => (P.C q).coat (S q)

/-- Lowered acceleration on guide. -/
def reply (g : Grounds n) : ℋ (X n → ℝ → X 4) :=
  fun q => response (g q) (P.freq S q)

/-- Motion update. -/
def err : ℋ (X n → ℝ → X 4) :=
  fun q => (P.C q).error (S q)

/-- `Well` estimates of a step; shutter label in range. -/
structure Air (u : ℋ ℝ) : Prop extends P.Well S where
  label : P.T.Label u

end

namespace Air
variable (h : P.Air S u)
include h

lemma poise : P.Poise S u := h.poised h.label

lemma base : P.Bulk u (P.host S) P.slow 1 := h.poise.high

lemma speed : P.Jet u (P.freq S) 1 := h.poise.speed

lemma rate : P.Jet u (fun q => deriv (P.freq S q)) P.R := by
  simpa only [one_mul] using! h.speed.pd_fiber () le_top

lemma nonsing : Ev ((P.host S P.p (ax u)).det ≠ 0) := by dominance only [h.poise.det]

lemma inv : P.Jet u (fun q v => (P.host S q (ax v)).inv) 1 := by
  refine h.base.ax.mat_inv h.nonsing ?_
  have hd : K.g.Dom (P.host S P.p (ax u)).det⁻¹ 1 := by dominance only [h.poise.det]
  exact (h.base.val.mat_inv hd).trans (by dominance only)

lemma hollow : P.T.Hollow (ax u) := by
  refine ⟨h.label, ?_⟩
  evt [P.waist_pos] with hp
  rw [← axis_eq, xx_ixt, ixt_last, abs_zero, norm_zero]
  exact ⟨hp.le, hp.le⟩

variable [Ladder]

/-- Waist lemma applies to this coat. -/
lemma waist : P.T.WaistEst P.p (P.ann S) (P.coat S) := by
  have hs : P.T.Strong P.p (P.tube S) (P.incoming S) (P.approx S) :=
    Test.strong_approx h.test.toValid h.geometry h.incoming
      (show K.g.Dom P.depth (P.ℓ ^ 2) by dominance only [P.depth_cost, P.waist_pos, P.charge])
  exact (Test.waist_est h.test h.geometry h.fermi h.ann
    (lift := fun q => (P.C q).b.2.2) hs).1

lemma total_coat :
    P.Bulk u (P.coat S) P.fast (P.ℓ * P.loss * P.fadeout u ^ 2) :=
  h.waist.all _ h.hollow

/-- In non-transverse directions, derivatives of coat still small. -/
lemma lane (j) (he : j = 0 ∨ j = 3) :
    P.Jet u (fun q v => pd j (P.coat S q) (ax v)) (P.ℓ ^ (0.07 : ℝ) * P.fadeout u ^ 2) := by
  refine (h.total_coat.partialD j).ax.mono ?_
  unfold loss
  rcases he with rfl | rfl <;>
    exact (show K.g.Dom (_ * P.R) _ by dominance only [h.scales])

lemma center (j) :
    P.Jet u (fun q v =>
      pd (tx j) (P.coat S q) (ax v) 0 0 - lamp v * (P.C q).w j)
      (P.ℓ ^ (0.07 : ℝ) * P.fadeout u ^ 2) := by
  simpa only [axis_eq] using! h.waist.center _ h.label j

lemma torque (i) :
    P.Jet u (fun q v => pd i (P.coat S q) (ax v) 0 0 / 2 - P.veer q v i)
      (P.ℓ ^ (0.07 : ℝ) * P.fadeout u ^ 2) := by
  unfold veer Context.veer Context.flash
  cases i using tx_cases
  · simp only [ixt_zero, sub_zero]
    exact ((h.lane _ (.inl rfl)).slot _ _).half
  · rename_i j
    simp only [ixt_tx, Pi.smul_apply, smul_eq_mul]
    exact (h.center j).half.congr (Ev.all (Eventually.of_forall fun z => by
      dsimp only [lamp]
      ring))
  · simp only [ixt_last, sub_zero]
    exact ((h.lane _ (.inr rfl)).slot _ _).half

/-- In lowered equation: contribution of coat = minus frequency times veer plus small.
The crucial term: half transverse derivative of the uu entry,
given by waist lemma; see `center` and `torque`. -/
lemma compensated :
    P.Jet u (fun q v => P.reply S (P.coat S) q v + P.freq S q v • P.veer q v)
      (P.ℓ ^ (0.07 : ℝ) * P.fadeout u ^ 2) := by
  refine Gauge.Sym.pi (fun i => ?_)
  have combine (a b d f g : ℝ) : a * (f - g) + d + a * b = a * (f - (g - b)) + d := by ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, reply, response_apply, combine]
  have hf := ((h.lane _ (.inl rfl)).slot 0 i).sub (h.torque i)
  refine ((h.speed.mul hf).mono (by dominance only)).add ?_
  exact (h.rate.mul (h.total_coat.ax.slot i 0)).mono
    (by unfold loss; dominance only [h.scales])

/-- Motion update thus gains, even with taper squared. -/
lemma motion_taper : P.Jet u (P.err S) (P.ℓ ^ (0.07 : ℝ) * P.fadeout u ^ 2) :=
  (h.inv.mv h.compensated).mono (by dominance only)

lemma motion_est : P.Jet u (P.err S) (P.ℓ ^ (0.04 : ℝ)) :=
  h.motion_taper.mono (by dominance only [h.scales, h.fade u])

end Air

/-! ## High transverse calibration jets -/

@[expose] section

/-- Weighted Hessian jets along guide (`pulse`). -/
def series (P : Saltbox n) (g : Grounds n) (j : ℕ) (i : Fin 2) :
    ℋ (X n → ℝ → ℝ) :=
  fun q v => pulse P.ℓ (ax v) (g q) j i

end

namespace Bulk
variable {g : Grounds n} {c : ℋ (X 4)} {t : ℋ ℝ}

lemma repeated (hg : P.Bulk u g c t) (i) (j : ℕ) :
    P.Bulk u (fun q => pds (List.replicate j i) (g q)) c (t * c i ^ j) := by
  induction j with
  | zero => simp only [pow_zero, mul_one]; exact hg
  | succ j ih => simp only [pow_succ, ← mul_assoc]; exact ih.partialD _

lemma weighted (hg : P.Bulk u g c t) (j i)
    (hc : ∀ [Cur], c 0 = P.R := by intros; rfl) :
    P.Jet u (P.series g j i) (t * c (tx i) * c (tx 0) * (P.ℓ * c (tx 0)) ^ j) := by
  have hp := ((hg.partialD (tx i)).repeated (tx 0) (j + 1)).ax hc
  refine (Gauge.Sym.mul (.const .refl) (hp.slot 0 0)).mono ?_
  simp only [pow_succ, mul_pow]
  dominance only

end Bulk

omit [Epoch] in
lemma pow_small {a : ℋ ℝ} (ha : K.g.Dom a 1) (j : ℕ) : K.g.Dom (a ^ j) 1 := by
  simpa only [one_pow] using ha.pow j

namespace Air
variable (h : P.Air S u)
include h

lemma ratio (j : ℕ) : K.g.Dom ((P.ℓ * P.R) ^ j) 1 := pow_small (by dominance only [h.scales]) j

lemma host_series (j i) :
    P.Jet u (P.series (P.host S) j i) (P.R ^ 2) :=
  (h.base.weighted j i).mono (by unfold slow; dominance only [h.ratio j])

/-- When W is at most one, host series doesn't even cost cap powers
(at value level); for the Hessian itself this uses special geometry
(`quiet` in `Poise`). -/
lemma host_quiet (hw : Ev (lamp u ≤ 1)) (j i) :
    K.g.Dom (P.series (P.host S) j i P.p u) 1 := by
  cases j with
  | zero => simp only [series, pulse, pow_zero, one_mul]; exact h.poise.quiet hw i
  | succ j =>
    exact (h.base.weighted (j + 1) i).amt.trans (by
      simp only [slow, pow_succ]
      dominance only [h.ratio j, h.scales])

end Air

@[expose] section
variable (P : Saltbox n) (S : Plot n)
  (j : Fin Lens.modes) (i : Fin 2)

/-! The calibration coefficient update `adjusted` is `rebatePart`
minus ℓ times host series, all divided by `denom`. -/

def remainder : ℋ (X n → ℝ → ℝ) :=
  fun q v => P.ℓ * P.series (P.coat S) j i q v - lamp v * (S q v).2 j i

def rebatePart : ℋ (X n → ℝ → ℝ) :=
  fun q v => P.ℓ * (P.C q).aimHess v j i - P.remainder S j i q v

def adjusted : ℋ (X n → ℝ → ℝ) := fun q v => (P.update S q v).2 j i

end

namespace Air
variable [Ladder] (h : P.Air S u)
include h

/-- Waist lemma for higher than dipole. -/
lemma rem (j i) :
    P.Jet u (P.remainder S j i) (P.ℓ ^ (0.07 : ℝ) * P.denom u) := by
  have hc := h.waist.jets _ h.label j i
  simp only [axis_eq, pow_succ' _ j.val, mul_assoc] at hc
  refine hc.mono ?_
  change K.g.Dom (P.ℓ ^ (0.07 : ℝ) * P.fadeout u ^ 2) _
  dominance only [h.opened u]

lemma rebate_est (j i) :
    P.Jet u (P.rebatePart S j i) (P.ℓ ^ (0.07 : ℝ) * P.denom u) :=
  (((Gauge.Sym.const .refl).mul ((h.aim_jet u j).apply i)).mono
    (by dominance only [h.scales])).sub (h.rem j i)

omit [Ladder] in
lemma correction (j i) :
    P.Jet u (fun q v => P.ℓ * P.series (P.host S) j i q v)
      (P.ℓ ^ (0.04 : ℝ) * P.denom u) :=
  ((Gauge.Sym.const .refl).mul (h.host_series _ _)).mono
    (by dominance only [h.scales, P.covers u])

/-- Gain on calibration coefficient update; even for the contribution
from host (`correction`) can afford the denominator. -/
lemma adjusted_est (j i) :
    P.Jet u (P.adjusted S j i) (P.ℓ ^ (0.04 : ℝ)) := by
  have hn := ((h.rebate_est j i).mono (by dominance only [h.scales])).sub (h.correction j i)
  exact ((h.inverse_jet u).mul hn).mono (by dominance only)

omit [Ladder] in
lemma cushion (j i) :
    K.g.Dom (P.ℓ * P.series (P.host S) j i P.p u) (P.ℓ ^ (0.05 : ℝ) * P.denom u) := by
  by_cases hw : Ev (lamp u ≤ 1)
  · dominance only [h.host_quiet hw j i, P.covers u, h.scales]
  · have hb : Ev (1 ≤ P.denom u) := by
      evt [Ev.not_iff.mpr hw, P.waist_pos] with hw hp
      exact (lt_of_not_ge hw).le.trans (le_add_of_nonneg_right (Real.rpow_nonneg hp.le _))
    dominance only [(h.host_series j i).amt, hb, h.scales]

/-- Sharper value estimate. When denominator is small we can
improve host series via quiet (see `cushion`).
Used to control the calibration error due to cushioning. -/
lemma adjusted_val (j i) :
    K.g.Dom (P.adjusted S j i P.p u) (P.ℓ ^ (0.05 : ℝ)) := by
  change K.g.Dom ((P.denom u)⁻¹ * (P.rebatePart S j i P.p u -
    P.ℓ * P.series (P.host S) j i P.p u)) _
  dominance only [h.cushion j i, (h.rebate_est j i).amt, h.scales]

/-- Combined gain on both updates. -/
lemma refit :
    P.T.J P.p (P.update S) u 0 (fun _ => P.R) (P.ℓ ^ (0.04 : ℝ)) :=
  h.motion_est.prodMk (.pi fun j => .pi fun i => h.adjusted_est j i)

end Air

/-! ## At fixed point -/

lemma Well.air (h : P.Well S) (hu : Active u) : P.Air S u := ⟨h, active_label hu⟩

section
omit [Epoch]

lemma lower {g : X 4 → Mat 4} {a} {y} (hd : (g (ax y)).det ≠ 0) :
    (g (ax y)).mv (accel g a y) = response g a y := by
  rw [accel, Mat.mv_add, Mat.mv_smul, Mat.mv_smul]
  ext i
  rw [response, Lens.lower_lc hd]
  simp [Mat.mv, add_comm]

lemma screen_veer {g : Mat 4}
    (hs : ∀ i j, g i (tx j) = if i = tx j then 1 else 0) (k : X 2) :
    g.mv (ixt 0 k 0) = ixt 0 k 0 := by
  ext i
  rw [Mat.mv, sum_tx, ixt_zero, ixt_last, mul_zero, mul_zero, zero_add, add_zero]
  cases i using tx_cases
  · simp [hs, Ne.symm (tx_ne_zero _), ixt_zero]
  · simp [hs, tx_inj]
  · simp [hs, Ne.symm (tx_ne_last _), ixt_last]

end

/-- At high accuracy fixed point and active shutter label. -/
structure Stop (P : Saltbox n) (S : Plot n) (u : ℋ ℝ) : Prop extends P.Air S u where
  active : Active u
  fixed : P.Fixed S

namespace Stop
variable (h : P.Stop S u)
include h

lemma precision : K.g.Dom (P.update S P.p u - S P.p u) speck := h.fixed u h.active

lemma margin : K.g.Dom (P.err S P.p u - (S P.p u).1) speck :=
  h.precision.fst

lemma leftover (j : Fin Lens.modes) (i : Fin 2) :
    K.g.Dom (P.adjusted S j i P.p u - (S P.p u).2 j i) speck :=
  (h.precision.snd.coord j).coord i

/-- Motion: lowered accelerations for host and coat sum to
host metric applied to motion step error (update minus setting). -/
lemma balance :
    K.g.Dom (P.reply S (P.host S) P.p u + P.reply S (P.coat S) P.p u) speck := by
  refine ((h.base.val.mv h.margin).trans (by dominance only)).congr ?_
  evt [h.nonsing, h.poise.force, h.poise.screen] with hd he hs
  let m := P.host S P.p (ax u)
  let k := (P.C P.p).veer u
  have hk : m.mv k = k := screen_veer hs _
  unfold reply
  rw [← lower hd, he]
  change m.mv (m.inv.mv (_ + _ • k) - _) = _
  rw [Mat.mv_sub, Mat.mv_inv_mv hd, Mat.mv_sub, Mat.mv_smul, hk]
  exact (add_sub_assoc ..).trans (add_comm ..)

variable [Ladder]

/-- Jets: calibration off by subpower at worst. Indeed
ℓ times calibration discrepancy (d) recovers the step error
(times minus shutter density) up to ℓ^0.95 times update.
This is why we sharpened the update value estimate through quiet. -/
lemma residual (j : Fin Lens.modes) (i : Fin 2) :
    K.g.Dom (P.series (P.host S) j i P.p u +
      P.series (P.coat S) j i P.p u - (P.C P.p).aimHess u j i) 1 := by
  let f : ℋ ℝ := P.series (P.host S) j i P.p u
  let g : ℋ ℝ := P.series (P.coat S) j i P.p u
  let y : ℋ ℝ := (P.C P.p).aimHess u j i
  let d : ℋ ℝ := f + g - y
  let a : ℋ ℝ := P.adjusted S j i P.p u
  let c : ℋ ℝ := (S P.p u).2 j i
  have he : Ev (P.ℓ * d = -(lamp u * (a - c) + P.ℓ ^ (0.95 : ℝ) * a)) := by
    evt [P.denom_pos u] with hp
    have hh : P.denom u * a = (P.ℓ * y - (P.ℓ * g - lamp u * c)) - P.ℓ * f :=
      mul_inv_cancel_left₀ hp.ne' _
    unfold d
    unfold denom at hh
    linear_combination hh
  have ha : K.g.Dom a (P.ℓ ^ (0.05 : ℝ)) := h.adjusted_val j i
  have hb : K.g.Dom (a - c) (H.val ^ (-10 : ℝ)) := h.leftover j i
  change K.g.Dom d 1
  dominance only [he, ha, hb, h.scales, P.charge, h.lamp_strength u]

/-- Host acceleration matches planned turn rate,
up to an error with onset control. Uses smallness
of motion tuner (from fixed point and tapered gain). -/
lemma host_force :
    K.g.Dom
      (accel (P.host S P.p) (P.freq S P.p) u - (P.C P.p).a0 • P.veer P.p u)
      (P.ℓ + P.fadeout u ^ 2) := by
  let b : ℋ ℝ := P.ℓ + P.fadeout u ^ 2
  have hd : K.g.Dom (S P.p u).1 b := by
    unfold b
    have hm := h.margin
    unfold speck at hm
    dominance only [hm, h.motion_taper.amt, h.scales, P.charge]
  have hk : K.g.Dom ((P.freq S P.p u - (P.C P.p).a0) • P.veer P.p u) b :=
    (h.poise.speed_diff.smul (h.veer_taper u).amt).trans
      (by unfold b; dominance only [P.waist_pos])
  refine (hk.sub hd).congr ?_
  evt [h.poise.force] with he
  rw [he, sub_smul]
  exact sub_right_comm ..

end Stop

/-! ## Passing to graph solutions -/

@[expose] section
variable (P : Saltbox n) (S : Plot n) (Q : ℋ (X n → Fields))

/-! Low metric with graph solution; change vs approximation;
square norm for velocity including frequency factor. -/

def total : Grounds n :=
  fun q => P.host S q + (P.tube S q).pX (P.C q).O (Q q)

def delta : Grounds n :=
  fun q => (P.tube S q).pX (P.C q).O (Q q - P.approx S q)

def mass : ℋ (ℝ → ℝ) :=
  fun y => P.freq S P.p y ^ 2 * P.total S Q P.p (ax y) 0 0

/-- Also given a graph solution. -/
structure Report (u : ℋ ℝ) : Prop extends P.Stop S u where
  graph : P.T.Graph P.p (P.tube S) (P.incoming S) Q
end

namespace Report
variable [Ladder] (h : P.Report S Q u)
include h

/-- Tiny change, thus linear probes of it are affordable too. -/
lemma extra : P.Bulk u (P.delta S Q) P.fast (H.val ^ (-20 : ℝ)) := by
  have hh : P.T.Rig P.p (P.tube S) (P.ann S) :=
    ⟨⟨h.test, h.geometry, h.ann⟩, h.fermi⟩
  refine (hh.pX_all (h.graph.close DraftPlan.Context.count) h.hollow).mono ?_
  change K.g.Dom (P.depth * (P.ℓ * P.loss * P.fadeout u ^ 2)) (H.val ^ (-20 : ℝ))
  unfold loss; dominance only [P.depth_cost, h.fade u, h.scales]

lemma extra_jets (j i) :
    P.Jet u (P.series (P.delta S Q) j i) 1 := by
  refine (h.extra.weighted _ _).mono ?_
  have ht := h.fast_max (tx 0)
  have hb : K.g.Dom ((P.ℓ * P.fast (tx 0)) ^ j) 1 :=
    pow_small (by dominance only [ht]) j
  dominance only [hb, ht, h.fast_max (tx i), P.charge, P.waist_pos]

lemma extra_response :
    P.Jet u (P.reply S (P.delta S Q)) speck := by
  have hd (i) : P.Jet u (fun q v => pd i (P.delta S Q q) (ax v)) speck :=
    (h.extra.partialD i).ax.mono (by
      unfold speck; dominance only [h.fast_max i, P.charge, P.waist_pos])
  refine Gauge.Sym.pi (fun i => ?_)
  simp only [reply, response_apply]
  have hf := ((hd 0).slot 0 i).sub ((hd i).slot 0 0).half
  refine ((h.speed.mul hf).mono (by dominance only)).add ?_
  exact (h.rate.mul (h.extra.ax.slot i 0)).mono
    (by unfold speck; dominance only [h.scales, P.charge])

omit h [Ladder] in
lemma superpose [Cur] (q) :
    P.total S Q q = P.host S q + P.coat S q + P.delta S Q q := by
  rw [total, add_assoc, delta]
  refine congrArg _ (funext fun y => ?_)
  rw [Pi.add_apply, Test.pX_sub]
  exact (add_sub_cancel _ _).symm

lemma regular (k : ℕ) :
    Ev (CAt k (P.host S P.p) (ax u) ∧ CAt k (P.coat S P.p) (ax u) ∧
      CAt k (P.delta S Q P.p) (ax u)) :=
  (h.base.onFiber.uc _ le_top).and ((h.total_coat.onFiber.uc _ le_top).and
    (h.extra.onFiber.uc _ le_top))

omit h [Epoch] [Ladder] in
lemma response_add {g p : X 4 → Mat 4} {y} (hg : CAt 1 g (ax y)) (hp : CAt 1 p (ax y)) (a) :
    response (g + p) a y = response g a y + response p a y := by
  ext i
  change response (fun y => g y + p y) _ _ _ = _
  simp only [response_apply, Pi.add_apply,
    pd_add _ (hg.differentiableAt (by simp)) (hp.differentiableAt (by simp))]
  ring

lemma response_est : K.g.Dom (P.reply S (P.total S Q) P.p u) speck := by
  refine (h.balance.add h.extra_response.amt).congr ?_
  evt [h.regular 1] with hr
  obtain ⟨hg, hp, hd⟩ := hr
  dsimp only [reply]
  rw [superpose, ← response_add hg hp]
  exact (response_add (hg.add hp) hd _).symm

omit h [Epoch] [Ladder] in
lemma pulse_add {g p : X 4 → Mat 4} {x : X 4} (ℓ : ℝ) (j : ℕ) (i)
    (hg : CAt ((j + 2 : ℕ) : ℕ∞) g x) (hp : CAt ((j + 2 : ℕ) : ℕ∞) p x) :
    pulse ℓ x (g + p) j i = pulse ℓ x g j i + pulse ℓ x p j i := by
  let w := List.replicate (j + 1) (tx 0) ++ [tx i]
  rw [← show w.length = j + 2 by simp [w]] at hg hp
  have he := congrFun (congrFun (pds_add w hg hp) 0) 0
  simp only [w, pds_append, Pi.add_apply] at he
  rw [pulse, pulse, pulse, ← mul_add]
  exact congrArg _ he

/-- Calibration jets accurate for graph solution, by linearity. -/
lemma calibrated (j : Fin Lens.modes) (i) :
    K.g.Dom (P.series (P.total S Q) j i P.p u - (P.C P.p).aimHess u j i) 1 := by
  refine ((h.residual j i).add (h.extra_jets j i).amt).congr ?_
  evt [h.regular (j.val + 2)] with hd
  obtain ⟨hg, hp, hd⟩ := hd
  dsimp only [series]
  rw [superpose, sub_add_eq_add_sub, ← pulse_add _ _ _ hg hp]
  exact congrArg (· - _) (pulse_add _ _ _ (hg.add hp) hd).symm

/-- Tiny lowered geodesic defect. -/
lemma geod (k) :
    H.Bd (-4) (P.freq S P.p u * Lens.lc (P.total S Q P.p) (ax u) k 0 0 +
      deriv (P.freq S P.p) u * P.total S Q P.p (ax u) k 0) := by
  let r : ℋ ℝ := P.reply S (P.total S Q) P.p u k
  have hr : K.g.Dom r (H.val ^ (-10 : ℝ)) := h.response_est.coord k
  change H.Bd _ r
  dominance only [hr]

end Report

/-! ## Mass at the guide -/

lemma span_width (hu : Active u) : K.g.Dom (u - entryU) shutter := by
  unfold Active at hu; unfold entryU origin; dominance only [hu]

lemma in_span (hu : Active u) {v : ℋ ℝ} (hv : Ev (v ∈ uIcc entryU u)) : Active v := by
  evt [hu, active_entry, hv] with hu he hv
  exact abs_le.mpr (ordConnected_Icc.uIcc_subset (abs_le.mp he) (abs_le.mp hu) hv)

omit [Epoch] in
lemma mass_step {g : X 4 → Mat 4} {a : ℝ → ℝ} {y : ℝ}
    (hg : DifferentiableAt ℝ g (ax y)) (ha : DifferentiableAt ℝ a y) :
    HasDerivAt (fun v => a v ^ 2 * g (ax v) 0 0)
      (2 * a y * response g a y 0) y := by
  have hm : HasDerivAt (fun v => g (ax v) 0 0) (pd 0 g (ax y) 0 0) y :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hg.along_time 0) 0
  refine (ha.hasDerivAt.pow 2).mul hm |>.congr_deriv ?_
  rw [response_apply, Pi.pow_apply]
  ring

namespace Report
variable [Ladder] (h : P.Report S Q u)
include h

lemma mass_d :
    Ev (HasDerivAt (P.mass S Q)
      (2 * P.freq S P.p u * P.reply S (P.total S Q) P.p u 0) u) := by
  evt [h.regular 1, h.speed.onFiber.uc 1 le_top] with hd ha
  apply mass_step _ (ha.differentiableAt (by simp))
  obtain ⟨hg, hp, hd⟩ := hd
  rw [superpose]
  exact ((hg.add hp).add hd).differentiableAt (by simp)

omit [Ladder] in
lemma move {v} (hv : Active v) : P.Report S Q v :=
  ⟨⟨h.air hv, hv, h.fixed⟩, h.graph⟩

lemma mass_entry : K.g.Dom (P.mass S Q entryU) speck := by
  have k := h.move active_entry
  have he : K.g.Dom (P.total S Q P.p (ax entryU) 0 0) speck := by
    refine ((((k.total_coat.val.trans ?_).add (k.extra.val.trans ?_)).coord 0).coord 0).congr ?_
    · unfold loss; dominance only [h.dark, h.scales]
    · unfold speck; dominance only
    · evt [h.start] with he
      simp only [superpose, Pi.add_apply, he, zero_add]
  exact ((k.speed.amt.pow 2).mul he).trans (by dominance only)

lemma mass : K.g.Dom (P.mass S Q u) speck := by
  refine Gauge.Dom.mvt_end h.mass_entry (by dominance only [span_width h.active]) ?_
  intro v hv
  have k := h.move (in_span h.active hv)
  refine ⟨_, k.mass_d, ?_⟩
  have ha : K.g.Dom (P.freq S P.p v) 1 := k.speed.amt
  dominance only [ha, k.response_est.coord 0]

/-- Null defect too: integrating along guide,
derivative of `mass` given by `response`, and at
entrance we have host-null plus tiny corrections (taper small). -/
lemma null :
    H.Bd (-4) (P.total S Q P.p (ax u) 0 0) := by
  have he : K.g.Dom (P.freq S P.p u ^ 2 * P.total S Q P.p (ax u) 0 0)
      (H.val ^ (-10 : ℝ)) := h.mass
  dominance only [he, h.poise.speed_lo]

end Report

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox
