module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Shallow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchTarget
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Refrain
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Decay.CoreDecay

/-!
# Reprise: one echo-limit station per launch index

`Reprise` and `RepriseOK` are fixed pre-launch data: for each index n we
have limiting auxiliary fields in both chambers, and a limiting drift
hence a scaling exponent. This limiting station repeats with the
(possibly very large) period `Refrain.T n`. It is close, uniformly
over all cycles, to the *base* station for large n.

`TracksReprise` is for actual launches at those indices. It expresses
that the fixed station is in fact asymptotic to the launched auxiliary
fields (up to an offset in total drift, hence scale), at exponential
rate. We don't need uniform rates or constants across launches.

`Reprise` and `TracksReprise` are for auxiliary fields. In particular
the E field is not yet repair-glued across the horizon.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix

sb_fix_matrix

open SmoothBranching
open Set Filter SmoothBranching.Merger
open scoped Topology ContDiff Matrix.Norms.Elementwise

class Reprise where
  i : ℕ → V 4 → Mat 4 4
  e : ℕ → V 4 → Mat 4 4
  c : ℕ → ℝ → ℝ
  ρ : ℕ → ℝ

variable [Reprise]

namespace Reprise

def gi (n : ℕ) := contracting (c n) (i n)
def ge (n : ℕ) := expanding (c n) (e n)

/-- Length at I time t (E time −t), up to bounded periodic factor,
and with actual-launch drift offset b. -/
def scale (n : ℕ) (b t : ℝ) := Real.exp b * Real.exp (-ρ n * t)

lemma scale_pos (n : ℕ) (b t : ℝ) : 0 < scale n b t := mul_pos (Real.exp_pos _) (Real.exp_pos _)

end Reprise

open Reprise Refrain
open SmoothBranching.BaseStation (P)

variable [Refrain] [BaseStation] [Stride]

structure Reprise.Valid [Target] (n : ℕ) : Prop where
  cd_i (p : V 4) : rad (sp p) < 0.1302 → ContDiffAt ℝ (order Target.r) (i n) p
  cd_e : ContDiff ℝ (order Target.r) (e n)
  cd_c : ContDiff ℝ (order Target.r) (c n)
  sliced_i (p : V 4) : rad (sp p) < 0.1302 → Sliced (i n p)
  sliced_e (p : V 4) : Sliced (e n p)
  period_i : Function.Periodic (i n) (tx (T n) 0)
  period_e : Function.Periodic (e n) (tx (T n) 0)
  step (t : ℝ) : stamp (c n) (t + T n) = stamp (c n) t - ρ n * T n
  zero : c n 0 = 0

class RepriseOK [Target] : Prop where
  valid : ∀ᶠ n in atTop, Reprise.Valid n
  tends_i (p : V 4) : rad (sp p) < 0.1302 →
    TendsCAt (order Target.r) shallow
      (fun nk p => i nk.1 (tx (nk.2 * P) 0 + p))
      BaseStation.i p
  tends_e (p : V 4) :
    TendsCAt (order Target.r) shallow
      (fun nk p => e nk.1 (tx (nk.2 * P) 0 + p))
      BaseStation.e p
  tends_c (t : ℝ) :
    TendsCAt (order Target.r) shallow
      (fun nk s => c nk.1 (nk.2 * P + s) - c nk.1 (nk.2 * P)) 0 t
  tends_ρ : Tendsto ρ atTop (𝓝 1)

variable [Run] [IField] [EField]

structure Reprise.Track (n : ℕ) (b : ℝ) : Prop where
  drift : Decay atTop id
    (jnorm (order Run.r) (fun t => IField.c n t - c n t - b))
  e_error : Decay (comap (fun p : V 4 => p 0) atBot) (fun p => p 0)
    (jnorm (order Run.r) (EField.e n - e n))
  ratio :
    Tendsto (fun k : ℕ => IField.unit n (k * T n) / scale n b (k * T n))
      atTop (𝓝 1)
  window_i (p : V 4) : rad (sp p) < 0.1302 →
    TendsCAt (order Run.r) atTop
      (fun k : ℕ => Coord.window (IField.phys n) (k * T n) (scale n b (k * T n)))
      (gi n) p
  window_e (p : V 4) :
    TendsCAt (order Run.r) atTop
      (fun k : ℕ => Coord.window (EField.phys n) (-(k * T n)) (scale n b (k * T n)))
      (ge n) p
  rate :
    ∃ r > (0:ℝ), ∀ p : V 4,
      TendsCAt (order Run.r) atTop
        (fun k : ℕ => Real.exp (r*k) •
          (Coord.window (EField.phys n) (-(k * T n)) (scale n b (k * T n)) - ge n))
        0 p
  rate_i :
    ∃ r > (0:ℝ), ∀ p : V 4, rad (sp p) < 0.1302 →
      TendsCAt (order Run.r) atTop
        (fun k : ℕ => Real.exp (r*k) •
          (Coord.window (IField.phys n) (k * T n) (scale n b (k * T n)) - gi n))
        0 p

class TracksReprise : Prop where
  often : ∀ᶠ n in atTop, ∃ b, Reprise.Track n b

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
