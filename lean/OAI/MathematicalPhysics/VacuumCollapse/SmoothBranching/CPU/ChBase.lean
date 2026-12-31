module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoTrail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.ClipRad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransport

/-!
# Wave propagators and short-step symbols: basic data types

Our wave analysis (Ch) on logarithmic windows calls for

* a propagation medium, controlling ray dynamics (`Medium`);
* the actual linear wave coefficient (`lc` with ambient calendar);
* the Green solution operator (`w`);
* short-wave formulas that also apply in clean backgrounds,
  with the additional property of being executable (`Master`).

Here we fix the interfaces without needing any of the more specific
kernel or ray-tracing machinery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Propagation medium with complete ray dynamics over logarithmic
durations from `o`. Rates are controlled over limited durations. -/
structure Medium [Scale] (o : Hy ℝ) (g : Hy Met) : Prop where
  ok : Scale.Ok
  regular {z : Hy (V 4)} :
    NearTime o (z 0) → Ev (Bichar.Regular g z)
  lives {s t : Hy ℝ} {e : Hy Phase} :
    NearTime o s → NearTime o t → Ev (e.2 ≠ 0) → Ev (Lives g s e t)
  vel {z : Hy (V 4)} {k : Hy (V 3)} :
    NearTime o (z 0) → Ev (k ≠ 0) → Lim ‖Bichar.vel (g z) k‖
  norm_cov {s : Hy ℝ} {e : Hy Phase} :
    NearTime o s → Ev (e.2 ≠ 0) →
      ‖cov g s e‖ ≐[Budget.level YY] ‖e.2‖
  lip_cov {s s' : Hy ℝ} {e e' : Hy Phase} :
    NearTime o s → NearTime o s' → Ev (e.2 ≠ 0) → Ev (e'.2 ≠ 0) →
      ‖cov g s e - cov g s' e'‖ / ‖e.2‖ ≲[Budget.level YY]
        |s - s'| + phaseErr ‖e.2‖ e e'
  /-- Separation from antipodes at nearby base points. -/
  sep_cov {s s' : Hy ℝ} {e e' : Hy Phase} :
    NearTime o s → (|s - s'| + ‖e.1 - e'.1‖ ≺[Budget.level YY] 1) →
    Ev (e.2 ≠ 0) → Ev (e'.2 ≠ 0) →
      ‖e.2‖ ≲[Budget.level YY] ‖cov g s e + cov g s' e'‖
  freq {s t : Hy ℝ} {e : Hy Phase} :
    NearTime o s → Lim (t - s) → Ev (e.2 ≠ 0) →
      ‖(ray g s e t).2‖ ≐[Budget.level YY] ‖e.2‖
  disp {s t : Hy ℝ} {e : Hy Phase} :
    NearTime o s → Lim (t - s) → Ev (e.2 ≠ 0) →
      phaseErr ‖e.2‖ (ray g s e t) e ≲[Budget.level YY] t - s
  lip_ray {s s' t t' : Hy ℝ} {e e' : Hy Phase} :
    NearTime o s → Lim (t - s) → Lim (t' - s') → Lim (s' - s) →
    Ev (e.2 ≠ 0) → Ev (e'.2 ≠ 0) →
      phaseErr ‖e.2‖ (ray g s e t) (ray g s' e' t') ≲[Budget.level YY]
        |s - s'| + |t - t'| + phaseErr ‖e.2‖ e e'

/-- Comparison to cost `d` over limited durations. -/
structure MediumNear [Scale] (o : Hy ℝ) (g g' : Hy Met) (d : Hy ℝ) : Prop where
  cov {s : Hy ℝ} {e : Hy Phase} :
    NearTime o s → Ev (e.2 ≠ 0) →
      ‖Bichar.cov g s e - Bichar.cov g' s e‖ / ‖e.2‖ ≲[sub] hh ^ d
  ray {s t : Hy ℝ} {e : Hy Phase} :
    NearTime o s → Lim (t - s) → Ev (e.2 ≠ 0) →
      phaseErr ‖e.2‖ (Bichar.ray g s e t) (Bichar.ray g' s e t) ≲[sub] hh ^ d

namespace Ch

/-- Linear wave coefficient field. -/
abbrev Coeff := V 4 → WJ.LC SymIx ℝ

/-- Periodic clip point. -/
def spot (z : V 4) : V 4 :=
  tx (z 0) (PDE.clipRad 0.1327 0.1328 (sp z))

/-- Periodic medium using coefficient data only on the 0.1328 disk. -/
def clip (c : Coeff) : Coeff :=
  fun z => c (spot z)

def metric (c : Coeff) : Met :=
  WJ.LC.met (clip c)

/-- Master perturbation clip (mark aperture). -/
def clipMark (d : Coeff) : Coeff :=
  clip fun z => PDE.cutRad 0.1303 0.1308 (sp z) • d z

theorem spot_eq {z : V 4} (hz : rad (sp z) ≤ 0.1327) : spot z = z := by
  unfold spot
  rw [PDE.clipRad_eq (by norm_num) (by norm_num) (by norm_num) hz]
  simp

theorem spot_lt (z : V 4) : rad (sp (spot z)) < 0.1328 := by
  simp only [spot, sp_tx]
  exact PDE.clipRad_lt (by norm_num) (by norm_num) _

theorem clip_eq (c : Coeff) {z : V 4} (hz : rad (sp z) ≤ 0.1327) : clip c z = c z := by
  simp only [clip, spot_eq hz]

theorem metric_eq (c : Coeff) {z : V 4} (hz : rad (sp z) ≤ 0.1327) :
    metric c z = WJ.LC.met c z := by
  simp only [metric, WJ.LC.met, clip_eq c hz]

attribute [irreducible] spot clip clipMark metric

/-- Time step for wave kernels. Used also before construction of the drum,
with a ticket model coefficient. -/
class Gait where
  step : Hy ℝ

export Gait (step)

/-- Amount to wait (in units of L) for high-wave remoteness to apply. -/
class Latency where
  wait : Hy ℝ

export Latency (wait)

/-- Green solution operator with earliest source time `l` and wave
coefficient `lc n`. We use this in the chamber over logarithmic durations.
See Ch2. -/
class Green where
  w : Hy (Fld → ℝ → CFld →ₗ[ℂ] CFld)

export Green (w)

/-- Short-step symbol formulas, for arbitrary background (including clean,
lower regularity backgrounds) and perturbation. The Master formulas are for
the positive branch; at integration frequency `k` multiply `amp` by
`exp (i (phase − y·k))` with input position `y`. -/
class Master where
  /-- Phase `c s t x k` for `clip c`, times input `s` and output `t`,
  position output `x`, spatial frequency input `k`. -/
  phase : Coeff → ℝ → ℝ → V 3 → V 3 → ℝ
  /-- Amplitude `N c d imp s t x k` of order `N`, affine in the
  coefficient perturbation `d` (including its effect on phase).
  Uses `clipMark d` and is for displacement propagation, or for velocity
  impulse if `imp`. -/
  amp : ℕ → Coeff → Coeff → Bool → ℝ → ℝ → V 3 → V 3 → Matrix SymIx SymIx ℂ

export Master (phase amp)

end Ch

/-- Ray medium of the actual reference coefficient. -/
def g₀ [Clock] [Drum] : Hy Met :=
  Ch.metric (lc 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
