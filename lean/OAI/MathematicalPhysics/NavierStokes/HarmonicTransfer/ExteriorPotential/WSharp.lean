module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.PreservationByGraphConversion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalRegionsForPotentialFlow
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Definition
public import OAI.Analysis.AsymptoticField.FourierTransform.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative

/-!
# Sharp interior and weighted vacuum estimates

For the interior (bore) the reduced operator is genuinely local:
unit axial margins suffice for locality. We state sharp estimates
for regions and weights as used in derivative cost estimates
(larger margins). With a macro packet as input,
we also have gains on both carrier families, and no low-mode
singularity. The estimates persist under startup weights, even
when they vanish. And we can freeze the symbol at the carrier and
pay an extra gain (envelope derivative rate / frequency scale).
This is useful for the pressure match and programmed-emission
calculations.

On both sides we have global weighted bounds, also for incident
fields. These coarse estimates need no carrier structure.

-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ExteriorPotential

open Analysis.AsymptoticField Filter Set Topology Packet
open scoped FastPack

variable [Scale]

theorem good [ExRad] : Flat.Good ExRad.R Λ where
  posR := ExRad.pos
  largeR := ExRad.big
  posΛ := cpowN_pos _
  largeΛ := by rw [Λ, norm_cpowN, Real.one_lt_exp_iff]; norm_num

/-- Flat potential multiplier identities; here `cmul` acts in the axial
coordinate only. -/
class MulAPI [Vacuum] [ExRad] : Prop where
  flatPot_apply {τ : Tile 𝓡} (s) (f : Sheet τ) (i) {t} (ht : t ∈ τ.dom) (z) :
    flatPot s f i (t, z) = ((Label.cr i)⁻¹) ^ 2 *
      cmul (Flat.wall s ExRad.R Λ (Label.m i)) (fun u => f i (t, u)) z
  flatPotOut_apply {τ : Tile 𝓡} (f : Sheet τ) (i) {t} (ht : t ∈ τ.dom) (z) :
    flatPotOut f i (t, z) =
      cmul (Flat.amp .outer ExRad.R Λ (Label.m i) (1 / 2)) (fun u => red f i (t, u)) z

export MulAPI (flatPot_apply flatPotOut_apply)

/-- Interior wall symbol, frozen at the axial carrier of this label.
Interior symbols do not depend on the exterior radius parameter. -/
def frozen (i : Label) : 𝓒 :=
  ((Label.cr i)⁻¹) ^ 2 * Flat.wallSym .inner 1 (Label.m i) (Label.k i)

/-- Frozen-symbol approximations for interior wall. -/
class FrozenAPI [Vacuum] : Prop where
  frozen_zero : frozen 0 = -2
  /-- Global estimate with bespoke slow rate. -/
  flatPot_frozen {f : Skt} {i} {d : ℝ} (d₀ : 0 < d) (d₁ : d < 1)
      (hf : TrigonometricField.Rate Frame.ez (fun _ => d) (TrigonometricField.zenv .narrow i (f i))) :
    ‖flatPot .inner f i - frozen i • f i‖ ≤ ((max 1 ‖Label.k i‖)⁻¹) ^ 2 * d * ‖f i‖

export FrozenAPI (frozen_zero flatPot_frozen)

/-- Weight on labels determined by time alone and stable under
short time shifts. -/
abbrev WeightOK (v : 𝓡 × 𝓡 → Wt) := TimeWeight v

theorem weightOK : WeightOK tWeight := tWeight_ok

theorem weightOK_one : WeightOK 1 := fun _ _ _ => rfl

theorem weight_slice {v} (h : WeightOK v) (t z z') : v (t, z) = v (t, z') :=
  h _ _ (by change ‖t - t‖ ≤ _; rw [sub_self, norm_zero]; positivity)

variable [Vacuum]

/-- Local estimates at local sizes `h` (graph displacement),
`M` (flux), including error estimates for the reduction to
a flat wall and expansions for quadratic calculations. -/
structure WSharpBounds (v : 𝓡 × 𝓡 → Wt) (R : Set (𝓡 × 𝓡))
    (y f : Skt) (h M : ℝ) : Prop where
  cvt : WOver (ExteriorPotential.cvt .inner y f) v R (.const M)
  vel (d) : WOver (ExteriorPotential.vel .inner y f d) v R (.const M)
  intVel (d) : WOver (ExteriorPotential.intVel .inner y f d) v R (.const (h * M))
  pot : WOver (ExteriorPotential.pot .inner y f) v R ⟨M, ‖kd‖⁻¹ * M, ‖K‖⁻¹ * M⟩

  cvt_sub : WOver (ExteriorPotential.cvt .inner y f - f) v R ⟨h * M, ‖kd‖ * h * M, ‖K‖ * h * M⟩
  pot_sub : WOver (ExteriorPotential.pot .inner y f - flatPot .inner f) v R (.const (h * M))
  vel_sub (d) : WOver (ExteriorPotential.vel .inner y f d - flatVel .inner f d) v R
    (.const (‖K‖ * h * M))

  intVel_sub (d) :
    WOver (ExteriorPotential.intVel .inner y f d - (y - half) * flatVel .inner f d) v R
      (.const (‖K‖ * h ^ 2 * M))
  vel_error (d) :
    WOver (ExteriorPotential.vel .inner y f d - flatVel .inner (ExteriorPotential.cvt .inner y f) d -
        (y - half) * coeff .inner f 1 d)
      v R (.const (‖K‖ ^ 2 * h ^ 2 * M))

class WSharpAPI : Prop where
  wsharp {w v R} {y f : Skt} {h M : ℝ} [PatchWeight v] [PatchSet R]
    (a : Valid y) (hy : Macro w y) (hf : Macro w f)
    (hn : 0 ≤ h) (hb : h ≤ Real.exp (-0.30)) (mn : 0 ≤ M)
    (yb : WOver (y - half) v R (.const h)) (fb : WOver f v R (.const M)) :
    WSharpBounds v R y f h M
  wover_flatPot {w v R} {f : Skt} {c} [PatchWeight v] [PatchSet R]
    (hf : Macro w f) (hb : WOver f v R c) :
    WOver (flatPot .inner f) v R ((Cost.mk 1 ‖kd‖⁻¹ ‖K‖⁻¹).had c)
  wover_flatVel {w v R} {f : Skt} {c} [PatchWeight v] [PatchSet R]
    (hf : Macro w f) (hb : WOver f v R c) (d) :
    WOver (flatVel .inner f d) v R c
  flat_local_le {w} {f : Skt} {t z i M} (hf : Macro w f) (ht : t ∈ timeTile.dom)
    (h : ∀ u, ‖u - z‖ ≤ 1 → ‖f i (t, u)‖ ≤ M) :
    ‖flatPot .inner f i (t, z)‖ ≤ M
  flatPot_dt (s) (f : Skt) : flatPot s (dt f) = dt (flatPot s f)
  flatPot_dz (s) (f : Skt) : flatPot s (dz f) = dz (flatPot s f)

  all_wcost {v} {y f : Skt} {M : ℝ} (hv : WeightOK v) (hm : 1 ≤ M)
    (hy : WOver (y - half) v univ (.const (Real.exp (-0.30)))) (hf : WOver f v univ (.const M)) :
    Outputs fun g => WOver (g y f) v univ (.const (Real.exp 10 * M ^ 2))
  inc_wcost {v} {y p w : Skt} {M : ℝ} (hv : WeightOK v)
    (hy : WOver (y - half) v univ (.const (Real.exp (-0.30))))
    (hp : WOver p v univ (.const M)) (hw : WOver w v univ (.const M)) :
    IncOutputs fun g => WOver (g y p w) v univ (.const (Real.exp 10 * M))
  inc_macro {u} {y p w : Skt} (a : Valid y) (hy : Macro u y) (hp : Macro u p) (hw : Macro u w) :
    IncOutputs fun g => Macro u (g y p w)

export WSharpAPI (wsharp wover_flatPot wover_flatVel flat_local_le flatPot_dt flatPot_dz
  all_wcost inc_wcost inc_macro)

end HarmonicTransfer.ExteriorPotential

end

end OAI.MathematicalPhysics.NavierStokes
