module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears

/-!
# Potential estimates: algebra, support and size

The basic estimates for our phase quantization on the ESU cylinder, for
the wave estimates in ADS Y. Some requirements in our choice of
quantization:

* instantaneous on time slices,
* small spectral shift,
* compatible with reflection even on complex symbols,
* tight time and spatial tails near a focus for the pieces placed there.

Here we state these properties and some operator norm estimates, *without*
ray budget assumptions. For sharper estimates we'll link to wave packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Micro

open scoped Matrix ComplexConjugate

/-! ## Reflection -/

namespace VSym

/-- Wall reflection pullback of a potential symbol. -/
def mirror (a : VSym) : VSym :=
  fun s t x ξ => a s t (Reflection.wall.space x) (Reflection.rot x *ᵥ ξ)

theorem mirror_apply (a : VSym) (s t x ξ) :
    a.mirror s t x ξ = a s t (Reflection.wall.space x) (Reflection.rot x *ᵥ ξ) := rfl

end VSym

def PartVeil.toMirror (v : PartVeil) : PartVeil :=
  v.withSym v.sym.mirror

/-! ## Quantization -/

variable [Request] [Design] [Scene] [Press]

namespace Press

section
variable [UIdx]

/-- Allowed spatial spectral transitions for one piece. -/
structure ShiftOK (v : PartVeil) (j i : S3.Freq × WaveIx) : Prop where
  high : N ^ (0.9 : ℝ) ≤ v.p
  sense : j.2.1 = i.2.1
  band_out : slam j.1 ∈ Set.Icc (v.p / 32) (32 * v.p)
  band_in : slam i.1 ∈ Set.Icc (v.p / 32) (32 * v.p)
  jump : |slam j.1 - slam i.1| ≤ v.p * N ^ (-0.8 : ℝ)

/-- Allowed spectral transitions on cylinder. -/
structure CShiftOK (v : PartVeil) (j i : CIdx × WaveIx) : Prop
    extends ShiftOK v (j.1.2, j.2) (i.1.2, i.2) where
  djump : |tau j.1.1 - tau i.1.1| ≤ v.p * N ^ (-0.8 : ℝ)

/-- Internal laws. -/
structure Rules : Prop where
  local_piece (v : PartVeil) : LocalTime v.op v.space
  localTime (v : Veil) : LocalTime v.op v.space
  continuous (p R : ℝ) (j i : S3.Freq × WaveIx) :
    Continuous (fun z : VSym × ℝ => (space p R z.1 z.2).get j i)
  mirror_op (v : PartVeil) :
    reflectWave .wall ⊚ v.op = v.toMirror.op ⊚ reflectWave .wall

  piece_space (v : PartVeil) (t : ℝ) {j i} (h : (v.space t).get j i ≠ 0) :
    ShiftOK v j i
  piece_op (v : PartVeil) {j i} (h : v.op.get j i ≠ 0) :
    CShiftOK v j i
  veil_space (v : Veil) (t : ℝ) {j i} (h : (v.space t).get j i ≠ 0) :
    ∃ u ∈ v, ShiftOK u j i
  veil_op (v : Veil) {j i} (h : v.op.get j i ≠ 0) :
    ∃ u ∈ v, CShiftOK u j i

  cone {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (v : Veil) {x : Wave} (hx : InCone w x) :
    InCone (w + N ^ (-0.7 : ℝ)) (v.op x)

  mirror_space (v : PartVeil) (t : ℝ) :
    sreflectWave .wall ⊚ v.space t = v.toMirror.space t ⊚ sreflectWave .wall
  tt_space (v : Veil) (t : ℝ) : sprojectTT ⊚ v.space t = v.space t ⊚ sprojectTT
  tt_op (v : Veil) : projectTT ⊚ v.op = v.op ⊚ projectTT
  selfAdjoint_piece {v : PartVeil} (h : v.Symmetric) : v.op† = v.op
  real_piece {v : PartVeil} (h : v.Symmetric) : cbarMat v.op = v.op

end
end Press

/--
Contract: basic properties of our quantization.

* `rules`: identities, exact spectral support properties and continuity.
* `crude`: operator norm in terms of uniform norm of symbol.
* `tail`: negligible where the symbol vanishes nearby in time;
  `far` is the usual special case.
* `placed_tail`, `placed_space`: confinement near foci for short pieces.
* For full veils: coarse operator bounds, and symmetry for the
  actual potential.
-/
class PressAPI : Prop where
  rules : Ev Press.Rules

  crude {v : Hy PartVeil} (hv : PartVeil.Scale v) {M : Hy ℝ}
    (h : Ev (∀ s t x ξ, ‖v.sym s t x ξ‖ ≤ M)) :
      Ev (MBd 1 1 v.op (N ^ (0.009 : ℝ) * M / v.R))
  bound {v : Hy PartVeil} (hv : PartVeil.Basic v) :
    Ev (MBd 1 1 v.op (N ^ (0.01 : ℝ) / v.R))
  bound_space {v : Hy PartVeil} (hv : PartVeil.Basic v) :
    Ev (∀ t, MBd 1 1 (v.space t) (N ^ (0.01 : ℝ) / v.R))

  tail {v : Hy PartVeil} (hv : PartVeil.Basic v) {t : Hy ℝ}
    (ht : Ev (∀ t', arc t' t ≤ v.R * N ^ (-0.01 : ℝ) → ∀ s x ξ, v.sym s t' x ξ = 0)) :
      RMB coarse.Little 1 1 (v.space t) 1
  far {v : Hy PartVeil} (hv : PartVeil.Basic v) {t : Hy ℝ} (ht : Ev (2 * v.R ≤ arc t v.tc)) :
    RMB coarse.Little 1 1 (v.space t) 1
  placed_tail [Pace] [Span] {v : Hy PartVeil} (hv : PartVeil.Basic v) (hp : PartVeil.Placed v)
    {t : Hy ℝ} (ht : ¬ |Real.sin t| ≲[faint] v.R) :
      RMB coarse.Little 1 1 (v.space t) 1
  placed_space [Pace] [Span] {v : Hy PartVeil} (hv : PartVeil.Basic v) (hp : PartVeil.Placed v)
    (t : Hy ℝ) {f : Hy (S3 → ℂ)} (hc : Ev (Measurable f)) (hb : Ev (∀ x, ‖f x‖ ≤ 1))
    (hs : Ev (∀ x, ‖imQ x.val‖ ≤ v.R * N ^ (0.001 : ℝ) → f x = 0)) :
      RMB coarse.Little 1 1 (sscalarOp f ⊚ v.space t) 1 ∧
      RMB coarse.Little 1 1 (v.space t ⊚ sscalarOp f) 1

  shift_piece {v : Hy PartVeil} (hv : PartVeil.Basic v) : Shift coarse 1 0 .F .F v.op
  shift {v : Hy Veil} (hv : Veil.Basic v) : Shift coarse 1 0 .F .F v.op
  selfAdjoint {v : Hy Veil} (h : Veil.Scalar v) : Ev (v.op† = v.op)
  selfAdjoint_space {v : Hy Veil} (h : Veil.Scalar v) : Ev (∀ t, (v.space t)† = v.space t)
  real {v : Hy Veil} (h : Veil.Scalar v) : Ev (cbarMat v.op = v.op)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
