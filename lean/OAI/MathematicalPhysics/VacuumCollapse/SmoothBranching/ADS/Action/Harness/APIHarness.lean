module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitGloss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpatDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSSwap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI

/-!
# Spatial Hamiltonians for the action

Conditions on the local-in-time operator `opH` and its spatial slices `sliceH`.
This is an ambient TT-compatible quantization of the pair of roots.
Compare ADS (spatial quantization).

* `Tension`, `Path`: main interface for `opH`. Annular estimates
  with principal symbol `ham`, exact narrow spectral support,
  and symbolic calculus data after sandwiching the shift
  by wide conic cutoffs. This sandwich is important: spatial
  quantization need not give full spacetime PDO structure
  near the temporal axis.
* `Lower`, `Precise`: a local-in-time, Hermitian substitute for
  `opB`, with an operator factorization capturing agreement on-shell.
* For constructing the action kit: `Chosen`, `Steer` preceding `Kit`.
  Also the `Symmetrizer` for `Glazed` wave operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM

/-! ### Exact support -/

/--
Small relative change of wave frequency `n` and temporal change small
relative to `n`. The arguments are output, input.
-/
def Linked [Period] (k : ℤ) (n : ℕ) (l : ℤ) (m : ℕ) : Prop :=
  0 < n ∧ 0 < m ∧ |(n : ℝ) - m| ≤ 0.00001 * m ∧ |tau k - tau l| ≤ 0.00001 * m

/-- Narrow spectral support. `entry` describes coefficient-level
support. `separate` describes support with respect to sign,
temporal frequency and **wave** frequency n; `widen` is the
consequent cone-widening rule (`a` input width). -/
structure Narrow [Period] (X : COp WaveIx WaveIx) : Prop where
  entry {q p} (hne : X.get q p ≠ 0) :
    q.2.1 = p.2.1 ∧
    |slam q.1.2 - slam p.1.2| ≤ 0.0000001 * slam p.1.2 ∧
    |tau q.1.1 - tau p.1.1| ≤ 0.0000001 * slam p.1.2
  separate (f g : Sense → ℤ → ℕ → ℂ)
      (h : ∀ s k n l m, Linked k n l m → f s k n = 0 ∨ g s l m = 0) :
    csp f ⊚ X ⊚ csp g = 0
  widen (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : a + 0.0001 ≤ b) :
    coneCut b ⊚ X ⊚ coneCut a = X ⊚ coneCut a

/-- Spatial-slice version of the coefficient-level support. -/
def SliceNarrow (S : SOp WaveIx WaveIx) : Prop :=
  ∀ ⦃q p⦄, S.get q p ≠ 0 →
    q.2.1 = p.2.1 ∧ |slam q.1 - slam p.1| ≤ 0.0000001 * slam p.1

/-! ### Exact symmetries and time locality -/

/-- Exact structure of a harness operator with its spatial slices. -/
structure Exact [Period] (X : COp WaveIx WaveIx) (S : ℝ → SOp WaveIx WaveIx) : Prop where
  dag : X† = X
  tt : X ⊚ projectTT = projectTT ⊚ X
  sense (s : Sense) : X ⊚ senseCut s = senseCut s ⊚ X
  bar : cbarMat X = X
  reflect (r : Reflection) : X ⊚ reflectWave r = reflectWave r ⊚ X
  narrow : Narrow X
  localTime : LocalTime X S
  sdag (t : ℝ) : (S t)† = S t
  stt (t : ℝ) : S t ⊚ sprojectTT = sprojectTT ⊚ S t
  sbar (t : ℝ) : scbarMat (S t) = S t
  sreflect (r : Reflection) (t : ℝ) : S t ⊚ sreflectWave r = sreflectWave r ⊚ S t
  snarrow (t : ℝ) : SliceNarrow (S t)

/-! ### The path -/

/-- Wide-cut shift. Specializes to `wideShift` on `opH`. -/
def wide [Period] (H : COp WaveIx WaveIx) : COp WaveIx WaveIx :=
  wideCut ⊚ ((H - waveOp) ⊚ wideCut)

/-- Principal symbol of `sliceH`. -/
def ham [StagePt] (p : ESU) (ξ : V 3) : Matrix WaveIx WaveIx ℂ :=
  senseDiag fun s => hroot (bothMetric p) s ξ

/-- Pre-kit choice of Hamiltonian. -/
class Chosen where
  h [UIdx] : COp WaveIx WaveIx
  slice [UIdx] : ℝ → SOp WaveIx WaveIx

variable [Request] [Design] [Scene]

/-- Contract on a choice of path Hamiltonian. -/
structure Tension [Stage] (H : Hy (COp WaveIx WaveIx)) (S : Hy (ℝ → SOp WaveIx WaveIx)) :
    Prop where
  regular : Ev (Exact H S)
  shift : Shift .base 1 1 .F .F H
  deep : Deep H
  roll (t : Hy ℝ) : Roll .base 1 1 2 (S t) (fun q => ham (t, q))

  -- Perturbation and its sandwich.
  sub : Shift .base kitSize 1 .F .F (H - waveOp)
  sub_spatial : OMB .base (cspat 1) 1 (H - waveOp) kitSize
  relative :
    Ev (MBd 1 1 ((H - waveOp) ⊚ csp (fun _ _ n => (n : ℂ)⁻¹)) 0.0001)
  sub_narrow : Ev (Narrow (H - waveOp))
  high : Ev (∀ {q p}, (H - waveOp).get q p ≠ 0 → 10^12 ≤ slam p.1.2)

  wide_narrow : Ev (Narrow (wide H))
  wide_eq : Ev (wide H ⊚ coneCut 0.8 = (H - waveOp) ⊚ coneCut 0.8)
  wide_deep : Deep (wide H)
  wide_glazed : ∃ Y : Hy (Bool → COp WaveIx WaveIx),
    Glazed .base kitSize 1 .F .F 2 (wide H) Y (-subSym symPi)

/-- Certificate for the pre-kit Hamiltonian. -/
class Steer [Stage] [Chosen] : Prop where
  tension : Tension Chosen.h Chosen.slice

/-- Path Hamiltonian of the kit. -/
class Path [Stage] [Kit] : Prop where
  tension : Tension opH sliceH

/-! ### Spatial substitute for B -/

class LowerPt where
  opLower : COp WaveIx WaveIx
  sliceLower : ℝ → SOp WaveIx WaveIx

export LowerPt (opLower sliceLower)

class Lower where
  pt [UIdx] : LowerPt

attribute [instance_reducible, instance] Lower.pt

/--
An order-zero spatial substitute for `opB`. The factorization expresses
that on the cone the difference is small when the path derivative is
small (one-order gain for bounded path derivative).
-/
class Precise [Kit] [Lower] : Prop where
  regular : Ev (Exact opLower sliceLower)
  tt : Ev (opLower ⊚ projectTT = opLower)
  stt : Ev (∀ t, sliceLower t ⊚ sprojectTT = sliceLower t)
  high : Ev (∀ {q p}, opLower.get q p ≠ 0 → 10^12 ≤ slam p.1.2)
  shift : Shift .base 1 0 .F .F opLower
  roll : ∃ a : Hy (ESU → V 3 → Matrix WaveIx WaveIx ℂ), ∀ t : Hy ℝ,
    Roll .base 1 0 1 (sliceLower t) (fun q => a (t, q))
  factor : ∃ G R : Hy (COp WaveIx WaveIx),
    Shift .base 1 (-1) .F .F G ∧ Shift .base 1 (-1) .F .F R ∧
    Ev ((opB - opLower) ⊚ coneBump 0.1 0.2 = G ⊚ opPath ⊚ coneBump 0.1 0.2 + R)

/-! ### Auxiliary symmetrization for the action kit -/

/--
Symmetrizing an order-zero correction on wave variables, preserving
sewing with prescribed symbol pair and deep locality.
-/
class Symmetrizer [Stage] : Prop where
  symmetrize {X : Hy (COp WaveIx WaveIx)} {Y : Hy (Bool → COp WaveIx WaveIx)}
    {a : ASym WaveIx WaveIx}
    (hx : Glazed .base kitSize 0 .F .F 2 X Y (splitSym a))
    (hc : CompactSym 0 a)
    (ha : EquivariantSym viaWaveMat viaWaveMat a)
    (hd : Deep X) :
    ∃ X' : Hy (COp WaveIx WaveIx), ∃ Y' : Hy (Bool → COp WaveIx WaveIx),
      Glazed .base kitSize 0 .F .F 2 X' Y' (splitSym a) ∧
      Deep X' ∧ Ev (cbarMat X' = X') ∧
      ∀ r : Reflection, Ev (X' ⊚ reflectWave r = reflectWave r ⊚ X')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness
