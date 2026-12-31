module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.BaseSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.ArmCutSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.HoloSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PassagesSpec

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

open Filter Triple Euler
open scoped Topology ContDiff

/-- A crossing to the outgoing port, amplitude a and binding/phase map z.
ℓ is the target binding. -/
structure OnArm (m : Wedge) (h : ℝ) (H : Harbor) (ℓ a : ℝ) (z : ℝ → Pair) : Prop where
  center : (z a).1 = ℓ
  crossing : OddZero (fun b => (z b).1 - ℓ) a
  smooth : ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ z b
  safe : ∀ᶠ b in 𝓝 a, H.safe 2 m h (0, 0, z b)
  passage : ∀ᶠ b in 𝓝 a, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ t : ℝ → ℝ,
    ∀ᶠ c in 𝓝 b, ContinuousAt t c ∧ 0 < t c ∧ armCuts.SmallAt m ρ h c ∧
      Pass m h
        (m.frame.slice .future ρ h (0, armCuts.armAt .future m ρ h c))
        (H.shore 2 .future m h (0, 0, z c))
        (t c)

structure DirectSpec : Prop where
  direct {m : Wedge} (hm : m.Pos) {h : ℝ} (hh : h < 0)
    (D : Wall) {H : Harbor} (hs : H.split = D.split) (hH : H.ParaAt m h) :
    ∃ a z, 0 < D.sgn * a ∧ OnArm m h H 0 a z
  wave {m : Wedge} (hm : m.Pos) {h w : ℝ} (hh : h < 0) (hw : 0 < w)
    (D : Wall) {H : Harbor} (hs : H.split = D.split) (hH : H.WaveAt m h w) :
    ∃ a z, 0 < D.sgn * a ∧ OnArm m h H (binaryAction D.split m h w) a z

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

open Filter Topology Set
open scoped ContDiff Matrix.Norms.Operator

open Triple
open scoped Real

def inlet (f : Passage) (z : Plane) : Plane := (z.1, (f z).1.1)
def outlet (f : Passage) (z : Plane) : Plane := (z.2, (f z).1.2)

/-- Smooth local map restricting to a given collinear graph. -/
structure Extends (F : JSect → Sect) (f : Passage) (z : Plane) : Prop where
  smooth : ∀ᶠ x in 𝓝 (onCol (inlet f z)), ContDiffAt ℝ ∞ F x
  smooth_graph : ∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ f u
  matches_graph : ∀ᶠ u in 𝓝 z,
    F (onCol (inlet f u)) = (0, outlet f u) ∧ odd F (inlet f u) = (f u).2

/-- Physical realization of the data `f` near `z`. In addition to the smooth
map `F` of port variables (spin preserved), there's a continuous choice of
the fee, i.e. elapsed time and yaw for a true passage; fee and `F` are
specified even off the collinear. -/
structure AtDock (H : Harbor) (m : M) (h : ℝ)
    (F : JSect → Sect) (δ : JSect → Plane) (f : Passage) (z : Plane) : Prop
    extends Extends F f z where
  flow : ∀ᶠ x in 𝓝 (onCol (inlet f z)),
    H.safe 2 m h x ∧ H.safe 2 m h (keepSpin F x) ∧
    ContinuousAt δ x ∧
    Hop m h (H.shore 2 .past m h x)
      (H.shore 2 .future m h (keepSpin F x)) (δ x) ∧
    0 < (δ x).1
  yaw : ∀ᶠ u in 𝓝 z, (δ (onCol (inlet f u))).2 = 0

def dock (H : Harbor) (m : M) (h : ℝ) : Dock where
  valid f z := ∃ F δ, AtDock H m h F δ f z
  shear b := -Wind.phase (H.par m h) b
  period := 2 * π

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

/-! ## Output of G, Loss, S -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss

open Euler

structure Spec : Prop where
  arms : Gate.DirectSpec
  holonomy {m : Wedge} (hm : m.Ordered) :
    ∃ D : Wall, ∀ {h : ℝ}, h < 0 → ∀ {H : Harbor}, H.split = D.split → H.ParaAt m h →
      Hol.IsDock (Hol.dock H m h) ∧ Hol.Rich (Hol.dock H m h)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss
