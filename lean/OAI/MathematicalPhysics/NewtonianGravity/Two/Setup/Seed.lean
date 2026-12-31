module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.PhysicalDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Setup
open Filter
open scoped Topology ContDiff

namespace Seed

/-- Parameters (relative spin, ((s,t), input normal), (input binding, output binding)). -/
abbrev Input := ℝ × Port 3

/-- Central point. -/
def base : Input := (1, 0)

def reflect (p : Input) : Input := (p.1, Port.equator 3 p.2)

def es : Input := (0, ((1, 0), 0), 0)

def et : Input := (0, ((0, 1), 0), 0)

def density (x : Input → Port 3) (p : Input) : ℝ :=
  Symp.canon ℝ (fderiv ℝ x p es).1.1 (fderiv ℝ x p et).1.1

structure Valid (T : Setup) (x y : Input → Port 3) : Prop where
  path : PortPath T.main T.main (fun _ => T.m) (fun _ => T.h)
    (fun p => T.spin p.1) x y (𝓝 base)
  src_cd : ∀ᶠ p in 𝓝 base, ContDiffAt ℝ ∞ x p
  dst_cd : ∀ᶠ p in 𝓝 base, ContDiffAt ℝ ∞ y p
  normal : ∀ᶠ p in 𝓝 base, (x p).1.2 = p.2.1.2
  src_bind : ∀ᶠ p in 𝓝 base, (x p).2.1 = p.2.2.1
  dst_bind : ∀ᶠ p in 𝓝 base, (y p).2.1 = p.2.2.2
  src_reflect : ∀ᶠ p in 𝓝 base, x (reflect p) = Port.equator 3 (x p)
  dst_reflect : ∀ᶠ p in 𝓝 base, y (reflect p) = Port.equator 3 (y p)
  src_lt : ‖(x base).1.1‖ < T.r
  dst_lt : ‖(y base).1.1‖ < T.r
  src_s : (fderiv ℝ x base es).1.1 ≠ 0
  src_t : (fderiv ℝ x base et).1.1 = 0
  dst_s : (fderiv ℝ y base es).1.1 = 0
  dst_t : (fderiv ℝ y base et).1.1 ≠ 0
  src_phase : (fderiv ℝ x base et).2.2 ≠ 0
  dst_phase : (fderiv ℝ y base es).2.2 ≠ 0
  simple : fderiv ℝ (density x) base es ≠ 0

end Seed

def Seed (T : Setup) : Prop := ∃ x y, Seed.Valid T x y

end OAI.MathematicalPhysics.NewtonianGravity.Two.Setup
