module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Disk abstract headers

A few features of an interpolation disk: valuation of nonzero points, contact
relation, inertia (only a finite list matters at each level), and a common way to
sample Gauss values.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Filter Topology

/-- A formal package for the data. In applications the points are *nonzero*
classical points of a fixed disk and inertia is given by powering operations. -/
structure DiskChart where
  Pt : Type
  val : Pt → ℝ
  pos (z : Pt) : 0 < val z
  /-- Contact at least the indicated number. -/
  Close : Pt → Pt → ℝ → Prop
  close_self (z : Pt) (q : ℝ) : Close z z q
  close_swap {z w : Pt} {q : ℝ} : Close z w q → Close w z q
  close_min (z w : Pt) : Close z w (min (val z) (val w))
  Spin : Type
  [group : Group Spin]
  rot : Spin → Pt → Pt
  rot_one (z : Pt) : rot 1 z = z
  rot_mul (s t : Spin) (z : Pt) : rot (s * t) z = rot s (rot t z)
  rot_val (s : Spin) (z : Pt) : val (rot s z) = val z
  patch : ℕ → Finset Spin
  one_mem (n : ℕ) : 1 ∈ patch n
  gauss : ℝ → UFrame Pt
  sample (c : ℝ) (hc : 0 < c) : Tendsto val (gauss c).f (𝓝[>] c)

namespace DiskChart

attribute [instance] group
attribute [simp] rot_one rot_val one_mem

variable (D : DiskChart)

/-- Mean via the patches of a given level. -/
def mean (n : ℕ) (f : D.Pt → ℝ) (z : D.Pt) : ℝ :=
  (∑ g ∈ D.patch n, f (D.rot g z)) / (D.patch n).card

/-- Gauss value (totalized). -/
def read (c : ℝ) (f : D.Pt → ℝ) : ℝ :=
  limUnder (D.gauss c).f f

instance : Nonempty D.Pt := (D.gauss 1).nonempty

end DiskChart
end OAI.NumberTheory.Langlands.ArithmeticShtukas
