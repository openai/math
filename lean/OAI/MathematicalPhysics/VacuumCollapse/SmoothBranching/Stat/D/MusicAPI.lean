module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.CloseNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MassAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Gamble
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickGaussNet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Spec

/-!
# Short segment tests on the cylinder

Interface from deterministic covariance (`Pair`) to the high probability
short segment tests used in V.D8 and the geometric kernel estimates.

* `Music` of a single realized wave, in physical coordinates.
* `MusicAPI`: high probability and transfer results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Render Filter Geometry
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Conditions on a realization -/

local notation "X" => V 4

namespace Music

def read (N : ℝ) (a : Tensor) (i : JetIx) (x : X) : ℝ :=
  N * Mass.jetS N a x i

def line (f : X → ℝ) (v x : X) : ℝ :=
  ∫ t in Set.Ioc (0 : ℝ) 1, f (x + t • v)

def pair (N : ℝ) (a : Tensor) (i j : JetIx) (b v x : X) : ℝ :=
  line (fun z => read N a i z * read N a j (z+b)) v x

end Music

local notation "N" => Freq.N

structure Segment [Freq] (x v : Hy X) : Prop where
  ne : Ev (x ≠ 0)
  long : rad x / N ≺ₛ ‖v‖
  short : ‖v‖ ≲ₛ rad x * N ^ (-1 + gap)

/-- Short segment tests on a realization: cancellation of the
single-wave averages and stability of the paired averages under
translation of the segment. -/
structure Music [Freq] (a : Hy Tensor) : Prop where
  nice : CNice subpow N N⁻¹ a
  cancel (i : JetIx) {x v : Hy X} : Segment x v →
    Music.line (Music.read N a i) v x ≺ₛ 1
  stable (i j : JetIx) {x v y b : Hy X} : Segment x v →
    dist x y ≲ₛ rad x * N ^ (-0.08 : ℝ) →
    ‖b‖ ≲ₛ rad x * N ^ (-1 + 2 * gap) →
    Music.pair N a i j b v x - Music.pair N a i j b v y ≺ₛ 1

/-! ## The interface -/

/-- Columns equipped with spectral covariance via the plane model. -/
def Spectral [Freq] (A : Family (NoiseSlot → Tensor)) : Prop :=
  ∃ (d : Hy Core) (s : Hy (X → V 3 → ℝ)),
    Background d ∧ Mass.Rapid s ∧ Mass.Pair A (Mass.benchmark d s)

/-- A wave with dyadic period of polynomial size. -/
def Repeats [Freq] (a : Hy Tensor) : Prop :=
  ∃ P : Hy ℕ, ↑P ≲[poly] 1 ∧ Ev (0 < P ∧ Loops P a)

/-- The actual metric for a background is close to the realization,
and has the requisite stress control (in all applications this results
from the exact field equation). -/
structure Tuned [Freq] (d : Hy Core) (h : Hy Tensor) : Prop where
  bg : Background d
  good : Ev (Cyl.Good h)
  wave : ∃ (a : Hy Tensor) (δ : ℝ), Music a ∧ 0 < δ ∧
    h - d.g - a ≲g[subpow, scC N 2000] N ^ (-1 - δ)
  stress : grav h - d.stress ≲g[subpow, cdGauge 0] N ^ (-0.1 : ℝ)

class MusicAPI : Prop where
  /-- The segment tests hold with high probability simultaneously for
  the parameter net, wherever we have suitable spectral modeling
  and the realization is periodic and well controlled. -/
  realize [Freq] [Later] {D : Hy ℝ} : D ≲ₛ 1 →
    ∀ᶠ z in gaussNet NoiseSlot D (NoiseSlot → Tensor),
      Spectral z.1 →
      Repeats (Mass.combo z.1 z.2) →
      CNice subpow N N⁻¹ (Mass.combo z.1 z.2) →
      Music (Mass.combo z.1 z.2)
  /-- Cancellation along lines also holds for a slightly differing wave. -/
  fade [Freq] {a x : Hy Tensor} {δ : ℝ} :
    Music a → 0 < δ → CNice subpow N (N ^ (-1 - δ)) (x - a) → LineFade x
  /-- Kernel tests with one choice of scales throughout
  the family and on arbitrary radial rescalings. -/
  tests [Freq] [Later] {I : Type} [Nonempty I]
      {K : Hy (Set I)} {d : Hy (I → Core)} {h : Hy (I → Tensor)} :
    (∀ i : Hy I, Ev (i ∈ K) → Tuned (d i) (h i)) →
    ∀ (m : ℕ) (M : Hy ℝ), Ev (2 ≤ M) → M ≲ₛ 1 →
    Ev (∃ s : Kernel.Scale, s.Good m ∧ M < s.K ∧ s.reach < 1 / (100 * M) ∧
      ∀ i ∈ K, ∀ r : ℝ, 0 < r → ∀ z, rad z ∈ Set.Icc M⁻¹ M →
        Kernel.Test s (met (d i).g ∘ (r • ·)) (met (h i) ∘ (r • ·)) z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
