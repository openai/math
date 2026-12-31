module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Common
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarSpec
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# The far strip theorem

See `FarAPI`. It gives stability from a spacelike gate to conformal
infinity, relative to a regular reference strip in double null gauge.
This is a version of CLK W2 for the application to smooth branching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

sb_fix_matrix

open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

/-- Stereo conditions for a regular reference, at a point; boundary metric
is round with zero shift and the Weyl curvature vanishes there. -/
structure RefBoundsAt (k : ℕ) (K : V 4 → Mat 4 4) (z : V 4) (C : ℝ) : Prop where
  jet : jnorm k K z ≤ C
  det : C⁻¹ ≤ (σ (K z)).det
  lapse : C⁻¹ ≤ f (K z)
  shift : z 0 = 0 → bsh (K z) = 0
  round : z 0 = 0 → σ (K z) = sph.factor (sp (sp z)) ^ 2 • (1 : Mat 2 2)
  weyl : z 0 = 0 → Coord.weyl K z = 0

/-- A regular reference, extending through Scri; all bounds uniform,
including at the early-time tail. -/
structure Ref (k : ℕ) (h : V 4 → Mat 4 4) (Ymax T : ℝ) : Prop where
  cd : ∀ x : V 4, sp x ≠ 0 → x 0 ∈ Ico 0 Ymax → t x < T → ContDiffAt ℝ k h x
  dn : ∀ x : V 4, sp x ≠ 0 → x 0 ∈ Ico 0 Ymax → t x < T → DN (h x) x
  vacuum : ∀ x : V 4, sp x ≠ 0 → x 0 ∈ Ioo 0 Ymax → t x < T →
    Coord.ricci (phys h) x = 0
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ b (z : V 4), z 0 ∈ Ico 0 Ymax → z 1 < T → ‖sp (sp z)‖ < 8 →
    RefBoundsAt k (localMetric b h) z C

/-- DN gauge and physical vacuum equation, as germs in global coordinates. -/
structure StripVac (k : ℕ) (h : V 4 → Mat 4 4) (x : V 4) : Prop where
  cd : ContDiffAt ℝ k h x
  dn : ∀ᶠ x' in 𝓝 x, DN (h x') x'
  vacuum : ∀ᶠ x' in 𝓝 x, Coord.ricci (phys h) x' = 0

/-- Gate data from a physical solution; proximity in full jets. For ordinary
wide data (`d = false`) the error has weight `exp(t/2)`; in strong mode take
`exp(3t/2)`. -/
structure GateInput (k : ℕ) (d : Bool) (href h : V 4 → Mat 4 4) (G T δ : ℝ) : Prop where
  vac : ∀ x : V 4, sp x ≠ 0 → x 0 = G → t x < T → StripVac k h x
  error : ∀ b (z : V 4), z 0 = G → z 1 < T → ‖sp (sp z)‖ < 8 →
    jnorm k (localMetric b h - localMetric b href) z ≤ δ * wt d (z 1)

def Syy (K : V 4 → Mat 4 4) (z : V 4) := Coord.schouten K z 0 0

def Sya (K : V 4 → Mat 4 4) (z : V 4) : V 2 :=
  sp (sp (Coord.schouten K z 0))

def Saa (K : V 4 → Mat 4 4) (z : V 4) : Mat 2 2 :=
  σ (Coord.schouten K z)

/-- Screen trace. -/
def trS (K : V 4 → Mat 4 4) (z : V 4) : ℝ :=
  ((σ (K z))⁻¹ * Saa K z).trace

/-- Stereo bounds on errors; typically `e = ε * wt d (z 1)`. -/
structure FarError (k : ℕ) (K₀ K : V 4 → Mat 4 4) (z : V 4) (e : ℝ) : Prop where
  jet : cnorm k (K - K₀) z ≤ e
  normal : √(z 0) * cnorm k (pd 0 K - pd 0 K₀) z ≤ e
  shift : cnorm k (bsh ∘ K - bsh ∘ K₀) z ≤ e
  normal_shift : cnorm k (pd 0 (bsh ∘ K) - pd 0 (bsh ∘ K₀)) z ≤ e
  yy : (z 0 * √(z 0)) * cnorm k (Syy K - Syy K₀) z ≤ e
  ya : η (z 0) ^ 9 * cnorm k (Sya K - Sya K₀) z ≤ e
  aa : cnorm k (Saa K - Saa K₀) z ≤ e

/-- Hypothesis convenient for the case of radial reference. -/
def RadialTrace (K : V 4 → Mat 4 4) (G T : ℝ) : Prop :=
  ∀ z : V 4, z 0 ∈ Ioo 0 G → z 1 < T → ‖sp (sp z)‖ < 8 →
    ∀ i : Fin 2, pd i.succ.succ (trS K) z = 0

/--
Output: physical solution through the strip, attaining the data,
stability, estimates for attaching the sky, stronger regularity
estimate in strong mode. Also includes a sharper trace estimate for
the radial-reference application.
-/
structure FarOutput (k : ℕ) (d : Bool) (href hgate h : V 4 → Mat 4 4)
    (G T ε C : ℝ) : Prop where
  vac : ∀ x : V 4, sp x ≠ 0 → x 0 ∈ Ioc 0 G → t x < T → StripVac (k + 5) h x
  agree : ∀ x : V 4, sp x ≠ 0 → x 0 = G → t x < T → h =ᶠ[𝓝 x] hgate
  error : ∀ b (z : V 4), z 0 ∈ Ioc 0 G → z 1 < T → ‖sp (sp z)‖ < 2 →
    FarError k (localMetric b href) (localMetric b h) z (ε * wt d (z 1))
  trace : ∀ b, RadialTrace (localMetric b href) G T →
    ∀ z : V 4, z 0 ∈ Ioc 0 G → z 1 < T → ‖sp (sp z)‖ < 2 →
      cnorm k (trS (localMetric b h) - trS (localMetric b href)) z ≤
        ε * wt d (z 1) * √(z 0)
  sky : SkyEst k h G T C
  strong : d = true → ∀ b (z : V 4), z 0 ∈ Ioc 0 G → z 1 < T → ‖sp (sp z)‖ < 2 →
    √(z 0) * ‖fderiv ℝ (fderiv ℝ (localMetric b h)) z‖ ≤ C

/-- The strip is solvable for sufficiently small perturbations on the gate,
with gate input order `j`, output order `k`. Allows a small margin loss
at the upper end of the optical label range. -/
structure FarSolvable (j k : ℕ) (href : V 4 → Mat 4 4) (T G : ℝ) : Prop where
  self : ∃ C : ℝ, FarOutput k true href href href G T 0 C
  solve (d : Bool) {Tg T' : ℝ} : Tg ≤ T → T' < Tg →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ hgate, GateInput j d href hgate G Tg δ →
        ∃ h, FarOutput k d href hgate h G T' ε C

abbrev Allows (k : ℕ) := FarSolvable (k + 100) k

class FarAPI : Prop where
  small {k : ℕ} {href : V 4 → Mat 4 4} {Ymax T : ℝ} :
    100 ≤ k → 0 < Ymax → Ref (k + 100) href Ymax T →
      ∀ᶠ G in 𝓝[>] (0 : ℝ), Allows k href T G
  large {k : ℕ} {href : V 4 → Mat 4 4} {Ymax T G : ℝ} :
    100 ≤ k → 0 < G → G ≤ 1 → G < Ymax → (∀ k', Ref k' href Ymax T) →
      ∃ j, FarSolvable j k href T G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
