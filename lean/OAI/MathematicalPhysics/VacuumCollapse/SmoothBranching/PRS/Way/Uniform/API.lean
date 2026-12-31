module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Local.Shoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Uniform cone chart after zoom

Control the signed polar blow-up constructed in `Stab.Laser.Ray.Local.Shoot`,
on a *fixed patch* in zoom units, for varying metrics near Minkowski space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Uniform

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Stab.Port Stab.Laser.Ray Stab.Laser.Ray.Local Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Smooth settings along an axis interval in one fixed model. -/
structure Sleeve (M : Model) (T : ℝ) : Prop where
  valid : M.a.Valid M.g
  lives (t : ℝ) : |t| < T → (Node.drift M.g).Lives 0 M.a.event t
  smooth (t : ℝ) : |t| < T →
    ∀ᶠ z in 𝓝 (M.center t), ContDiffAt ℝ ∞ M.g z ∧ Sliced (M.g z)

/-- Smooth convergence in a halo. -/
abbrev Approach {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ)
    (f : Hy (E → F)) (L : E → F) (x : E) : Prop :=
  TendsCAt k uf @f L x

/-- Settings on the tile. The small error relative to the angular aperture
is natural for zoom length quadratic in the aperture. -/
structure Flat (M : Hy Model) (w : Hy ℝ) (m : ℕ) : Prop where
  pos : Ev (0 < w)
  tiny : Near (𝓝 0) w
  radius : Ev (M.radI = 1)
  at_zero : Ev (M.a.event = 0)
  valid : Ev (M.a.Valid M.g)
  normalized : Ev (M.g 0 = eta 4)
  smooth : Ev (∀ x : V 4, ‖x‖ < 0.8 → ContDiffAt ℝ ∞ M.g x ∧ Sliced (M.g x))
  close (x : V 4) : ‖x‖ < 0.8 → Approach m (fun y => w⁻¹ • (M.g y - eta 4)) 0 x

def rotate (R : Mat 3 3) (x : V 4) : V 4 :=
  tx (x 0) (R *ᵥ sp x)

def straight (R : Mat 3 3) (z : Pnt) : V 4 :=
  tx (z.t + z.r) (z.r • (R *ᵥ dir z.u))

def cov (R : Mat 3 3) (z : Pnt) : V 4 :=
  tx 1 (-(R *ᵥ dir z.u))

/-- A fixed region of polar coordinates with direction passed redundantly. -/
def Band (T : ℝ) (z : Pnt) : Prop :=
  |z.t| ≤ T ∧ |z.r| ≤ T ∧ z.u ≠ 0

/-- Estimates in raw ray variables. -/
structure Rays (M : Hy Model) (k : ℕ) (R : Mat 3 3) : Prop where
  rotation : Near (𝓝 R) (M.a.rot M.g)
  ortho : Rᵀ * R = 1
  sleeve : Ev (Sleeve M 0.7)
  center (t) : |t| ≤ 0.65 → Approach k M.center (fun s => tx s 0) t
  clock (t) : |t| ≤ 0.65 → Approach k M.clock id t
  chart (x : V 4) : |x 0| ≤ 0.65 → Approach k M.chart (rotate R) x
  locate (x : V 4) : |x 0| ≤ 0.65 → Approach k M.locate (rotate Rᵀ) x
  arc : Ev (∀ z : Pnt, Band 0.25 z → rad z.u = 1 → M.Arc z)
  X (z) : Band 0.25 z → Approach k M.X (straight R) z
  K (z) : Band 0.25 z → Approach k M.K (cov R) z
  Y (z) : Band 0.25 z → Approach k M.Y (fun w => dir w.u) z
  point (z) : Band 0.25 z → Approach k M.point (fun w => (w.t + w.r, w.r, w.u)) z

/-- Estimates on the cone chart, including points at the face. -/
structure Cone (M : Hy Model) (w : Hy ℝ) (k : ℕ) (R : Mat 3 3) : Prop
    extends Rays M k R where
  ready : Ev (∀ T : ℝ, T ≤ 0.025 → M.Ready T)
  route (q) : Band 0.025 q →
    Approach k M.fan.route (fun z => (z.t + z.r, z.r, dir z.u)) q
  launch (p) : Band 0.025 p →
    Approach k M.fan.launch (fun z => (z.t - z.r, z.r, dir z.u)) p
  factor (p) : Band 0.025 p → Approach k M.fan.factor 1 p
  phaseRem (p) : Band 0.025 p → Approach k M.fan.phaseRem 0 p
  wav (p) : Band 0.025 p → Approach k M.fan.k (cov R) p
  hes (p) : Band 0.025 p → ∃ h, Approach k M.fan.hes h p
  boxRem (p) : Band 0.025 p → ∃ b, Approach k M.fan.boxRem b p
  sharp (p : Hy Pnt) : Ev (Band 0.025 p ∧ rad p.u = 1) →
    Near (𝓝 0) (w⁻¹ • ((M.fan.launch p).u - p.u))

class API : Prop where
  axis {M : Model} {T t : ℝ} : Sleeve M T → |t| < T → M.Axis t
  near_flat {M : Hy Model} {w : Hy ℝ} {k : ℕ} :
    Flat M w (k + 20) → ∃ R, Cone M w k R

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Uniform
