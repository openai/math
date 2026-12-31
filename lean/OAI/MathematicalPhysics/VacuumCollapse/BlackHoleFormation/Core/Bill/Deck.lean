module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Horn.API

/-!
# Degenerate necks and playback

The E-horizon input produced by the adjacent steady construction is
`Deck`: a capability to solve not necessarily at the steady geometry
itself, but in nearby geometries (the long-period playbacks) satisfying
a cap-reading condition.

We give this capability as a germ statement using nonstandard analysis.
Nearby requires convergence in every chamber window; no specific rate
except in the cap-reading condition.

* `s` is the homotopy setting of the limiting station.
* `μ` is its reference amplitude-squared, fixed while implant scale `δ`
  becomes infinitesimal.
* `R` is trial radius.
* `J` is differentiability budget, `n` base degree parameter.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Bill

set_option autoImplicit false

open scoped Extensions.Matrix

open SmoothBranching.Ultra Set Filter SmoothBranching.Geometry SmoothBranching.Bichar SmoothBranching.World Toll Horn
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

@[expose] public section
open SmoothBranching

/-- Wind degree (before multiplying by position). Toll degree `2*n`. -/
abbrev m (n : ℕ) := 100*n

/-- Solution accuracy exponent (in square scale). -/
abbrev b (n : ℕ) := 52*n+2

/-- Speed flatness degree (includes derivative margin for HJ). -/
abbrev z (n : ℕ) := 2*(b n+5*n)+4

/-- Read trial values infinitesimally near both poles, testing over
all infinitesimal scales down to `δ`. The toll inequality is only
requested at matched scale. -/
def Chirp (n : ℕ) (μ : ℝ) (δ R : Hy ℝ) (g : Hy Met) : Prop :=

  ∀ {a : Hy ℝ}, Near (𝓝[>] 0) a → Ev (δ ≤ a) →
  ∀ (t : Hy ℝ) (p : Bool) {y : Hy (V 2)} {y₀}, Near (𝓝 y₀) y →
    let x : Hy (V 3) := capP p (a • y)
    let v : Hy (ℝ × ℝ × V 3) := Toll.read g t R x
    Near (𝓝 0) ((a^z n)⁻¹ • v.1) ∧
    Near (𝓝 0) ((a^(2*(n+1)+1))⁻¹ • row v.2.2) ∧
    (Ev (a^2 = 2*E δ x) → Ev (E δ x ^ n / 4 ≤ v.2.1 / μ))

structure Playback (J n : ℕ) (s μ R₀ : ℝ) (g₀ : Met)
    (δ R P : Hy ℝ) (g : Hy Met) : Prop where
  tiny : Near (𝓝[>] 0) δ
  radius : Near (𝓝 R₀) R
  nearby (τ : Hy ℝ) :
    TendsCOn (J+5 : ℕ) uf (fun _ => shift τ g) g₀ (shell rim stop)
  setup : Ev (EdgeSetup g P rim stop J)
  chirp : 0.95 ≤ s → Chirp n μ δ R g

/-- A solution with strict edge; and (in case `s=1` only) fidelity
of actual readings and strict upward drift on standard belts. Fidelity
is especially for the small disks: wind and even its first derivative
are reliable to accuracy beyond leading. -/
structure Play (J n : ℕ) (s μ : ℝ) (δ R : Hy ℝ) (g : Hy Met) : Prop where
  strict : Ev (StrictEdge g rim stop J)
  bounds : Ev (∀ t x, (edge g rim stop).r t x ∈ Ioo 0.14 0.18)
  faithful : s = 1 → Ev (∀ q, rad q.2 = 1 →
    jnorm 1 (Horn.error g R) q ≤ μ * E δ q.2 ^ b n)
  rises : s = 1 → ∀ (q : Hy Base) {x : V 3}, Ev (rad q.2 = 1) → Near (𝓝 x) q.2 → |x 2| < 1 →
    ∃ c > 0, Ev (c ≤ (actual g (edge g rim stop) q.1 q.2).2 2)

def Deck (J n : ℕ) (s μ R₀ : ℝ) (g₀ : Met) : Prop :=
  ∀ {δ R P g}, Playback J n s μ R₀ g₀ δ R P g → Play J n s μ δ R g

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Bill
