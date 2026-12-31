module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNSeatDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Optical interface of weak placement

We describe just the optical comparison needed to do weak design
(Mt1, Ni–p). All rays, frames and metrics are here in the *shrinking
chamber*, in the periodic metric, on a region where horizontal time
slices coincide with physical slices. Chamber time increases to the
future. Momenta have past null lift as in `Bichar`.

This is a limit formulation, using a small wavelength `ε`. High derivatives
at this stage are measured in the boosted variables, at scale `ε`.
The actual rays are close through any fixed compact flight in the region.
For flights avoiding the (non-tiny) vertices there is a stronger
comparison. For flights potentially through one vertex, the virtual
passage records the impulse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Bichar Ultra Set
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

/-- Region in the shrinking chamber. -/
def tube : Set (V 4) := {z | rad (sp z) < 0.112}

/-- Optical comparison on `U` (typically `tube`).

* `hot` is the set of limiting non-tiny vertices (echoes included);
* `G` is the actual metric;
* `g` is the background metric at the current parameters;
* `g₀` is the limiting metric.
-/
structure Waves (J : ℕ) (U hot : Set (V 4)) (ε : Hy ℝ)
    (g₀ : Met) (g G : Hy Met) : Prop where
  pos : Ev (0 < ε)
  small : Near (𝓝 0) ε
  bg : TendsCOn (J + 2 : ℕ) uf @g g₀ U
  bg_lite : Lite uf @g g₀ U
  lite : Lite uf @G g₀ U
  away_metric {x₀ : V 4} {x : Hy (V 4)}
    (hx : Near (𝓝 x₀) x) (hm : x₀ ∈ U \ hot) (z : V 4) :
    TendsCAt J uf (fun _ y => ε⁻¹ • (G (x + ε • y) - g (x + ε • y))) (fun _ => 0) z
  away_ray {s₀ t₀ : ℝ} {e₀ : Phase} {s t : Hy ℝ} {e : Hy Phase}
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e) (ht : Near (𝓝 t₀) t)
    (hm : Through g₀ (U \ hot) s₀ e₀ t₀) (z : Phase) :
    TendsCAt J uf (fun _ y => ε⁻¹ •
      (ray G s (e + ε • y) t - ray g s (e + ε • y) t)) (fun _ => 0) z

/-- Passage at a site measured on the seam of time `τ`. Fly using the background
metric except for the flight from `s` to `t`. -/
def passage (g G : Met) (τ s t : ℝ) (e : Phase) : Phase :=
  ray g t (ray G s (ray g τ e s) t) τ

/-- Restrict a pulse potential to the seam, at ray direction `n`. -/
def onSeam (v : Vertex) (φ : V 3 → V 4 → ℝ) (n : V 3) (y : V 3) : ℝ :=
  φ n (v.into (tx 0 y))

def Offset (x : Hy (V 3)) : Option (V 3) → Prop
  | some a => Near (𝓝 a) x
  | none => Near Filter.atTop ‖x‖

/-- Impulse in spatial momentum. `μ` is frequency in the vertex tetrad,
`n` the ray direction in that frame, `a` the limiting scaled offset of
the ray, `y` the increment in scaled position. On the escape branch
(`a = none`) we see zero impulse. -/
def impulse (v : Vertex) (φ : V 3 → V 4 → ℝ) (σ : Half) (μ : ℝ) (n : V 3)
    (a : Option (V 3)) (y : V 3) : V 3 :=
  match a with
  | some b => (-σ.sign * μ * v.L) • grad (onSeam v φ n) (b + y)
  | none => 0

/-- Times `s,t` straddle the seam, which both limiting flights can reach
without meeting another hot site. -/
structure Span (g : Met) (U hot : Set (V 4)) (z : V 4)
    (σ : Half) (s t : ℝ) (e : Phase) : Prop where
  start : σ.sign * s < σ.sign * z 0
  finish : σ.sign * z 0 < σ.sign * t
  before : Through g (U \ (hot \ {z})) (z 0) e s
  after : Through g (U \ (hot \ {z})) (z 0) e t

/-- Impulse rule for a non-tiny vertex (`φ` is the limiting pulse potential). -/
structure Kick (J : ℕ) (U hot : Set (V 4)) (ε : Hy ℝ)
    (g₀ : Met) (g G : Hy Met) (v₀ : Vertex) (v : Hy Vertex)
    (φ : V 3 → V 4 → ℝ) : Prop extends Waves J U hot ε g₀ g G where
  site : Near (𝓝 v₀) v
  seat : Seat g₀ v₀
  mem : v₀.x ∈ hot
  rule {s₀ t₀ : ℝ} {e₀ : Phase} {s t : Hy ℝ} {e : Hy Phase} {σ : Half}
    (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 t₀) t) (he : Near (𝓝 e₀) e)
    (hm : Span g₀ U hot v₀.x σ s₀ t₀ e₀)
    {μ : ℝ} {n : V 3} (hμ : 0 < μ) (hn : rad n = 1)
    (hp : e₀.2 = μ • sp (v₀.k n))
    {a : Option (V 3)} (ha : Offset (ε⁻¹ • (e.1 - sp v.x)) a) (z : Phase) :
    TendsCAt J uf (fun _ y => ε⁻¹ •
      (passage g G (v.x 0) s t (e + ε • y) - (e + ε • y)))
      (fun y => (0, impulse v₀ φ σ μ n a y.1)) z

/-- At a tiny site we have a more precise metric approximation. -/
structure Tiny (J : ℕ) (ε : Hy ℝ) (g G : Hy Met) (v₀ : Vertex) (v : Hy Vertex)
    (H : Met) : Prop where
  site : Near (𝓝 v₀) v
  rule (z : V 4) :
    TendsCAt J uf (fun _ y => (ε ^ (1.463 : ℝ))⁻¹ •
      (G (v.x + ε • y) - g (v.x + ε • y)))
      (fun y => pull (H (v₀.into y)) v₀.E⁻¹) z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak
