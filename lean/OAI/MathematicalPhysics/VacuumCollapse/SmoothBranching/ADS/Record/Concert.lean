module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Issue

/-!
# Performance along a ray

The WKB task for ADp3 etc., for pulses from the initial slice in the PEC
experiment, reflected at the wall. This file gives the approximation
requirements. The key conclusions are the trace of the packets (including
independent polarizations) and the through-neighborhood error control that
makes it possible to apply PEC stability. For convenience the latter
conclusion already allows a drifting background and uses actual PDE and
BC residuals, rather than exposing a formatted linearization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Topology Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open Sweep CEFE
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

abbrev Staff := V 4 → State

/-- Reference solution, in the relevant past region. -/
structure Scene (n : ℕ) (P : Problem) (K : Set (V 4)) (w : Staff) : Prop where
  sub : K ⊆ drum.tube
  alpha : P.α = 1
  c : P.c = 1
  force : P.force = 0
  sol : ∀ p ∈ K, ∀ᶠ v in 𝓝[drum.tube] p, P.Sol drum w v ∧ P.Nice drum v
  reg : ∀ p ∈ K, ContDiffAt ℝ n w p ∧ ContDiffAt ℝ n P.a p

/-- Packet estimate for one residual at a point. Takes secants around solutions,
or even approximations, tending with derivatives through a neighborhood to the reference. -/
def Plays (m : ℕ) (R : Staff → Staff) (w : Staff) (h : Step → Staff) (p : V 4) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {t : ι → ℝ} {v : ι → Staff},
    Tendsto t l (𝓝[≠] 0) → Rises (m+1) l v w p →
    Faint m (pulseFilter.curry l)
      (fun z => (t z.2)⁻¹ • (R (v z.2 + t z.2 • h z.1) - R (v z.2))) p

/-- Requirements for a script-packet and a polarization seen at the wall. -/
structure Performance (m : ℕ) (P : Problem) (K : Set (V 4)) (w : Staff)
    (s : Score) (q : V 4) (a : Script) (A : Spin)
    (r : ℕ) (h : Step → Staff) : Prop where
  cd : ∀ i, ContDiff ℝ m (h i)
  pde : ∀ p ∈ K, Plays m P.resid w h p
  wall : ∀ p ∈ K ∩ drum.wall, Plays m (fun v => P.gap drum v ∘ drum.retract) w h p
  bottom : ∀ y, tx 0 y ∈ K →
    Faint m pulseFilter (fun i => h i ∘ tx 0 - render r (s.direct ∘ tx 0) a i) y
  trace (f : V 3 → V 4) (y : V 3) : Listener f y → f y = q →
    ∃ c : ℕ → V 3 → Spin, c 0 y = A ∧
      PaintAt m r (s.direct ∘ f) c (fun i => State.spin ∘ h i ∘ f) y

class ConcertAPI : Prop where
  play (m : ℕ) {P K w} (scene : Scene (volume m) P K w) {s : Score} {x q}
      (good : s.Good (volume m) (P.metric w) K x q)
      {a : Part → Script} (ha : Launch (volume m) x (P.cof w (tx 0 x)) (grad s.direct (tx 0 x)) a) :
    ∃ A : Part → Spin, LinearIndependent ℝ A ∧
      ∀ i r, ∃ h, Performance m P K w s q (a i) (A i) r h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
