module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through.Lamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Reef.Snapshot

/-!
# Through-focus history projection

Common throughout iteration and evaluation: projection of histories,
and reading the incident seed in local and on-lane representations.

Also estimates on evaluating.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stab.Laser
open Stab.Laser.GlobalK hiding Slot Receipt Exchange Delivery Mediates
open Stab.Laser.Ray Stab.Laser.Polar Stab.Laser.Polar.Shop Stab.Laser.Polar.Reef
open EAlg WJ Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Projection of interior states (increments) to the edge. -/
def view (q : Inlet) : State →ₗ[ℝ] View where
  toFun u := (u.1 ∘ q.c.toChart, (fun x => u.2.1 (Games.leg q x) (q.c.toChart x)), q.c.waveE u.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma film_musical (s : Half) (a : SkyPt → Ten ℂ) (u : SkyPt) :
    Musical 1 1 (fun θ => film s a (u, θ)) :=
  Musical.carrier_packet (k := 1) (n := 1) one_ne_zero (by simp) ((-s.sign) • a u)

lemma film_smul (s : Half) (a : SkyPt → Ten ℂ) (r : ℝ) :
    film s (r • a) = r • film s a := by
  funext p
  simp only [Pi.smul_apply, film, carrier_smul, smul_comm r (-s.sign)]

def Lamp.screen (l : Lamp) (q : Inlet) (d : Games.Gain) (s : Half) : Screen :=
  film s (l.flame q d)

def Lamp.ray (l : Lamp) (q : Inlet) (d : Games.Gain) (s : Half) : WaveFn :=
  q.c.stream s (l.screen q d s)

lemma Lamp.beam_ray (l : Lamp) (q : Inlet) (d : Games.Gain) (s : Half) :
    l.beam q d s = q.c.waveE (l.ray q d s) := by
  rw [ray, screen, flame, film_smul, map_smul, map_smul]
  rfl

lemma Lamp.ray_musical (l : Lamp) (q : Inlet) (d : Games.Gain) (s : Half) (z : V 4) :
    Musical 1 1 (fun θ => l.ray q d s (z, θ)) :=
  Cove.stream_music (film_musical _ _ _)

/-- Leading wave before scaling by `a`, in local (vertex) coordinates.
Computes to `c.dawn (l.flame q d)` in `Polar.Local.Storybook`. -/
def Lamp.castLight (l : Lamp) (q : Inlet) (d : Games.Gain) : WaveFn :=
  l.ray q d .back + l.ray q d .out

lemma Lamp.seed_castLight (l : Lamp) (q : Inlet) (d : Games.Gain) :
    l.seed q d = q.c.waveE (l.castLight q d) := by
  rw [castLight, map_add, seed, beam_ray, beam_ray]

lemma Lamp.castLight_musical (l : Lamp) (q : Inlet) (d : Games.Gain) (z : V 4) :
    Musical 1 1 (fun θ => l.castLight q d (z, θ)) :=
  (l.ray_musical _ _ .back z).add (l.ray_musical _ _ .out z)

lemma Lamp.seed_musical (l : Lamp) (q : Inlet) (d : Games.Gain) (x : V 4) :
    Musical 1 1 (fun θ => l.seed q d (x, θ)) := by
  rw [seed_castLight]
  exact l.castLight_musical q d (q.c.toChart x)

lemma active_lane {h : Harbor} (g : h.Core) {T} (ht : h.Range T) {s : Half} {W}
    (hW : 0 < W) {z : Hy (V 4)} (hz : Ev (punct T z)) (ha : h.pier.Active s z) :
    Ev (h.q.c.chart z ∈ h.q.lane s W) := by
  have hz' : Ev (punct h.q.c.maxT z) := by
    filter_upwards [hz, g.top ht] with i p H using ⟨dia_mono H.le p.1, p.2⟩
  obtain ⟨l, hl, he⟩ := (g.active_iff s hz').mp ha
  filter_upwards [he, hl.mem (Iio_mem_nhds hW)] with i e m using ⟨_, e, m⟩

/-!
## Kinetics of the through-focus approximation

On evaluating: overlap, wavelength-scaled estimates, first-derivative
estimate, size of the variation. The latter includes the variation
of the phase in the fast angle. All fields here in Eulerian zoom coordinates.
-/

structure FaceEq (q : Inlet) (a T : ℝ) (u : State) : Prop where
  phase (x s) : x ∈ q.overlap T → x ∈ q.lane s 10 →
    q.c.phase a u x = q.c.φ s x + (view q u).2.1 x
  bend (x s) : x ∈ q.overlap T → x ∈ q.lane s 10 →
    q.c.bend a u x = (view q u).2.1 x
  hush (x) : x ∈ q.overlap T → (∀ s, x ∉ q.lane s 10) →
    ∀ θ, (view q u).2.2 (x, θ) = 0
  diff (x) : x ∈ q.overlap T → ∀ θ,
    DifferentiableAt ℝ (fun t => (view q u).2.2 (x, t)) θ

class Kinetics : Prop where
  face {h : Harbor} {T : ℝ} {j : ℕ} {u : Hy State} :
    h.Core → h.Range T → h.pier.Stamp T j u → Ev (FaceEq h.q h.ω.a T u)
  load {p : Pier} {T : ℝ} {j : ℕ} {u : Hy State} :
    p.Hall T → p.Stamp T j u → ∀ {x : Hy (V 4)}, Ev (x ∈ p.c.diamond T) → ∀ θ : Hy ℝ,
      SmoothJetAt p.cost p.a (fun y => (p.c.cam p.a u θ - p.c.base) (x + p.ω.K⁻¹ • y)) 0
  speed {p : Pier} {T : ℝ} {j : ℕ} {u : Hy State} :
    p.Hall T → p.Stamp T j u → ∀ {x : Hy (V 4)}, Ev (x ∈ p.c.diamond T) → ∀ θ : Hy ℝ,
      (if |p.c.toChart x 0| ≤ p.L / 10 then rho p.a (p.c.toChart x) else 1) *
        jnorm 1 (p.c.cam p.a u θ - p.c.base) x ≲[p.cost] p.a
  loadD {p : Pier} {T : ℝ} {j k : ℕ} {u v : Hy State} :
    p.Hall T → p.Stamp T j u → p.Stamp T k v →
    ∀ {x : Hy (V 4)}, Ev (x ∈ p.c.diamond T) → ∀ θ : Hy ℝ,
      SmoothJetAt p.ω.poly 1 (p.c.camD p.a u v θ) x ∧
      ‖p.c.camD p.a u v θ x‖ ≲[p.cost] p.a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through
