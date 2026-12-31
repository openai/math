module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.PolarRaysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar

/-!
# Seeding interior transport and devices

Given an ordinary seed germ at the incoming seam (`SeamReady`), we
jointly choose

* the design and incident dome profile, which are linked in the sense
  of the quartic calculation,
* the two leading profiles, through-transported from that dome profile
  and thus also providing overlap ("edge") messages,
* a bump for tailoring the incoming tail based on the ordinary germ.

Also here: identifying the phase offset at the seam with a reading from
the controller formalism.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

open Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ GlobalK SmoothBranching.Stab.Laser.Ray Branching.Stab.Port SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Control
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

abbrev SeamAmp := Label → Ten ℂ
abbrev DomeAmp := SkyPt → Ten ℂ

def seedScreen (s : Half) (a : DomeAmp) : Screen :=
  fun p => carrier 1 ((-s.sign) • a p.1) p.2

variable (K : Key) (i : Fin K.count)

/-- Positive-intensity circular seed at the incoming seam (a germ). -/
def SeamReady (v : SeamAmp) : Prop :=
  ∀ᶠ l in 𝓝 0,
    let x := K.seam i .back l
    ContDiffAt ℝ ∞ v l ∧
    circular (K.base x) (K.fleet.k x) (v l) ∧
    0 < intensity (K.base x) (v l) (v l)

def beamHalf (s : Half) (a : DomeAmp) : WaveFn :=
  waveE K i (stream K i s (seedScreen s a))

def beamPair (a : DomeAmp) : WaveFn :=
  beamHalf K i .back a + beamHalf K i .out a

def axisFrame (t : ℝ) : Quart.Frame :=
  (K.base (K.fleet.center i t), jacmat (K.fleet.chart i) (tx t 0))

theorem axisFrame_valid (g : K.Core) {t : ℝ} (ht : |t| < K.fleet.maxT) :
    Quart.Valid (axisFrame K i t) := by
  have hx : K.fleet.center i t ∈ K.zone := g.geometry.diamond i
    ⟨_, by simpa [dia] using ht, K.fleet.chart_center ..⟩
  exact ⟨g.base_good hx,
    show pull (Reduced.decode (K.base _)) _ = _
      from g.metric hx ▸ g.geometry.chart_ortho i t ht⟩

structure SeedLocal (β : Budget) (δ r : Hy ℝ) (D : Hy Device) (a : Hy DomeAmp) : Prop where
  links {d} : K.Range d → Ev (∀ t, |t| < d →
    Quart.Links D δ (t / δ) (axisFrame K i t) (fun v => a (t, v)))
  support {d} : K.Range d → Ev (∀ u, Dome d u → a u ≠ 0 → skyLabel u ∈ duty δ r)
  tame {d} : K.Range d → DomeTame β d a
  screen (s) {d} : K.Range d → (K.pier i).ScreenOK β d 1 (seedScreen s a)
  pure (s) {d} : K.Range d → Ev (∀ z, punct d z →
    let x := K.fleet.chart i z
    let w := fun θ => stream K i s (seedScreen s a) (z, θ)
    Musical 1 1 w ∧ circular (K.base x) (grad (K.fleet.φ i s) x) (harmon 1 w))

structure SeedEdge (β : Budget) (v : SeamAmp) (halves : Hy (Half → WaveFn))
    (bump : Hy (Label → ℝ)) : Prop where
  bump_tame : Tame β bump
  bump_support (l : Hy Label) : Ev (bump l ≠ 0) → Near (𝓝 0) l
  seam : Ev (∀ l ∈ K.fleet.labels,
    harmon 1 (fun θ => halves .back (K.seam i .back l, θ)) = bump l • v l)
  reg (s) {d} : K.Range d → K.WaveAt i d 1 β s (halves s)
  pure (s) {d} : K.Range d → Ev (∀ x ∈ K.overlap i d,
    Musical 1 1 (fun θ => halves s (x, θ)))
  equation (s) {d} : K.Range d → Ev (∀ x ∈ K.overlap i d, ∀ l, K.fleet.On i s l x →
    circular (K.base x) (K.fleet.k x) (harmon 1 (fun θ => halves s (x, θ))) ∧
    ∀ θ, (K.lc x).transport (jCov K.fleet.phase x)
      (j1 (fun y => halves s (y, θ)) x) = 0 ∧
      K.W K.fleet.phase (halves s) (x, θ) = 0)

class SeedAPI : Prop where
  seeds {K : Key} {i : Fin K.count} {β : Budget} {δ r : Hy ℝ} {v : SeamAmp} {g : ℝ}
      (G : K.Core) (hδ : Narrow β δ) (hr : Narrow β r) (hg : g ≤ 0)
      (hv : SeamReady K i v) :
    ∃ (D : Hy Device) (a : Hy DomeAmp) (bump : Hy (Label → ℝ)),
      Device.Design β D g r ∧ SeedLocal K i β δ r D a ∧
      SeedEdge K i β v (fun s => beamHalf K i s a) bump
  read_short {K : Key} (i : Fin K.count) {β : Budget} {d : ℝ}
      (G : K.Core) (hd : K.Range d) {ψ : Hy PhaseFn}
      (hψ : Axis β d (fun z => ψ z / rz z)) :
    Ev (∀ w : MeanFn,
      (∀ z, punct d z →
        phaseOp K i .back ψ z = -K.h (K.fleet.φ i .back) w (K.fleet.chart i z)) →
      ∀ l ∈ K.fleet.labels, K.Edible i w l →
        phaseE K i ψ (K.seam i .back l) = -K.readShort i w l)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar
