module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensShot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitAperture
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitScales

/-!
# Aperture and ray estimates across a leg and a wire

Quantitative estimates at specified cylinder times. Clock observations
give derivative estimates adapted to the radiation phase.
See Kit.4 and ELens.8–9.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Lens Ep Filter Topology

namespace Leg

/-- Actual ray output map. -/
def realOut (l : Leg) (g : Lens.Field) : Pose → Pose :=
  Ray.flow g 0 l.start l.stop

/-- And parallel transport. -/
def realPar (l : Leg) (g : Lens.Field) : Pose → Mat 4 :=
  Ray.transport g 0 l.start l.stop

/-- The rescaled actual output map, relative to its own center value. -/
def realAp (l : Leg) (g : Lens.Field) (L : ℝ) (v : Pose) : Pose :=
  L⁻¹ • (l.realOut g (l.z + L • v) - l.realOut g l.z)

variable [Epoch]

/--
Leg comparison for the tuning readings. Here `g` is actual, `G` ideal,
`L` aperture. In particular we compare *all* standard derivatives of
the rescaled output map to the ideal kick model, throughout subpower
inputs in aperture units.
-/
structure Mimic (l : ℋ Leg) (g G : ℋ Lens.Field) (L : ℋ ℝ) : Prop where
  clear {v : ℋ Pose} : K.Bd 0 v →
    ClearFlight g l.start l.stop (l.z + L • v) L⁻¹
  out : K.g.Dom (l.realOut g l.z - l.out G) shutter
  par {v : ℋ Pose} : K.Bd 0 v →
    K.g.Dom (l.realPar g (l.z + L • v) - l.transport G l.stop 1) shutter
  start_metric :
    H.Bd (-0.1) (g (Ray.event l.start l.z) - G (Ray.event l.start l.z))
  stop_metric :
    H.Bd (-0.1)
      (g (Ray.event l.stop (l.realOut g l.z)) - G (Ray.event l.stop (l.realOut g l.z)))
  ap {v : ℋ Pose} : K.Bd 0 v →
    K.g.Sym ⊤ (l.realAp g L - l.apOut G txJ) v (fun _ => 1) shutter

/-- Stability of actual ray map between negligibly separated settings. -/
structure Indistinguishable (l l' : ℋ Leg) (g g' : ℋ Lens.Field) (L : ℋ ℝ) : Prop where
  out : K.Negl (l.realOut g l.z - l'.realOut g' l'.z)
  par : K.Negl (l.realPar g l.z - l'.realPar g' l'.z)
  ap {v : ℋ Pose} (w) : K.Bd 0 v →
    K.Negl (pds w (l.realAp g L) v - pds w (l'.realAp g' L) v)

/-- Comparison through a leg, at power-small offsets (in aperture units).
At a fixed `t`: actual pose close to ideal stage `(u,θ)`, and spatial
displacement variation close to that from the ideal aperture map there.
Used to transfer *non-focusing* of the ideal model. -/
structure Shadows (l : ℋ Leg) (g G : ℋ Lens.Field) (z : ℋ Pose) (t u θ : ℋ ℝ) : Prop where
  stage : Ev (l.Stage u θ)
  close : K.g.Dom (u - t) shutter
  pose : K.g.Dom (Ray.flow g 0 l.start t z - l.pose G u θ) shutter
  dx {v w : ℋ Pose} : K.Bd 0 w → (¬ K.Lo 0 (v-w)) →
    ¬ K.Lo 0 ((fderiv ℝ (Ray.flow g 0 l.start t) z v).1 -
             (fderiv ℝ (l.ap G txJ u θ) 0 w).1)

/-- Mimic plus estimates at any intermediate time in the leg.
`C` spacetime clock for sharp estimates, agreeing with cylinder time near
ray when macroscopically outside the bend. -/
structure Sweep (l : ℋ Leg) (g G : ℋ Lens.Field) (L : ℋ ℝ) (C : ℋ (X 4 → ℝ)) :
    Prop extends Mimic l g G L where
  bright {v : ℋ Pose} {t : ℋ ℝ} : K.Bd 0 v → Ev (t ∈ Set.Icc l.start l.stop) →
    Bright g C l.start t (l.z + L • v) (H.val ^ 2) L⁻¹
  slow {v : ℋ Pose} {t : ℋ ℝ} : K.Bd 0 v → Ev (t ∈ Set.Icc l.start l.stop) →
    K.Lo 0 (t - l.t) →
    ClearFlight g l.start t (l.z + L • v) L⁻¹ ∧
      Ev (C =ᶠ[𝓝 (Shot.pt g l.start (t, l.z + L • v))] fun x => x 0)
  shadows {v : ℋ Pose} {t : ℋ ℝ} : (¬ K.Lo 0 v) → Ev (t ∈ Set.Icc l.start l.stop) →
    ∃ u θ : ℋ ℝ, Shadows l g G (l.z + L • v) t u θ

end Leg

namespace Wire

/-- Data at the cuts of a wire (central poses and frames for a phase plane). -/
structure Plan where
  ctr : ℕ → Pose
  pl : ℕ → X 3 →L[ℝ] Pose
deriving Inhabited

variable [Epoch]

/-- Consistency for a wire. Centers `ctr` at cuts: for each leg, match
design input and corresponding actual output to negligible error.
Phase-plane frames `pl`: match up, to power-small
error, under *linearized ideal aperture maps*. Frames span Lagrangian planes
(modulo power-small errors); spatial block nondegenerate, including at every
ideal stage of propagation through a leg. -/
structure Matched (W : ℋ Wire) (g G : ℋ Lens.Field) (P : ℋ Plan) : Prop where
  start {i : ℋ ℕ} : Ev (i < W.n) →
    K.Negl (P.ctr i - (W.leg i).z)
  stop {i : ℋ ℕ} : Ev (i < W.n) →
    K.Negl (P.ctr (i+1) - (W.leg i).realOut g (W.leg i).z)
  pl {i : ℋ ℕ} : Ev (i ≤ W.n) → K.Bd 0 (P.pl i)
  iso {i : ℋ ℕ} {u v : ℋ (X 3)} : Ev (i ≤ W.n) → K.Bd 0 u → K.Bd 0 v →
    ¬ K.Lo 0 (Ray.omega (P.pl i u) (P.pl i v))
  pos {i : ℋ ℕ} {v : ℋ (X 3)} : Ev (i ≤ W.n) → K.Mag 0 v →
    K.Lo 0 (P.pl i v).1
  stage {i : ℋ ℕ} {v : ℋ (X 3)} {u θ : ℋ ℝ} :
    Ev (i < W.n) → K.Mag 0 v → Ev ((W.leg i).Stage u θ) →
    K.Lo 0 (fderiv ℝ ((W.leg i).ap G txJ u θ) 0 (P.pl i v)).1
  end_pl {i : ℋ ℕ} {v : ℋ (X 3)} :
    Ev (i < W.n) → K.Bd 0 v →
    ¬ K.Lo 0 (fderiv ℝ ((W.leg i).apOut G txJ) 0 (P.pl i v) - P.pl (i+1) v)

/-- Estimates between distinct ordered cuts of a tuned wire. -/
structure Chain (W : ℋ Wire) (g : ℋ Lens.Field) (P : ℋ Plan) (L : ℋ ℝ) : Prop where
  clear {i j : ℋ ℕ} {v : ℋ Pose} :
    Ev (i < j) → Ev (j ≤ W.n) → (¬ K.Lo 0 v) →
    ClearFlight g (W.cut i) (W.cut j) (P.ctr i + L • v) L⁻¹
  ctr {i j : ℋ ℕ} :
    Ev (i < j) → Ev (j ≤ W.n) →
    K.Negl (Ray.flow g 0 (W.cut i) (W.cut j) (P.ctr i) - P.ctr j)
  pl {i j : ℋ ℕ} {v : ℋ Pose} {w : ℋ (X 3)} :
    Ev (i < j) → Ev (j ≤ W.n) → (¬ K.Lo 0 v) → K.Bd 0 w →
    ¬ K.Lo 0 (fderiv ℝ (Ray.flow g 0 (W.cut i) (W.cut j))
      (P.ctr i + L • v) (P.pl i w) - P.pl j w)

end Wire

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
