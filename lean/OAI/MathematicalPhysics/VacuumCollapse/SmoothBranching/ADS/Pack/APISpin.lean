module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBroad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircle

/-!
# Spinors and their polar map

For ADS, Profiles and reflections (explicit geometry underlying the graph)
and the radiation model of qpackwall. In particular the energy we use on
a cell chart is `erg` (leading term in the rescaled compact generator).

See `Spin.Algebra` and `Spin.Calc` for unconditional results, including

* Pauli algebra and spinor representations (e.g. `spC`, `spSigma`,
  `qmat`, `qa`, `spdet`, `spinGen_bdir`).
* Twistor's coordinates, `tw_decomp`. In particular on a horizontal
  twistor whose position isn't zero, `twTime`, `twImpact` exactly record
  the second component: `twAim_recover`.
* Sections of the Hopf map (`dir` on the sphere); `lift_arc_dir`,
  `liftsOn_descend_dir`, `momUnit_spec`.
* Estimates, e.g. `free_spMat` (bilinear at no price cost),
  `arc_dir`, `price_sub_dir`.

Here:

* `SpinTheory`: further twistor identities and angular disintegration.
* `PolarTheory`: spinor coordinates based on longitude. Used for
  radiation and tubes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc KSpin
open scoped ComplexConjugate

section

variable [Zoom]

/-- Innovation direction acting on a pair interaction at broad scale.
Terms: move centers, thicken first wave, change momenta by boosts.
The interaction uses a broad wave in the second slot, so no second
thickness variable. -/
def boostVel (q q' : K) (Z : Zond) (y : Sp) : K × K × Sp × Sp :=
  (-K.sin (q-q') * twTime Z, K.sin (q-q'),
    (-K.cos (q-q')) • spBoost (twImpact Z) Z.1, -spBoost (twImpact Z) y)

/-- Jacobian to energy with probability angles. -/
def spJac (E : K) : K := 16 * K.pi^2 * max E 0

def spSphere : Set Sp := {z | z ⬝ᵥ z = 1}

/-- Polar point in a chosen gauge for the phase. -/
def polarUnit (r : KS3) (φ v : K) : Sp := spin r (lonSp φ v)

/-- Averaging on the fiber of the Hopf map. -/
def fiberAvg {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (f : Sp → B) (n : KS2) : B :=
  ∫ᶻ θ, f (phase θ (momUnit n)) ∂circleZ

end

local macro "∀B " B:ident ", " t:term : term =>
  `(∀ {$B raw : Type} [AddCommGroup $B] [Module K $B] [Prices $B] [Arcs $B] [Cart $B]
      [AddCommGroup raw] [Module ℝ raw] [Reps $B raw] [RepsCart $B raw], $t)

class SpinTheory : Prop where
  /- Twistor identities -/
  twX_twMove [Zoom] (q : K) (Z W : Zond) :
    twX (twMove q Z) (twMove q W) = twX Z W

  twY_twMove [Zoom] (q : K) (Z W : Zond) :
    twY (twMove q Z) (twMove q W) = KC.I * (spdet Z.1 W.1 + spdet Z.2 W.2) / 2

  twX_twLoc_broad [Zoom] (q u : K) (Z : Zond) (q' : K) (y : Sp) :
    twX (twLoc q u Z) (twBroad q' y) =
      -spIP (K.sin ((q-q')/2) • Z.1 + K.cos ((q-q')/2) • u • Z.2) y / 2

  twY_twLoc_broad [Zoom] (q u : K) (Z : Zond) (q' : K) (y : Sp) :
    twY (twLoc q u Z) (twBroad q' y) =
      KC.I * spdet (K.cos ((q-q')/2) • Z.1 - K.sin ((q-q')/2) • u • Z.2) y / 2

  normSq_twX_broad [Zoom] (q : K) (z : Sp) (q' : K) (y : Sp) :
    (twX (twBroad q z) (twBroad q' y)).normSq =
      (1 - K.cos (q-q')) * (1 + (dir z).1 ⬝ᵥ (dir y).1) * erg z * erg y

  normSq_twY_broad [Zoom] (q : K) (z : Sp) (q' : K) (y : Sp) :
    (twY (twBroad q z) (twBroad q' y)).normSq =
      (1 + K.cos (q-q')) * (1 - (dir z).1 ⬝ᵥ (dir y).1) * erg z * erg y

  /- Invariance under an infinitesimal boost (up to phases that do
     not affect the interaction symbol). -/
  hasDifZ_twX_boost [Zoom] (q q' : K) {Z : Zond} (hz : Z.1 ≠ 0) (y : Sp) :
    HasDifZ (fun p : K × K × Sp × Sp =>
        twX (twLoc p.1 p.2.1 (p.2.2.1,Z.2)) (twBroad q' p.2.2.2))
      (q,0,Z.1,y) (boostVel q q' Z y)
      (-KC.I * ↑(twOut Z * K.cos ((q-q')/2)^2) * twX (twBroad q Z.1) (twBroad q' y))

  hasDifZ_twY_boost [Zoom] (q q' : K) {Z : Zond} (hz : Z.1 ≠ 0) (y : Sp) :
    HasDifZ (fun p : K × K × Sp × Sp =>
        twY (twLoc p.1 p.2.1 (p.2.2.1,Z.2)) (twBroad q' p.2.2.2))
      (q,0,Z.1,y) (boostVel q q' Z y)
      (-KC.I * ↑(twOut Z * K.sin ((q-q')/2)^2) * twY (twBroad q Z.1) (twBroad q' y))

  hasDifZ_spin [Zoom] (b : Fin 3 → K) (z : Sp) :
    HasDifZ (fun t : K => spin (KS3.exp ((t/2) • b)) z) 0 1 (spinGen b z)

  /- Change of variables. -/

  /-- Jacobian to energy in one plane. -/
  interval_rad_energy [Zoom] : ∀B B, ∀ {f : K → B} {b : K}, 0 ≤ b →
    LiftsOn f (Set.Icc 0 b) →
    (∫ᶻ r in 0..b, r • f r) = ∫ᶻ E in 0..b^2/4, (2:K) • f (2*K.sqrt E)

  lifts_fiberAvg [Zoom] : ∀B B, ∀ {f : Sp → B}, LiftsOn f spSphere →
    Lifts (fiberAvg f)

  fiberAvg_dir [Zoom] : ∀B B, ∀ {f : Sp → B}, LiftsOn f spSphere →
    ∀ z ∈ spSphere, fiberAvg f (dir z) = ∫ᶻ θ, f (phase θ z) ∂circleZ

  liftsOn_spJac_int [Zoom] : ∀B B, ∀ {f : Sp → B}, IntegrableZ f volumeZ →
    LiftsOn (fun z => ∫ᶻ E, spJac E • f ((2*K.sqrt E) • z)) spSphere

  kProb3_dir [Zoom] : ∀B B, ∀ {f : Sp → B}, LiftsOn f spSphere →
    ∫ᶻ z, f z.1 ∂kProb3 =
      ∫ᶻ n, (∫ᶻ θ, f (phase θ (momUnit n)) ∂circleZ) ∂kProb2

  volumeZ_erg [Zoom] : ∀B B, ∀ {f : Sp → B}, IntegrableZ f volumeZ →
    ∫ᶻ z, f z =
      ∫ᶻ z, (∫ᶻ E, spJac E • f ((2*K.sqrt E) • z.1)) ∂kProb3

  volumeZ_dir [Zoom] : ∀B B, ∀ {f : Sp → B}, IntegrableZ f volumeZ →
    (∀ θ z, f (phase θ z) = f z) →
    ∫ᶻ z, f z =
      ∫ᶻ n, (∫ᶻ E, spJac E • f ((2*K.sqrt E) • momUnit n)) ∂kProb2

export SpinTheory (twX_twMove twY_twMove twX_twLoc_broad twY_twLoc_broad
  normSq_twX_broad normSq_twY_broad hasDifZ_twX_boost hasDifZ_twY_boost
  hasDifZ_spin interval_rad_energy lifts_fiberAvg fiberAvg_dir liftsOn_spJac_int
  kProb3_dir volumeZ_erg volumeZ_dir)

/-- The polar map from energy, longitude and phase. -/
class PolarTheory : Prop where
  dot_lonSp [Zoom] (φ v : K) : lonSp φ v ⬝ᵥ lonSp φ v = 1
  dir_lonSp [Zoom] (φ v : K) : dir (lonSp φ v) = KS2.longitude φ v
  antip_lonSp [Zoom] (φ v : K) : antip (lonSp φ v) = lonSp (φ-K.pi) (-v)

  spin_az_lonSp [Zoom] (t φ v : K) :
    spin (KS3.az t) (lonSp φ v) = lonSp (φ+t) v

  lonSp_period [Zoom] (φ v : K) {k : K} (hk : IntK k) :
    lonSp (φ + 2*K.pi*k) v = phase (K.pi*k) (lonSp φ v)

  dot_polarUnit [Zoom] (r : KS3) (φ v : K) : polarUnit r φ v ⬝ᵥ polarUnit r φ v = 1
  dir_polarUnit [Zoom] (r : KS3) (φ v : K) : dir (polarUnit r φ v) = lon r φ v

  erg_polarPt [Zoom] (r : KS3) (p : Polar) : erg (polarPt r p) = max p.1 0
  dir_polarPt [Zoom] (r : KS3) {E : K} (h : 0 < E) (φ v : K) :
    dir (polarPt r (E,φ,v)) = lon r φ v

  polarPt_period [Zoom] (r : KS3) (E φ v : K) {k : K} (hk : IntK k) :
    polarPt r (E,φ + 2*K.pi*k,v) = phase (K.pi*k) (polarPt r (E,φ,v))

  lifts_lonSp [Zoom] : Lifts (Function.uncurry lonSp)
  lifts_polarPt [Zoom] : Lifts (Function.uncurry polarPt)

  arc_lonSp [Zoom] {φ v : K → K} (aφ : Arc φ) (av : Arc v)
      (hφ : ∀ t ∈ delta, High 0 (φ t - φ 0))
      (h : ∀ t ∈ delta, |v t| < 1)
      {p : ℝ} (hp : ∀ t ∈ delta, ExactPrice p (1-(v t)^2)) :
    Arc (fun t => lonSp (φ t) (v t))

  price_sub_lonSp [Zoom] {φ φ' v v' : K} {p : ℝ}
      (h : |v| < 1) (e : ExactPrice 0 (1-v^2))
      (hφ : Price p (φ-φ')) (hv : Price p (v-v')) :
    Price p (lonSp φ v - lonSp φ' v')

  polarWitness_spec [Zoom] (r : KS3) {z : Sp} (hz : z ≠ 0) :
    let d := polarWitness r z
    0 < d.1.1 ∧ |d.1.2.2| ≤ 1 ∧ z = phase d.2 (polarPt r d.1)

  polar_unique [Zoom] {r : KS3} {E φ v θ E' φ' v' θ' : K}
      (hE : 0 < E) (hv : |v| < 1)
      (h : phase θ (polarPt r (E,φ,v)) = phase θ' (polarPt r (E',φ',v'))) :
    E' = E ∧ v' = v ∧
      ∃ k l, IntK k ∧ IntK l ∧ φ' = φ + 2*K.pi*k ∧ θ' = θ - K.pi*k + 2*K.pi*l

  /- Full change of variables and phase-invariant version.
     Longitude and sine latitude with unnormalized area, phase with
     normalized circle measure. Thus radial Jacobian is 4π E. -/

  kProb3_polar [Zoom] : ∀B B, ∀ {f : Sp → B}, LiftsOn f spSphere → ∀ r,
    ∫ᶻ z, f z.1 ∂kProb3 =
      (4*K.pi)⁻¹ • ∫ᶻ φ in 0..2*K.pi, ∫ᶻ v in -1..1,
        ∫ᶻ θ, f (phase θ (polarUnit r φ v)) ∂circleZ

  volumeZ_polarPt [Zoom] : ∀B B, ∀ {f : Sp → B}, IntegrableZ f volumeZ → ∀ r,
    ∫ᶻ z, f z =
      ∫ᶻ φ in 0..2*K.pi, ∫ᶻ v in -1..1,
        ∫ᶻ θ, (∫ᶻ E, (4*K.pi*max E 0) • f (phase θ (polarPt r (E,φ,v)))) ∂circleZ

  kProb3_polar_invar [Zoom] : ∀B B, ∀ {f : Sp → B}, LiftsOn f spSphere →
    (∀ θ z, f (phase θ z) = f z) → ∀ r,
    ∫ᶻ z, f z.1 ∂kProb3 =
      (4*K.pi)⁻¹ • ∫ᶻ φ in 0..2*K.pi, ∫ᶻ v in -1..1,
        f (polarUnit r φ v)

  volumeZ_polarPt_invar [Zoom] : ∀B B, ∀ {f : Sp → B}, IntegrableZ f volumeZ →
    (∀ θ z, f (phase θ z) = f z) → ∀ r,
    ∫ᶻ z, f z =
      ∫ᶻ φ in 0..2*K.pi, ∫ᶻ v in -1..1,
        ∫ᶻ E, (4*K.pi*max E 0) • f (polarPt r (E,φ,v))

  /- Angular valuation by Plancherel on one radial line. -/
  angVal_radiation [Zoom] {x y : Rad} (hx : RadNice x) (hy : RadNice y)
      (r : KS3) (φ v : K) :
    angVal (fun z => kip (x z) (y z)) (lon r φ v) =
      (4*K.pi) • ∫ᶻ t, kip (radiation r x (t,φ,v)) (radiation r y (t,φ,v))

  angVal_radiation_apply [Zoom] {x y : Rad} (hx : RadNice x) (hy : RadNice y)
      (r : KS3) (φ v : K) (i : Fin 2) :
    angVal (fun z => conj (x z i) * y z i) (lon r φ v) =
      (4*K.pi) • ∫ᶻ t, conj (radiation r x (t,φ,v) i) * radiation r y (t,φ,v) i

export PolarTheory (dot_lonSp dir_lonSp antip_lonSp spin_az_lonSp lonSp_period
  dot_polarUnit dir_polarUnit erg_polarPt dir_polarPt polarPt_period
  lifts_lonSp lifts_polarPt arc_lonSp price_sub_lonSp
  polarWitness_spec polar_unique kProb3_polar kProb3_polar_invar
  volumeZ_polarPt volumeZ_polarPt_invar angVal_radiation angVal_radiation_apply)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
