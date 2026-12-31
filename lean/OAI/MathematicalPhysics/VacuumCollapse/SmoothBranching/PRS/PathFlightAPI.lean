module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathFlightSign

/-!
# Flight API

Properties of through-rays for calibration of laser paths (PRS III, IV).
Coordinates and ray momenta in the outward convention; as in `Stab.Port`, covectors
positive on future timelike. The sign of the covector flips between chambers.

* `Laws`: fixed-metric facts; crossings, contacts, exclusivity.
* `Steady`: varying metrics (strong convergence, fixed period);
  includes quantitative bounds through infinite age, pole convergence and
  clearance, uniformly near a given detuned layout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Flight
open Stab.Port Cyl Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-! ## Single metrics -/

abbrev ringSet := Icc enter radius
abbrev zoneSet : Set (V 4) := {z | rad (sp z) ≤ radius}

def tangent (g : Fabric) (d : Bool) (v : Sky) : V 4 :=
  tx 1 (Bichar.vel (gout d g v.1) v.2)

variable (g : Fabric)

/-- Properties along a ray branch at any time at or after the rim. -/
structure At (b d : Bool) (u : Sky) (t : ℝ) : Prop where
  rad_le : rad (sp (sky g b d u t).1) ≤ radius
  ne : (sky g b d u t).2 ≠ 0
  through {s} : cross g b d u radius ≤ s →
    Bichar.Through (gout d g) zoneSet t (sky g b d u t).phase s
  atTime {s} : cross g b d u radius ≤ s →
    (sky g b d u t).atTime (gout d g) s = sky g b d u s
  hasDerivAt :
    HasDerivAt (sky g b d u) ((sky g b d u t).rayGen (gout d g)) t
  event_deriv :
    deriv (fun s => (sky g b d u s).1) t = tangent g d (sky g b d u t)
  cd : ContDiffAt ℝ 2 (fun p : Sky × ℝ => sky g b d p.1 p.2) (u, t)
  contact (v : Sky × ℝ) :
    (sky g b d u t).cov (gout d g) ⬝ᵥ
      (fderiv ℝ (fun p : Sky × ℝ => sky g b d p.1 p.2) (u, t) v).1 =
    (if d = b then 1 else -1) * (u.cov (gout b g) ⬝ᵥ v.1.1)
  lens : (d = b → t ≠ u.t) → ∀ w,
    (fderiv ℝ (fun p : Sky × ℝ => sky g b d p.1 p.2) (u, t) ((0, w), 0)).1 = 0 →
      ∃ r : ℝ, w = r • u.2
  rad_le_iff {r} : r ∈ ringSet →
    (rad (sp (sky g b d u t).1) ≤ r ↔ cross g b d u r ≤ t)
  rad_lt_iff {r} : r ∈ ringSet →
    (rad (sp (sky g b d u t).1) < r ↔ cross g b d u r < t)
  rad_eq_iff {r} : r ∈ ringSet →
    (rad (sp (sky g b d u t).1) = r ↔ cross g b d u r = t)

structure Crosses (b d : Bool) (u : Sky) (r : ℝ) : Prop where
  ge : cross g b d u radius ≤ cross g b d u r
  rad_eq : rad (sp (sky g b d u (cross g b d u r)).1) = r
  transverse : deriv (fun t => rad (sp (sky g b d u t).1)) (cross g b d u r) < 0
  cd : ContDiffAt ℝ 2 (fun p : Sky × ℝ => cross g b d p.1 p.2) (u, r)
  put_eq :
    putAt d (sky g b d u (cross g b d u r)).1 =
      putAt (!d) (sky g b (!d) u (cross g b (!d) u (invR r))).1
  across :
    turnSky (sky g b (!d) u (cross g b (!d) u (invR r))) =
      acrossSky g d (turnSky (sky g b d u (cross g b d u r)))

structure Profile (b : Bool) (u : Sky) : Prop where
  nonzero : u.2 ≠ 0
  before {r} : r ∈ ringSet → cross g b b u r < u.t
  point (d) {t} : cross g b d u radius ≤ t → At g b d u t
  crosses (d) {r} : r ∈ ringSet → Crosses g b d u r
  anti (d) : StrictAntiOn (cross g b d u) ringSet
  vertex : sky g b b u u.t = u
  home {t} : cross g b b u radius ≤ t → sky g b b u t = u.atTime (gout b g) t
  through {t} : cross g b b u radius ≤ t →
    Bichar.Through (gout b g) zoneSet u.t u.phase t
  lens {t} : cross g b b u radius ≤ t → t ≠ u.t → Geometry.Lens (gout b g) u.t u.phase t
  outgoing {t} : u.t ≤ t → rad (sp (sky g b b u t).1) < 0.11

structure FinalLaw (b : Bool) : Prop where
  unit (t) : rad (finalDir g b t).2 = 1
  small (t) : rad (sp (finalDir g b t).1) < 0.11
  through (t s) : Bichar.Through (gout b g) zoneSet t (finalDir g b t).phase s
  pRay (t s) : Bichar.pRay (gout b g) t (finalDir g b t).phase s = (finalDir g b s).phase
  misses {t z} : Track g b (sp z) → z ≠ (finalDir g b t).1
  transverse {u t} : OK g b u → cross g b b u radius ≤ t →
    (sky g b b u t).1 = (finalDir g b t).1 →
    tangent g b (sky g b b u t) ≠ tangent g b (finalDir g b t)

structure EchoLaw (T : ℝ) : Prop where
  cross {b u} : OK g b u → ∀ d, ∀ r ∈ ringSet,
    cross g b d (u.shift T) r = cross g b d u r + T
  sky {b u} : OK g b u → ∀ d, ∀ t ≥ Flight.cross g b d u radius,
    sky g b d (u.shift T) (t + T) = (sky g b d u t).shift T
  safe {b u} : Safe g b u → Safe g b (u.shift T)
  earlier {b z z'} : Earlier g b z z' → Earlier g b (z + tx T 0) (z' + tx T 0)
  node {b a} : SafeNode g b a → SafeNode g b (a.shift T)
  launch {b a} : SafeNode g b a → launch g b (a.shift T) = (launch g b a).shift T

structure Contact (b : Bool) (u v : Sky) (t : ℝ) : Prop where
  between : t ∈ Ioo u.t v.t
  transverse : tangent g b (sky g b b u t) ≠ tangent g b (sky g b b v t)
  before : cross g b b u radius < t ∧ cross g b b v radius < t
  unique {s} : Hit g b u v s → s = t

structure Laws (p : ℕ) : Prop where
  vertical {b z} : Track g b (sp z) → (Cone.ofSlice (gout b g z)).time (tx 1 0)
  profile {b u} : OK g b u → Profile g b u
  final (b) : FinalLaw g b
  echo (k : ℤ) : EchoLaw g (Cyl.shift (k*p))
  contact {b u v t} : OK g b u → OK g b v → Earlier g b u.1 v.1 → Hit g b u v t →
    Contact g b u v t
  unique {b d u v t} : OK g b u → OK g b v → u.1 = v.1 → Meet g b b d u v t →
    (d = b → t ≠ u.t) → ∃ r > (0 : ℝ), v.2 = r • u.2
  high (j : ℕ) : IsCd (j+1 : ℕ) g → ∀ {b u}, OK g b u → ∀ d,
    (∀ t ≥ cross g b d u radius,
      ContDiffAt ℝ j (fun p : Sky × ℝ => sky g b d p.1 p.2) (u, t)) ∧
    (∀ r ∈ ringSet,
      ContDiffAt ℝ j (fun p : Sky × ℝ => cross g b d p.1 p.2) (u, r))

variable {g}

theorem Laws.misses {p : ℕ} (H : Laws g p)
    {b : Bool} {u : Sky} (hu : OK g b u) {z : V 4}
    (h : Earlier g b u.1 z ∨ Earlier g b z u.1)
    {t} (ht : cross g b b u radius ≤ t) : (sky g b b u t).1 ≠ z := by
  intro he
  let v : Sky := (z, u.2)
  have hv : OK g b v := ⟨h.elim Earlier.track' Earlier.track, hu.ne⟩
  have hp := H.profile hv
  have het : v.t = t := by rw [show v.t = z 0 from rfl, ← he]; exact sky_t ..
  have hi : Hit g b u v v.t :=
    ⟨by rwa [het],
     (hp.before (right_mem_Icc.mpr (enter_range.2.le.trans (by norm_num [radius])))).le,
     by rw [hp.vertex, het]; exact he⟩
  exact h.elim (fun h => lt_irrefl _ (H.contact hu hv h hi).between.2)
    (fun h => lt_irrefl _ (H.contact hv hu h hi.symm).between.1)

/-! ## Strong convergence -/

/-- Room around every pair of distinct packets in a roster. -/
structure Room (h g : Fabric) (m : ℕ) (a : UnitID → Node) (δ : ℝ) : Prop where
  safe {i : UnitID} {u} : i.Active m → dist u (launch g i.origin (a i)) < δ →
    Safe h i.origin u
  apart {i j : UnitID} : i.Active m → j.Active m → i ≠ j → i.origin = j.origin →
    δ < dist (a i).time (a j).time
  misses {i j : UnitID} {u} : i.Active m → j.Active m → i ≠ j →
    dist u (launch g i.origin (a i)) < δ →
    ∀ t ≥ cross h i.origin j.origin u radius,
      δ < dist (sky h i.origin j.origin u t).1 (a j).event
  separated {i j : UnitID} {u v} : i.Active m → j.Active m → i ≠ j →
    dist u (launch g i.origin (a i)) < δ → dist v (launch g j.origin (a j)) < δ →
    ∀ d t, ¬Meet h i.origin j.origin d u v t

/-- Long-time flow bounds anywhere in the chamber. -/
structure Cost (ξ : ℝ) (h : Fabric) (b : Bool) (s : ℝ) (e : Bichar.Phase) (t : ℝ) :
    Prop where
  through : Bichar.Through (gout b h) zoneSet s e t
  lo : Real.exp (-ξ * (t-s)) ≤ rad (Bichar.ray (gout b h) s e t).2
  hi : rad (Bichar.ray (gout b h) s e t).2 ≤ Real.exp (ξ * (t-s))
  jac : ‖Bichar.phaseD (Bichar.ray (gout b h)) s e t‖ ≤ Real.exp (ξ * (t-s))

structure Steady (n p k : ℕ) (f : Hy Fabric) (g : Fabric) : Prop where
  course : Ev (Course n p f)
  track {b x} {y : Hy (V 3)} :
    Track g b x → Near (𝓝 x) y → Ev (Track f b y)
  earlier {b x x'} {y y' : Hy (V 4)} :
    Earlier g b x x' → Near (𝓝 x) y → Near (𝓝 x') y' → Ev (Earlier f b y y')
  safe {b u} {v : Hy Sky} :
    Safe g b u → Near (𝓝 u) v → Ev (Safe f b v)
  node {b a} {a' : Hy Node} :
    SafeNode g b a → Near (𝓝 a) a' → Ev (SafeNode f b a')
  go {b a} {a' : Hy Node} :
    SafeNode g b a → Near (𝓝 a) a' →
    Near (𝓝 (launch g b a)) (launch f b a')
  skyC {b u} : OK g b u → ∀ d, ∀ t ≥ cross g b d u radius,
    TendsCAt (k-1 : ℕ) uf
      (fun _ (x : Sky × ℝ) => sky f b d x.1 x.2)
      (fun     x            => sky g b d x.1 x.2) (u, t)
  crossC {b u} : OK g b u → ∀ d, ∀ r ∈ ringSet,
    TendsCAt (k-1 : ℕ) uf
      (fun _ (x : Sky × ℝ) => cross f b d x.1 x.2)
      (fun     x            => cross g b d x.1 x.2) (u, r)
  /-- Long duration, any unit sky. -/
  cost (b) {s t : Hy ℝ} {e : Hy Bichar.Phase} :
    Near atTop (t-s) → Ev (rad e.1 ≤ radius ∧ rad e.2 = 1) →
    Ev (Cost (3 * cap n) f b s e t)
  /-- Sky variation remains visible at large age. -/
  slow {b u} {v : Hy Sky} {w} {w' : Hy (V 3)} :
    OK g b u → Near (𝓝 u) v → (∀ r : ℝ, w ≠ r • u.2) → Near (𝓝 w) w' →
    ∀ d (t : Hy ℝ), Near atTop t →
    Near atTop (Real.exp (cap n * t) *
      ‖(fderiv ℝ (fun x : Sky × ℝ => sky f b d x.1 x.2) (v, t) ((0, w'), 0)).1‖)
  /-- Ray converges projectively to sink generator at infinite age,
  reading any finite slice after recentering by an echo. -/
  sink {b u} {v : Hy Sky} :
    Safe g b u → Near (𝓝 u) v →
    ∀ d (k : Hy ℤ), Near atTop k → ∀ {s} {t : Hy ℝ},
      Near (𝓝 s) (t - Cyl.shift (k*p)) →
      Near (𝓝 (finalDir g d s).phase) (Bichar.normed (sky f b d v t).phase)
  /-- Uniform clearance. -/
  room {m a} : Repeat m p a → Clear m g a → ∃ δ > 0, Ev (Room f g m a δ)
  /-- If neighboring launches have distinct vertices along a short timelike chord,
  their rays cannot meet. -/
  short {b u} {v w : Hy Sky} {a} {a' : Hy (V 4)} :
    OK g b u → Near (𝓝 u) v → Near (𝓝 u) w →
    (Cone.ofSlice (gout b g u.1)).time a → Near (𝓝 a) a' →
    Ev (∃ r : ℝ, 0 < r ∧ w.1 - v.1 = r • a') →
    Ev (Earlier f b v.1 w.1 ∧ ∀ d t, ¬Meet f b b d v w t)

/-! ## Interface -/

class API : Prop where
  laws {n p : ℕ} {g : Fabric} : Course n p g → Laws g p
  steady {n p k : ℕ} {f : Hy Fabric} {g : Fabric} :
    Drift k p f g → 5 ≤ k → Course n p g → IsCd k g → Steady n p k f g
  /-- Germ agreement along one through-ray determines any initial pieces
  reaching through their overlap. -/
  agree {g g' : Fabric} {b u} (h : Profile g b u) (h' : Profile g' b u)
      {R : ℝ} (hR : R ∈ Icc 0.125 radius)
      {S : ℝ} (hs : u.t ≤ S) (hc : cross g b (!b) u enter ≤ S)
      (he : ∀ d, ∀ t ∈ Icc (cross g b d u R) S,
        g =ᶠ[𝓝 (putAt d (sky g b d u t).1)] g') (d) :
    (∀ r ∈ Icc enter R, cross g b d u r = cross g' b d u r) ∧
    (∀ t ∈ Icc (cross g b d u R) S, sky g b d u t = sky g' b d u t)

namespace Drift
export API (steady)
end Drift
namespace Profile
export API (agree)
end Profile
end Flight
end

namespace Course
export Flight.API (laws)
end Course

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
