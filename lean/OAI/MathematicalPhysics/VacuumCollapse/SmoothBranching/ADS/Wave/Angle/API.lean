module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeAngleMesh

/-!
# Angular synthesis

Interface to the dyadic positive inversion argument in the reflecting
proof (ADS, `isynth`).

We want radiation on the two-sphere with prescribed nonconstant part.
It will be assembled from a system of `Channel`s: at each width,
the channel gives radiation profiles around the equators of sample points.
A channel can also have auxiliary output.

* In **foundation**, we want isotropy and require positive coefficients.
  These need not be uniform in width; in fact they rapidly decrease.
* In **repair**, we want coefficients subject to positivity on just the
  satellite channels, and have a small allowance of additional spectral
  bandwidth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

/-- Radiation with bandwidth limited according to width. -/
def Band [Zoom] (ℓ : K) (f : KS2 → K) : Prop :=
  ∀ r : ℝ, Low r ℓ → RegularZ r f Set.univ

variable [Request] [Design] [Block]

/-- Power-gaining profile packets. -/
structure Tiny (ℓ : K) (f : KS2 → K) : Prop where
  band : Band ℓ f
  packets : ∃ J : K → K → KS2 → K,
    LiftsOn (fun p => J p.1 p.2.1 p.2.2) (pitchZ.set ×ˢ spinZ.set ×ˢ Set.univ) ∧
    (∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, Lint ℓ (J k a)) ∧
    f = fun x => nodeAvg (fun k a => push k a (J k a) x)

/-- Leakage allowed in satellite channels. -/
structure Leak (f : KS2 → K) : Prop where
  reg : RegularZ 1 f Set.univ
  price : Price (-(c 59 : ℝ)) f

/-- Channel at one width.

Rate at a node allows converting its radiation coefficient to a
count. Auxiliary output is linear in the coefficients. -/
structure Channel where
  core : K → KS2 → K
  rate : K → K → K
  aux : (K → K → K) → KS2 → K

def NodeLifts (y : K → K → K) : Prop :=
  LiftsOn (fun p => y p.1 p.2) (pitchZ.set ×ˢ spinZ.set)

namespace Channel

def send (C : Channel) (y : K → K → K) (x : KS2) : K :=
  nodeAvg (fun k a => y k a * push k a (C.core k) x) + C.aux y x

def tally (C : Channel) (y : K → K → K) : K :=
  nodeAvg (fun k a => y k a / C.rate k a)

structure Valid (C : Channel) (sat : Bool) (ℓ : K) : Prop where
  band (k : K) : k ∈ pitchZ.set → Band ℓ (C.core k)
  even (k : K) : k ∈ pitchZ.set → ∀ x, C.core k (-x) = C.core k x
  ord : sat = false →
    ∃ B, Ground ℓ B ∧ ∀ k ∈ pitchZ.set, Clean false ℓ (vert k) B (C.core k)
  sat_profile : sat = true →
    ∃ B, Ground ℓ B ∧ ∀ k ∈ pitchZ.set,
      ∃ f g h, Clean true ℓ (vert k) B f ∧ Wide (mon 1) g ∧ Leak h ∧ C.core k = f + g + h
  pos : sat = false → ∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, 0 < C.rate k a
  aux_linear (s : K) (y z) : NodeLifts y → NodeLifts z →
    C.aux (s • y + z) = s • C.aux y + C.aux z
  aux_even (y) : NodeLifts y → ∀ x, C.aux y (-x) = C.aux y x
  aux_ord : sat = false → ∀ y, NodeLifts y →
    (∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, |y k a| ≤ 1) →
    ∃ f g, Tiny ℓ f ∧ Tiny (mon 1) g ∧ C.aux y = f + g
  aux_sat : sat = true → ∀ y, NodeLifts y →
    (∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, |y k a| ≤ 1) → Leak (C.aux y)

/-- Liftability along parameters (these will include channel index). -/
structure Joint {X R : Type} [Reps X R] (C : X → Channel) (U : Set X) : Prop where
  core : LiftsOn (fun p => (C p.1).core p.2.1 p.2.2) (U ×ˢ pitchZ.set ×ˢ Set.univ)
  rate : LiftsOn (fun p => (C p.1).rate p.2.1 p.2.2) (U ×ˢ pitchZ.set ×ˢ spinZ.set)
  aux {P Q : Type} [Reps P Q] (V : Set P) (x : P → X) (y : P → K → K → K) :
    LiftsOn x V → Set.MapsTo x V U →
    LiftsOn (fun p => y p.1 p.2.1 p.2.2) (V ×ˢ pitchZ.set ×ˢ spinZ.set) →
    (∀ p ∈ V, ∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, Price 0 (y p k a)) →
    LiftsOn (fun p => (C (x p.1)).aux (y p.1) p.2) (V ×ˢ Set.univ)

end Channel

theorem Tiny.zero (ℓ : K) : Tiny ℓ 0 := by
  refine ⟨fun _ _ => .const _, fun _ _ _ => 0, .const _, fun _ _ _ _ => ?_, ?_⟩
  · refine ⟨.const _, fun _ h => (h rfl).elim, 0, .zero, fun _ => ?_⟩
    constructor <;> intros <;> simp [Angle.band]
  · funext x
    simp [nodeAvg, push]

theorem Leak.zero : Leak 0 :=
  ⟨.const _, .zero⟩
def downWeight (s t M m : K) : K :=
  K.exp (-(s*m + t * max 0 (m-M)) * K.log 2)

/-- Foundation weights. They become very steep halfway up. -/
def weightBase (m : K) : K :=
  downWeight 1 (K.real (Jj / (10*a₁))) (last (a₁/16)) m

def emit (e : ℝ) (C : K → Channel) (y : K → K → K → K) (x : KS2) : K :=
  ∫ᶻ m, (C m).send (y m) x ∂chanZ e

structure Foundation (C : K → Channel) (target : KS2 → K)
    (y : K → K → K → K) : Prop where
  lifts : LiftsOn (fun p => y p.1 p.2.1 p.2.2)
    ((chanZ (a₁/8)).set ×ˢ pitchZ.set ×ˢ spinZ.set)
  size (m k a : K) : m ∈ (chanZ (a₁/8)).set → k ∈ pitchZ.set → a ∈ spinZ.set →
    y m k a ∈ Set.Icc (weightBase m / 2) (2 * weightBase m)
  lock (m : K) : m ∈ (chanZ (a₁/8)).set →
    (C m).tally (y m) = (C m).tally (fun _ _ => weightBase m)
  error : ∃ b : K, ∀ x, Price (Jj/200) (emit (a₁/8) C y x - target x - b)

structure Repaired (e : ℝ) (C : K → Channel) (target : KS2 → K)
    (y : K → K → K → K) : Prop where
  size (m k a : K) : m ∈ (chanZ e).set → k ∈ pitchZ.set → a ∈ spinZ.set →
    Price (-(c 60 : ℝ)) (y m k a)
  sat_nonneg (m k a : K) : m ∈ (chanZ e).set → k ∈ pitchZ.set → a ∈ spinZ.set →
    satellite m = true → 0 ≤ y m k a
  lock (m : K) : m ∈ (chanZ e).set → satellite m = false → (C m).tally (y m) = 0
  error : ∃ b : K, ∀ x, Price (c 61.5) (emit e C y x - target x - b)

class Synthesis : Prop where
  /-- Foundation. Here the target is small, e.g. to compensate radiation from
  buffer or reserve sites. -/
  foundation (C : K → Channel) (target : KS2 → K) :
    Channel.Joint C (chanZ (a₁/8)).set →
    (∀ m ∈ (chanZ (a₁/8)).set, (C m).Valid false (width m)) →
    RegularZ (1+a₁/32) target Set.univ →
    (∀ x, target (-x) = target x) →
    Price 100 target →
    ∃ y, Foundation C target y
  /-- Correction, allowing extra parameters for simultaneous use, e.g.
  with different targets at different parts of the lattice. -/
  repair {X R : Type} [Reps X R] (U : Set X) (r e : ℝ)
      (C : X → K → Channel) (target : X → KS2 → K) :
    baseTier ≤ r → r < 1 + e → e ≤ a₁ →
    Channel.Joint (fun p => C p.1 p.2) (U ×ˢ (chanZ e).set) →
    (∀ x ∈ U, ∀ m ∈ (chanZ e).set, (C x m).Valid (satellite m) (width m)) →
    LiftsOn (fun p => target p.1 p.2) (U ×ˢ Set.univ) →
    (∀ x ∈ U, RegularZ r (target x) Set.univ) →
    (∀ x ∈ U, ∀ a, target x (-a) = target x a) →
    (∀ x ∈ U, Price 0 (target x)) →
    ∃ y : X → K → K → K → K,
      LiftsOn (fun p => y p.1 p.2.1 p.2.2.1 p.2.2.2)
        (U ×ˢ (chanZ e).set ×ˢ pitchZ.set ×ˢ spinZ.set) ∧
      ∀ x ∈ U, Repaired e (C x) (target x) (y x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle
