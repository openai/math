module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Normal transport in Robinson-field optics

This is a Green operator near a fixed hyperbolic normal form. Used
after the value cohomology step in the two-jet/one-jet graph
normalizations, when the two normal entries remain to be solved.
See ADS `roptic`.

One can invert after restricting to a single trajectory; liftability
crucially controls global homogeneities (the time set contains arbitrarily
many exponential scales in the relevant sense). No averaging or decay
condition on the source, or adjustable boundary data, is needed.

Basic API `green`: a total operator (specified for `Ready` inputs).
Field wrapper `glow`: apply along a background flow.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Glow

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Set
open scoped Matrix

section
variable [Zoom]

abbrev Vec := Fin 2 → K
abbrev Mat := Matrix (Fin 2) (Fin 2) K

/-- Normal form with speed `c` (may vary, stays in a fixed positive compact interval). -/
def Near (A : Mat) : Prop :=
  ∃ c ∈ Icc (0.05 : K) 4,
    |A 0 0| ≤ c / 100 ∧ |A 0 1 - c / 3| ≤ c / 100 ∧
    |A 1 0 - 3 * c| ≤ c / 100 ∧ |A 1 1| ≤ c / 100

def T : Set K := {t | Price 0 t}

structure Ready (A : K → Mat) (f : K → Vec) : Prop where
  liftsA : LiftsOn A T
  liftsF : LiftsOn f T
  near : ∀ t ∈ T, Near (A t)

/-- Solves `y' + A y = f`. -/
def hold (A : K → Mat) (f : K → Vec) (y : K → Vec) : Prop :=
  LiftsOn y T ∧ ∀ t ∈ T, HasDifZ y t 1 (f t - A t *ᵥ y t)

open Classical in
/-- Solution value at the center. -/
def green (A : K → Mat) (f : K → Vec) : Vec :=
  if h : ∃ y, hold A f y then h.choose 0 else 0

variable {D R : Type}

/-- Solve along the flow of `X`. -/
def glow (X : K → D → D) (A : D → Mat) (f : D → Vec) (x : D) : Vec :=
  green (fun t => A (X t x)) (fun t => f (X t x))

variable [Reps D R]

structure ReadyOn (X : K → D → D) (A : D → Mat) (f : D → Vec) (S : Set D) : Prop where
  liftsX : LiftsOn (Function.uncurry X) (T ×ˢ S)
  mapsTo : ∀ t ∈ T, MapsTo (X t) S S
  zero : ∀ x ∈ S, X 0 x = x
  add : ∀ t ∈ T, ∀ u ∈ T, ∀ x ∈ S, X (t + u) x = X t (X u x)
  liftsA : LiftsOn A S
  liftsF : LiftsOn f S
  near : ∀ x ∈ S, Near (A x)
end

class Theory : Prop where
  exists_hold [Zoom] {A f} : Ready A f → ∃ y, hold A f y

  eq_green [Zoom] {A f y} (h : Ready A f) (hy : hold A f y) : y 0 = green A f

  price_green [Zoom] {A f p} (h : Ready A f)
    (hp : ∀ t ∈ T, Price p (f t)) : Price p (green A f)

  bound_green [Zoom] {A f C} (h : Ready A f)
    (hC : ∀ t ∈ T, ∀ i, |f t i| ≤ C) : ∀ i, |green A f i| ≤ 1000 * C

  lifts_green [Zoom] {D R : Type} [Reps D R]
    {A : D → K → Mat} {f : D → K → Vec} {S : Set D}
    (ha : LiftsOn (Function.uncurry A) (S ×ˢ T))
    (hf : LiftsOn (Function.uncurry f) (S ×ˢ T))
    (hn : ∀ x ∈ S, ∀ t ∈ T, Near (A x t)) :
    LiftsOn (fun x => green (A x) (f x)) S

  /-- Charge `p` arbitrary: an (arbitrarily coarse) uniform source price suffices.
  No joint lifts, no arc conditions off the given `delta`-family. -/
  arc_green [Zoom] {A : K → K → Mat} {f : K → K → Vec} (p : ℝ)
    (h : ∀ x ∈ delta, Ready (A x) (f x))
    (hp : ∀ x ∈ delta, ∀ t ∈ T, Price p (f x t))
    (ha : ∀ t ∈ T, Arc (fun x => A x t))
    (hf : ∀ t ∈ T, Arc (fun x => f x t)) :
    Arc (fun x => green (A x) (f x))

  green_congr [Zoom] {A A' f f'} (ha : EqOn A A' T) (hf : EqOn f f' T)
    (h : Ready A f) : green A f = green A' f'

  green_shift [Zoom] {A f y} (h : Ready A f) (hy : hold A f y) {t} (ht : t ∈ T) :
    green (fun u => A (u + t)) (fun u => f (u + t)) = y t

  green_add [Zoom] {A f g} (h : Ready A f) (h' : Ready A g) :
    green A (fun t => f t + g t) = green A f + green A g

  green_smul [Zoom] {A f} (h : Ready A f) (c : K) :
    green A (fun t => c • f t) = c • green A f

  ready_trajectory [Zoom] {D R : Type} [Reps D R] {X A f S} {x : D}
    (h : ReadyOn X A f S) (hx : x ∈ S) :
    Ready (fun t => A (X t x)) (fun t => f (X t x))

  hasDifZ_glow [Zoom] {D R : Type} [Reps D R] {X A f S} {x : D}
    (h : ReadyOn X A f S) (hx : x ∈ S) :
    HasDifZ (fun t => glow X A f (X t x)) 0 1 (f x - A x *ᵥ glow X A f x)

  lifts_glow [Zoom] {D R : Type} [Reps D R] {X A f} {S : Set D}
    (h : ReadyOn X A f S) : LiftsOn (glow X A f) S

  arc_glow [Zoom] {D R : Type} [Reps D R] {X A f} {S : Set D} {α : K → D}
    (p : ℝ) (h : ReadyOn X A f S) (hm : MapsTo α delta S)
    (hp : ∀ x ∈ S, Price p (f x))
    (ha : ∀ t ∈ T, Arc (fun x => A (X t (α x))))
    (hf : ∀ t ∈ T, Arc (fun x => f (X t (α x)))) :
    Arc (fun x => glow X A f (α x))

export Theory (exists_hold eq_green price_green bound_green lifts_green arc_green
  green_congr green_shift green_add green_smul ready_trajectory hasDifZ_glow lifts_glow arc_glow)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Glow
