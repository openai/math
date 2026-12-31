module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.WF

/-!
# Box wavefront calculus

See ADS qecho (box frequencies). `WF f ξ`: frequency `ξ` seen in a
unit tile when testing against some compact cutoff. See `WF.lean` for
the definitions.

We use it for scalar-valued (`KC`) functions which lift on the tile. No
further a priori regularity is needed. Fourier testing recovers exact
regularity widths. For example, in a direction `v` of subpower size,
`f` has regularity (`Arc`) along `v` throughout the tile iff every WF
frequency pairs to subpower size against `v`.

A basic trick here is Fourier insertion without extra regularity. Given
an integral of a weight times `f` at some argument in the tile, if this
is nonzero, we may replace `f` by a plane wave of some WF frequency and
still have nonzero result (`insert_wf`). So to study wavefront through
an operation we often just have to test with plane waves.

We include changes of coordinates: controlling WF in a pullback by
a map nearly affine in tile units. In particular we get frequency
covariance in a certain band for transitions extending nicely to a
larger scale (`Room`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

section

variable {A B S T : Type}

variable [Prices A] [Prices B]

theorem mem_tile {x : A} : x ∈ tile A ↔ Price 0 x := .rfl

theorem tile_prod : tile (A × B) = tile A ×ˢ tile B := rfl

variable [Zoom] [Sub A] [Zero A] [Sub B] [Zero B] [Arcs A] [Arcs B] [Reps A S] [Reps B T]

/-- Behaves well on a larger disc. The `p` here is the positive
tier exponent; the disc has price `-p`. -/
structure Room (p : ℝ) (g : A → B) : Prop where
  pos : 0 < p
  maps : Set.MapsTo g (disc (-p) 0) (disc (-p) 0)
  lifts : LiftsOn g (disc (-p) 0)
  hol : Hol g (disc (-p) 0)

end

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

local macro "∀shape " A:ident R:ident ", " e:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
     [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $e)

/-- Wavefront tools in one box. -/
class LocalTheory : Prop where
  -- Test functions

  exists_plateau : ∀ [Zoom], ∀shape A S, ∀ {s : Set A}, CompactZ s → s ⊆ tile A →
    ∃ χ : A → KC, Test χ ∧ ∀ x ∈ s, χ x = 1

  lifts_cut : ∀ [Zoom], ∀shape A S, ∀ {X R : Type} [Reps X R] {U : Set X} {g : X → A}
    {B T : Type} [Reps B T] [Zero B] {f : X → B} {s : Set A},
    LiftsOn g U → LiftsOn f {x | x ∈ U ∧ g x ∈ tile A} →
    CompactZ s → s ⊆ tile A → (∀ x ∈ U, f x ≠ 0 → g x ∈ s) →
    LiftsOn f U

  lifts_mul : ∀ [Zoom], ∀shape A S, ∀ {χ f : A → KC},
    Test χ → LiftsOn f (tile A) → Lifts (fun x => χ x * f x)

  mul_quiet : ∀ [Zoom], ∀shape A S, ∀ {χ f : A → KC},
    Test χ → Quiet f → Test (fun x => χ x * f x)

  mul_prod : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {χ : A → KC} {ψ : B → KC},
    Test χ → Test ψ → Test (fun x : A × B => χ x.1 * ψ x.2)

  -- Basics

  exists_wf : ∀ [Zoom], ∀shape A S, ∀ {f : A → KC} {x},
    LiftsOn f (tile A) → x ∈ tile A → f x ≠ 0 → ∃ ξ, WF f ξ

  saturate : ∀ [Zoom], ∀shape A S, ∀ {f : A → KC} {ξ η},
    WF f ξ → Price 0 (η - ξ) → WF f η

  wf_conj_iff : ∀ [Zoom], ∀shape A S, ∀ {f : A → KC} {ξ},
    WF (fun x => conj (f x)) ξ ↔ WF f (-ξ)

  of_quiet_mul : ∀ [Zoom], ∀shape A S, ∀ {f g : A → KC} {ξ},
    WF (fun x => f x * g x) ξ → Quiet f → WF g ξ

  -- Detecting regularity

  arc_iff_wf : ∀ [Zoom], ∀shape A S, ∀ {f : A → KC} {v},
    LiftsOn f (tile A) → Price 0 v →
    ((∀ x ∈ tile A, Arc (fun t => f (x + t • v))) ↔
      ∀ ξ, WF f ξ → Price 0 (pairZ ξ v))

  hol_iff_wf : ∀ [Zoom], ∀shape A S, ∀ {f : A → KC} {p : ℝ},
    LiftsOn f (tile A) → 0 ≤ p →
    ((∀ x ∈ tile A, Hol f (disc p x)) ↔ ∀ ξ, WF f ξ → Price (-p) ξ)

  hol_tile_iff_wf : ∀ [Zoom], ∀shape A S, ∀ {f : A → KC}, LiftsOn f (tile A) →
    (Hol f (tile A) ↔ ∀ ξ, WF f ξ → Price 0 ξ)

  -- Limits and differentiation

  of_approx : ∀ [Zoom], ∀shape A S, ∀ {f : A → KC} {P : (A → KC) → Prop} {ξ},
    WF f ξ → LiftsOn f (tile A) →
    (∀ s, CompactZ s → s ⊆ tile A → ∀ p,
      ∃ g, P g ∧ LiftsOn g (tile A) ∧ ∀ x ∈ s, Price p (g x - f x)) →
    ∃ g, P g ∧ WF g ξ

  of_arc_difZ : ∀ [Zoom], ∀shape A S, ∀ {f : K → A → KC} {ξ} {v : K},
    WF (fun x => difZ (fun t => f t x) 0 v) ξ →
    (∀ x ∈ tile A, Arc (fun t => f t x)) → (∀ t ∈ delta, LiftsOn (f t) (tile A)) →
    ∃ t ∈ delta, 0 < t ∧ WF (f t) ξ

  of_difZ : ∀ [Zoom], ∀shape A S, ∀ {f : A → KC} {v ξ} {p : ℝ},
    WF (fun x => difZ f x v) ξ → LiftsOn f (tile A) → (∀ x ∈ tile A, Hol f (disc p x)) →
    WF f ξ

  -- Insertion

  insert_wf : ∀ [Zoom], ∀shape A S, ∀ {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
    {f : A → KC} {g : X → A} {w : X → KC},
    LiftsOn f (tile A) → LiftsOn g μ.set → Set.MapsTo g μ.set (tile A) → LiftsOn w μ.set →
    (∫ᶻ x, w x * f (g x) ∂μ) ≠ 0 →
    ∃ ξ, WF f ξ ∧ (∫ᶻ x, w x * KC.phase (pairZ ξ (g x)) ∂μ) ≠ 0

  of_integralZ : ∀ [Zoom], ∀shape A S, ∀ {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
    {f : X → A → KC} {ξ},
    WF (fun x => ∫ᶻ y, f y x ∂μ) ξ → LiftsOn (Function.uncurry f) (μ.set ×ˢ tile A) →
    ∃ y ∈ μ.set, WF (f y) ξ

  of_mul : ∀ [Zoom], ∀shape A S, ∀ {f g : A → KC} {ξ},
    WF (fun x => f x * g x) ξ → LiftsOn f (tile A) → LiftsOn g (tile A) →
    ∃ α β, WF f α ∧ WF g β ∧ α + β = ξ

  of_comp : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {f : B → KC} {g : A → B} {ξ},
    WF (fun x => f (g x)) ξ → LiftsOn f (tile B) → LiftsOn g (tile A) →
    Set.MapsTo g (tile A) (tile B) →
    ∃ η, WF f η ∧ WF (fun x => KC.phase (pairZ η (g x))) ξ

  -- Slicing

  fst : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {f : A × B → KC} {ξ},
    WF f ξ → LiftsOn f (tile (A × B)) → ∃ y ∈ tile B, WF (fun x => f (x, y)) ξ.1

  snd : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {f : A × B → KC} {ξ},
    WF f ξ → LiftsOn f (tile (A × B)) → ∃ x ∈ tile A, WF (fun y => f (x, y)) ξ.2

  of_fst : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {f : A × B → KC} {y} {ξ},
    WF (fun x => f (x, y)) ξ → LiftsOn f (tile (A × B)) → y ∈ tile B → ∃ η, WF f (ξ, η)

  of_snd : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {f : A × B → KC} {x} {η},
    WF (fun y => f (x, y)) η → LiftsOn f (tile (A × B)) → x ∈ tile A → ∃ ξ, WF f (ξ, η)

  of_eval : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {f : A × B → KC} {g : A → B} {ξ},
    WF (fun x => f (x, g x)) ξ → LiftsOn f (tile (A × B)) →
    (∀ x ∈ tile A, Hol (fun y => f (x, y)) (tile B)) →
    Quiet g → Set.MapsTo g (tile A) (tile B) →
    ∃ y ∈ tile B, WF (fun x => f (x, y)) ξ

  of_volumeZ : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {f : A × B → KC} {ξ} {s : Set B},
    WF (fun x => ∫ᶻ y, f (x, y)) ξ → LiftsOn f (tile (A × B)) →
    CompactZ s → s ⊆ tile B → (∀ x ∈ tile A, ∀ y, f (x, y) ≠ 0 → y ∈ s) →
    WF f (ξ, 0)

  -- Phase localization

  of_phase : ∀ [Zoom], ∀shape A S, ∀ {φ : A → K} {ξ} (L : A →ₗ[K] K) {p : ℝ},
    WF (fun x => KC.phase (φ x)) ξ → Quiet φ →
    (∀ x ∈ tile A, Price p (φ x - φ 0 - L x)) →
    ∀ x ∈ tile A, Price (min 0 p) (pairZ ξ x - L x)

  -- Pullbacks, nearly affine case

  of_near_id : ∀ [Zoom], ∀shape A S, ∀ {f : A → KC} {g : A → A} {ξ} {p : ℝ},
    WF (fun x => f (g x)) ξ → LiftsOn f (tile A) →
    Quiet g → g 0 ∈ tile A →
    (∀ x ∈ tile A, Price p (g x - g 0 - x)) → 0 < p → Price (-p) ξ →
    WF f ξ

  of_affine : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {f : B → KC} {L : A →ₗ[K] B} {y ξ},
    WF (fun x => f (y + L x)) ξ → LiftsOn f (tile B) →
    Set.MapsTo L (tile A) (tile B) → y ∈ tile B →
    ∃ η, WF f η ∧ ∀ x ∈ tile A, Price 0 (pairZ ξ x - pairZ η (L x))

  of_translate : ∀ [Zoom], ∀shape A S, ∀ {f : A → KC} {x ξ},
    WF (fun y => f (x + y)) ξ → LiftsOn f (tile A) → x ∈ tile A → WF f ξ

  zoom_in : ∀ [Zoom], ∀shape A S, ∀ {f : A → KC} {ξ} {c : K},
    WF f ξ → LiftsOn f (tile A) → Price 0 c →
    ∃ x ∈ tile A, WF (fun y => f (x + c • y)) (c • ξ)

  -- Room

  quiet : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {p} {g : A → B}, Room p g → Quiet g

  lip : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {p} {g : A → B}, Room p g →
    ∀ {q x y}, x ∈ disc (-p) 0 → y ∈ disc (-p) 0 →
    Price q (x - y) → Price q (g x - g y)

  price_dif : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {p} {g : A → B}, Room p g →
    ∀ {q x v}, x ∈ disc (-p) 0 → Price q v → Price q (difZ g x v)

  remainder : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {p} {g : A → B}, Room p g →
    ∀ {q x y}, x ∈ disc (-p) 0 → y ∈ disc (-p) 0 →
    Price q (y - x) → Price (p + 2 * q) (g y - g x - difZ g x (y - x))

  maps_tile : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {p} {g : A → B}, Room p g →
    g 0 ∈ tile B → Set.MapsTo g (tile A) (tile B)

  /-- WF in a pullback; above the band we can still track frequency
  modulo an error of strictly better price. -/
  of_room : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {p} {f : B → KC} {g : A → B} {ξ},
    WF (fun x => f (g x)) ξ → LiftsOn f (tile B) →
    Room p g → g 0 ∈ tile B →
    ∃ η, WF f η ∧ ∀ q, Price q η →
      ∀ x ∈ tile A, ∀ v ∈ tile A,
      Price (min 0 (p + q)) (pairZ ξ v - pairZ η (difZ g x v))

  /-- Pullback in the band for isomorphisms; exact relation. -/
  of_iso : ∀ [Zoom], ∀shape A S, ∀shape B T, ∀ {p} {f : B → KC} {g : A → B} {ξ x} {h : B → A},
    WF (fun x => f (g x)) ξ → LiftsOn f (tile B) →
    Room p g → g 0 ∈ tile B → Room p h →
    Set.LeftInvOn h g (tile A) → Set.LeftInvOn g h (tile B) →
    Price (-p) ξ → x ∈ tile A →
    ∃ η, WF f η ∧ Price (-p) η ∧ ∀ v, pairZ ξ v = pairZ η (difZ g x v)

namespace Test
export LocalTheory (lifts_mul mul_quiet mul_prod)
end Test

namespace WF
export LocalTheory (saturate of_quiet_mul of_approx of_arc_difZ of_difZ of_integralZ
  of_mul of_comp fst snd of_fst of_snd of_eval of_volumeZ of_phase of_near_id
  of_affine of_translate zoom_in of_room of_iso)
end WF

namespace Room
export LocalTheory (quiet lip price_dif remainder maps_tile)
end Room

export LocalTheory (exists_plateau lifts_cut exists_wf wf_conj_iff arc_iff_wf hol_iff_wf
  hol_tile_iff_wf insert_wf)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
