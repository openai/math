module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveEchoBoxChange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationProduct

/-!
# Localizing to one patch

For the propagation argument of ADS qecho: local cutoffs
on the doubled cylinder. Includes integration in lens coordinates,
and an existence theorem for patch cutoffs ("windows") replacing a global
partition of unity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Rays Wave

section

variable [Zoom]

/-- Spacetime volume (positive, no orientation). -/
abbrev kVol : MeasureZ KESU := volumeZ.prod kArea3

theorem kVol_set : kVol.set = Set.univ := Set.univ_prod_univ

/-- A patch cutoff. -/
structure Window (L : K → K) (p : ℝ) (x : KESU) (φ : KESU → KC) : Prop where
  lifts : Lifts φ
  hol : Hol φ (patchSet L p x)
  packed : PackedZ φ (patchSet L p x)

variable {L : K → K} {p : ℝ} {x y : KESU} {φ : KESU → KC}

theorem Window.adj (h : Window L p x φ) (hy : φ y ≠ 0) : Adj L p x y :=
  h.packed.mem hy

theorem Window.recenter (h : Window L p x φ) (hL : Width L) (hp : 0 < p)
    (hy : Adj L p x y) : Window L p y φ where
  lifts := h.lifts
  hol := by rw [patch_eq hL hp hy]; exact h.hol
  packed := by rw [patch_eq hL hp hy]; exact h.packed

end

local macro "∀lens " L:ident p:ident x:ident F:ident B:ident ", " e:term : term =>
  `(∀ [Zoom] {$L $p $x $F $B}, Lens $L $p $x $F $B → $e)

local macro "∀measure " X:ident R:ident μ:ident ", " e:term : term =>
  `(∀ {$X $R : Type} [Reps $X $R] {$μ : MeasureZ $X} [MeasureZ.Local $μ], $e)

class WindowTheory : Prop where
  /-- After windowing, one can integrate in lens coordinates using a test. -/
  as_test : ∀lens L p x F B, ∀ {φ}, Window L p x φ →
    ∃ ψ, Test ψ ∧ ∀ {f : KESU → KC}, LiftsOn f (patchSet L p x) →
      ∫ᶻ y, φ y * f y ∂kVol = ∫ᶻ u, ψ u * f (F u)

  /-- For a kernel operator, localize the input and suppose an output
  frequency is seen. Find a partner frequency on input; the kernel
  sees the pair of output and minus input frequencies. -/
  partner : ∀lens L p x F B, ∀ {φ} {b : KESU → KC} {k : Patch → KESU → KC} {ξ},
    Window L p x φ →
    LiftsOn b (patchSet L p x) →
    LiftsOn (Function.uncurry k) (tile Patch ×ˢ patchSet L p x) →
    WF (fun u => ∫ᶻ y, φ y * b y * k u y ∂kVol) ξ →
    ∃ η, WF (b ∘ F) η ∧ WF (fun z => k z.1 (F z.2)) (ξ, -η)

  /-- Insert a window in a nonzero integral. -/
  localize : ∀ [Request] [Design] [Block] {s : Strip} {k p : ℝ},
    s.OK k → 0 < p →
    ∀measure X R μ, ∀ {g : X → KESU} {w : X → KC},
    LiftsOn g μ.set → IntegrableZ w μ → integralZ μ w ≠ 0 →
    ∃ x φ, Window s.L p x φ ∧ (∫ᶻ z, w z * φ (g z) ∂μ) ≠ 0

export WindowTheory (localize)

namespace Lens

export WindowTheory (as_test partner)

end Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
