module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisShade

/-!
# Putting the ruling oscillator into operation

See `Button`: combining ruling operations with the aperture geometry.
Here we give theorems to run this, both for one oscillator and when
building a multiplier from them. For the multiplier it's important to
have liftability across a parameter (frequency lattice). Thus we will
work in general with families of buttons.

API contract: `ButtonTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Stave DSL Raw

namespace Stave

variable [Zoom] {X R : Type} [Reps X R]

/-- Liftability for playing the ruling oscillator, or using the wing
sum for other purposes, across parameters. -/
structure Tonic (S : Set X) (s : X → Stave K) : Prop where
  pick (e j) : LiftsOn
    (fun v : X × K × K4 => ((s v.1).wing e).pick e v.2.1 j v.2.2)
    (Prod.fst ⁻¹' S)
  pad (e) : LiftsOn
    (fun v : X × K4 => ((s v.1).wing e).chart.pad v.2)
    (Prod.fst ⁻¹' S)
  share (e j) : LiftsOn
    (fun v : X × K4 => ((s v.1).wing e).chart.share j v.2)
    (Prod.fst ⁻¹' S)
  taper (e) : LiftsOn
    (fun v : X × K × Coord K => (s v.1).taper e v.2.1 v.2.2)
    (Prod.fst ⁻¹' S)
  hit (e) : LiftsOn
    (fun v : X × K × Coord K => ((s v.1).wing e).hit v.2.1 v.2.2)
    (Prod.fst ⁻¹' S)
  aff (e) : LiftsOn
    (fun v : X × Coord K => ((s v.1).wing e).warp.aff v.2)
    (Prod.fst ⁻¹' S)
  hinge (e) : LiftsOn
    (fun v : X × Coord K => ((s v.1).wing e).hinge v.2)
    (Prod.fst ⁻¹' S)
  tick (e) : LiftsOn
    (fun v : X × Coord K => ((s v.1).wing e).tick v.2.1 v.2.2)
    (Prod.fst ⁻¹' S)

end Stave

namespace Axis

namespace Button

variable [Zoom] {X R : Type} [Reps X R]

structure Ready (S : Set X) (b : X → Button) : Prop where
  tonic : Tonic S (fun x => (b x).stave)
  clk : LiftsOn (fun x => (b x).clk) S
  pulse : PulseLiftsOn S b

/-- Snapshot requirements besides readiness. -/
def CanPlay (b : Button) : Prop :=
  b.Linear ∧ ∃ r g, b.stave.Rich r g ∧ b.stave.Split r

end Button

open Button

local macro "∀domain " X:ident ppSpace S:ident ", " e:term : term =>
  `(∀ [Zoom] {$X : Type} {R} [Reps $X R] {$S : Set $X}, $e)

class ButtonTheory : Prop where
  -- Geometry and branch evaluation.
  tonic_fixed : ∀domain X S, ∀ {r g s₀}, Rich r g s₀ →
    ∀ {s}, (∀ x ∈ S, s x = s₀) → Tonic S s
  tonic_family : ∀domain X S, ∀ {ρ : Type} [Finite ρ]
    {r g} {t : (ρ → K) → Stave K}, Quality r g t →
    ∀ {f}, LiftsOn f S → ∀ {s}, (∀ x ∈ S, s x = t (f x)) → Tonic S s
  lifts_sound : ∀domain X S, ∀ {s}, Tonic S s →
    ∀ {clk}, LiftsOn clk S →
    ∀ {B Y : Type} [Reps B Y] [AddCommGroup B] [Module KC B]
      [AddCommGroup Y] [SMul ℂ Y] [RepsGroup B Y] [RepsSMul KC ℂ B Y]
      {u : X → Bool → K → Coord K → B},
    (∀ e, LiftsOn (fun v : X × K × Coord K => u v.1 e v.2.1 v.2.2)
      (Prod.fst ⁻¹' S)) →
    LiftsOn (fun v : X × K4 => (s v.1).sound (clk v.1) (u v.1) v.2) (Prod.fst ⁻¹' S)

  -- Operating buttons.
  lifts_op : ∀domain X S, ∀ {b}, Ready S b →
    ∀ {f : X → MF}, LiftsOn (Function.uncurry f) (Prod.fst ⁻¹' S) →
    ∀ o, LiftsOn (fun v : X × K4 => (b v.1).op o (f v.1) v.2) (Prod.fst ⁻¹' S)
  law : ∀domain X S, ∀ {b}, Ready S b → ∀ x ∈ S, (b x).CanPlay → (b x).Law

namespace Button.Ready

export ButtonTheory (lifts_op law)

variable [Zoom] [ButtonTheory]

theorem works {i : Type} [Finite i] {b : Clock i → Button}
    (h : Ready (Clock.lattice i) b) (hc : ∀ k, CartInt k → (b k).CanPlay) : Works b where
  law k hk := h.law k hk (hc k hk)
  C := ⟨fun k hk => (h.law k hk (hc k hk)).linear .C, fun hf => h.lifts_op hf .C⟩
  T := ⟨fun k hk => (h.law k hk (hc k hk)).linear .T, fun hf => h.lifts_op hf .T⟩

end Button.Ready

end Axis

namespace Stave.Rich
export Axis.ButtonTheory (tonic_fixed)
end Stave.Rich

namespace Stave.Quality
export Axis.ButtonTheory (tonic_family)
end Stave.Quality

namespace Stave.Tonic
export Axis.ButtonTheory (lifts_sound)
end Stave.Tonic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
