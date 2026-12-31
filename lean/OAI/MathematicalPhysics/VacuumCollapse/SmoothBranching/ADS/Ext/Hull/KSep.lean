module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs

/-!
# Separation and expansion tools for hull arguments

These are useful ways to show membership in a closed linear class. We can
write smooth shapes in terms of exponentials **at just the natural
bandwidth**, make dyadic decompositions, Taylor expand, etc., without
conditioning losses. See e.g. the kernel splitting and refactorization
arguments of bchirp.

We take the perspective of the **synthesis** step: if you have
all the pieces in your class then you also have the whole thing.
For example, `separate` means that given a smooth shape `χ (u x)` at
bandwidth w, we can reduce to considering exponentials in `u x` with
frequencies of price −w; in particular this allows separating variables.

`b x` are parameter and profile variable as in `K.Hull`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull

set_option autoImplicit false
public section
noncomputable section

open ZoomCalc

section
variable [Zoom]

/-- A shape to test on an annular piece. Positive side. -/
structure Ringlet (χ : K → KC) : Prop where
  uniform : UniformZ 0 χ
  support {t} : χ t ≠ 0 → t ∈ Set.Icc (1/2) 1

/-- Smooth disk with plateau through radius 1/2, tapering through 1. -/
@[expose] def disk (t : K) : KC :=
  (K.smoothTransition (2-2*t) * K.smoothTransition (2+2*t) : K)

end

section

-- Abbreviations only for the following contract.

local macro "∀ᶜ " x:ident r:ident ", " t:term : term =>
  `(∀ {$x $r : Type} [AddCommGroup $x] [Module K $x] [Prices $x] [Arcs $x] [Cart $x]
      [Reps $x $r] [AddCommGroup $r] [Module ℝ $r] [RepsCart $x $r], $t)
local macro "∀ˢ " p:ident b:ident x:ident ", " t:term : term =>
  `(∀ [Zoom] {$b : Type}, ∀ᶜ $x Raw, ∀ {$p : ($b → $x → KC) → Prop}, Stable $p → $t)

class SepTheory : Prop where
  /-- Close under volume integration with locally bounded support. -/
  volume : ∀ˢ P β X, ∀ᶜ Y S, ∀ {F : β → X → Y → KC},
    (∀ b, Lifts (Function.uncurry (F b))) →
    (∀ b p, ∃ q, ∀ x, Price p x → ∀ y, F b x y ≠ 0 → Price q y) →
    (∀ y, P (fun b x => F b x y)) → P (fun b x => ∫ᶻ y, F b x y)

  /-- Close under lattice summation with locally bounded support. -/
  lattice : ∀ˢ P β X, ∀ᶜ Y S, ∀ {F : β → X → Y → KC},
    (∀ b, LiftsOn (Function.uncurry (F b)) {z | CartInt z.2}) →
    (∀ b p, ∃ q, ∀ x, Price p x → ∀ y, CartInt y → F b x y ≠ 0 → Price q y) →
    (∀ y, CartInt y → P (fun b x => F b x y)) → P (fun b x => ∫ᶻ y, F b x y ∂gridZ)

  /-- Separation: a smooth shape can be tested by exponentials.
  The optional prefactor `f` can be taken as `1` if not needed. -/
  separate : ∀ˢ P β X, ∀ᶜ Y S,
    ∀ {f : β → X → KC} {u : β → X → Y} {w : ℝ} {χ : Y → KC},
    (∀ b, Lifts (u b)) → UniformZ w χ →
    (∀ ξ, Price (-w) ξ → P (fun b x => f b x * KC.phase (pairZ ξ (u b x)))) →
    P (fun b x => f b x * χ (u b x))

  /-- If, on support, the input variable lives at unit scale, we only
  need smoothness there. -/
  separate_unit : ∀ˢ P β X, ∀ᶜ Y S,
    ∀ {f : β → X → KC} {u : β → X → Y} {w : ℝ} {χ : Y → KC},
    (∀ b, Lifts (u b)) → (∀ b x, f b x ≠ 0 → Price 0 (u b x)) →
    0 ≤ w → Lifts χ → (∀ y, Price 0 y → Hol χ (disc w y)) →
    (∀ ξ, Price (-w) ξ → P (fun b x => f b x * KC.phase (pairZ ξ (u b x)))) →
    P (fun b x => f b x * χ (u b x))

  /-- Separation: periodic variant needs lattice frequencies only. -/
  separate_periodic : ∀ˢ P β X, ∀ᶜ Y S,
    ∀ {f : β → X → KC} {u : β → X → Y} {w : ℝ} {χ : Y → KC},
    (∀ b, Lifts (u b)) → UniformZ w χ → PeriodicZ χ →
    (∀ k, CartInt k → Price (-w) k → P (fun b x => f b x * waveZ k (u b x))) →
    P (fun b x => f b x * χ (u b x))

  uniform_disk : ∀ [Zoom], UniformZ 0 disk

  /-- If we have all annular pieces down to some scale, we have the profile
  with a small disk removed. -/
  dyad_disk : ∀ˢ P β X, ∀ {f : β → X → KC} {g : β → X → K} {d : K},
    Good f → (∀ b, Lifts (g b)) → 0 < d →
    (∀ e, d ≤ |e| → ∀ χ, Ringlet χ → P (fun b x => f b x * χ (g b x / e))) →
    P (fun b x => f b x * (1 - disk (g b x / d)))

  /-- Full dyadic decomposition if the splitting variable
  is nonzero on support. -/
  dyad : ∀ˢ P β X, ∀ {f : β → X → KC} {g : β → X → K},
    Good f → (∀ b, Lifts (g b)) → (∀ b x, f b x ≠ 0 → g b x ≠ 0) →
    (∀ e, e ≠ 0 → ∀ χ, Ringlet χ → P (fun b x => f b x * χ (g b x / e))) →
    P f

  /-- Dyadic decomposition of a line integral; the signed splitting
  variable is `y - z`, where `z` is the center. Support as for `volume`. -/
  dyad_line : ∀ˢ P β X, ∀ {F : β → X → K → KC} {z : β → X → K},
    (∀ b, Lifts (Function.uncurry (F b))) →
    (∀ b p, ∃ q, ∀ x, Price p x → ∀ y, F b x y ≠ 0 → Price q y) →
    (∀ b, Lifts (z b)) →
    (∀ e, e ≠ 0 → ∀ χ, Ringlet χ →
      P (fun b x => ∫ᶻ y, F b x y * χ ((y-z b x)/e))) →
    P (fun b x => ∫ᶻ y, F b x y)

  /-- Dyadic decomposition of a half-line integral. This time assume an
  upper bound for the support. -/
  dyad_plus : ∀ˢ P β X, ∀ {F : β → X → K → KC} {r : K},
    (∀ b, Lifts (Function.uncurry (F b))) → 0 ≤ r →
    (∀ b x y, F b x y ≠ 0 → y ≤ r) →
    (∀ e, 0 < e → ∀ χ, Ringlet χ → P (fun b x => ∫ᶻ y, F b x y * χ (y/e))) →
    P (fun b x => ∫ᶻ y in 0..r, F b x y)

  /-- Membership can be tested via Taylor data.
  (`h < 0` puts 1 safely within the disk.) -/
  taylor : ∀ˢ P β X, ∀ {F : β → X → K → KC} {h : ℝ},
    h < 0 → (∀ b, Lifts (Function.uncurry (F b))) →
    (∀ b x, Hol (F b x) (disc h 0)) →
    (∀ n, P (fun b x => iterZ n (F b x) 0 (fun _ => 1))) →
    P (fun b x => F b x 1)

  /-- A converse: membership for nearby values gives the derivatives. -/
  taylor_coeff : ∀ˢ P β X, ∀ {F : β → X → K → KC} {h : ℝ},
    (∀ b, Lifts (Function.uncurry (F b))) →
    (∀ b x, Hol (F b x) (disc h 0)) →
    (∀ y ∈ disc h 0, P (fun b x => F b x y)) →
    ∀ n, P (fun b x => iterZ n (F b x) 0 (fun _ => 1))

  /-- Evaluation at a small displacement. Only movement on the
  indicated line has a radius requirement. -/
  taylor_shift : ∀ˢ P β X, ∀ᶜ Y S,
    ∀ {F : β → X → Y → KC} {u v : β → X → Y} {h : ℝ},
    h < 0 →
    (∀ b x, HolAt (F b x) (u b x)) →
    (∀ b, Lifts (fun p : X × K => F b p.1 (u b p.1 + p.2 • v b p.1))) →
    (∀ b x, Hol (fun t : K => F b x (u b x + t • v b x)) (disc h 0)) →
    (∀ n (j : Fin n → Cart.Index Y), P (fun b x =>
      iterZ n (F b x) (u b x) (fun i => Cart.unit (j i)) *
        ∏ i, (Cart.coord (v b x) (j i) : KC))) →
    P (fun b x => F b x (u b x + v b x))

end

namespace Stable
export SepTheory (volume lattice separate separate_unit separate_periodic
  dyad_disk dyad dyad_line dyad_plus taylor taylor_coeff taylor_shift)
end Stable

export SepTheory (uniform_disk)

variable [Zoom]

theorem disk_one {t : K} (h : |t| ≤ 1 / 2) : disk t = 1 := by
  obtain ⟨h,k⟩ := abs_le.mp h
  have e : 1 ≤ 2-2*t := by linarith only [k]
  have g : 1 ≤ 2+2*t := by linarith only [h]
  simp only [disk, K.smoothTransition.one_of_one_le e,
    K.smoothTransition.one_of_one_le g, mul_one, KC.ofK_one]

theorem disk_zero {t : K} (h : 1 ≤ |t|) : disk t = 0 := by
  rcases le_abs.mp h with h | h
  · have e : 2-2*t ≤ 0 := by linarith only [h]
    simp only [disk, K.smoothTransition.zero_of_nonpos e, zero_mul, KC.ofK_zero]
  · have e : 2+2*t ≤ 0 := by linarith only [h]
    simp only [disk, K.smoothTransition.zero_of_nonpos e, mul_zero, KC.ofK_zero]

section
variable [SepTheory]
variable {β X R Y S : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y S] [AddCommGroup S] [Module ℝ S] [RepsCart Y S]
  {P : (β → X → KC) → Prop}
  {u : β → X → Y} {w : ℝ} {χ : Y → KC}

theorem Stable.separate_one (s : Stable P) (hu : ∀ b, Lifts (u b)) (hc : UniformZ w χ)
    (h : ∀ ξ, Price (-w) ξ → P (fun b x => KC.phase (pairZ ξ (u b x)))) :
    P (fun b x => χ (u b x)) := by
  simpa only [one_mul] using s.separate (f := fun _ _ => 1) hu hc
    (by simpa only [one_mul] using h)

theorem Stable.separate_unit_one (s : Stable P) (hu : ∀ b, Lifts (u b))
    (hp : ∀ b x, Price 0 (u b x)) (hw : 0 ≤ w)
    (hl : Lifts χ) (hc : ∀ y, Price 0 y → Hol χ (disc w y))
    (h : ∀ ξ, Price (-w) ξ → P (fun b x => KC.phase (pairZ ξ (u b x)))) :
    P (fun b x => χ (u b x)) := by
  simpa only [one_mul] using s.separate_unit (f := fun _ _ => 1) hu
    (fun b x _ => hp b x) hw hl hc (by simpa only [one_mul] using h)

theorem Stable.separate_periodic_one (s : Stable P) (hu : ∀ b, Lifts (u b))
    (hc : UniformZ w χ) (hp : PeriodicZ χ)
    (h : ∀ k, CartInt k → Price (-w) k → P (fun b x => waveZ k (u b x))) :
    P (fun b x => χ (u b x)) := by
  simpa only [one_mul] using s.separate_periodic (f := fun _ _ => 1) hu hc hp
    (by simpa only [one_mul] using h)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull
