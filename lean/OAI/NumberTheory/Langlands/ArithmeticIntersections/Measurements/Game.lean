module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI

/-!
# Patterns for activated and box prices

See `Game.Play` for the pattern grammar. Price laws in `PricingAPI` (`Pricing`).
Motivation: `measurements:W:act`, `measurements:W:box`.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory NumberField
open scoped RealInnerProductSpace

/-- Parameters for pattern pricing.

* joint records: alphabet `X`; spectator records: letter `side` in alphabet `D`.
* tests of the reading `r`.
* shell `slab u a (M*a)`.
-/
structure Game (p : ℕ) [Fact p.Prime] (X D : Type) where
  u : Plane
  a : ℝ
  M : ℝ
  side : X → D
  r : Reading p X

namespace Game

variable {p : ℕ} [Fact p.Prime] {X D : Type}
variable (G : Game p X D)

def shell := slab G.u G.a (G.M * G.a)

def μ := (Λ Plane).restrict G.shell

/-- Weight of spectator channel. -/
def dwt : ℝ := Real.log (Nat.card D) / Real.log G.M

/-- Weight of base channel. (Remaining weight `r.weight` goes to reading channel.) -/
def wt : ℝ := Real.log (Nat.card X) / Real.log G.M - G.dwt - G.r.weight

/-- Standalone formula on three supports g (joint), j (reading), d (spectator). -/
def bill (g j d : Plane → ℝ) :=
  ∫ q, G.wt * g q + G.r.weight * j q + G.dwt * d q ∂G.μ

variable [Finite X]

/-- Valid pricing regimes: activated, rectangular integral box, records alone.
The last two have no spectator (use a singleton type). -/
inductive Regime : Prop
 | active {B I : Type} [Finite B] [Finite I] (e : X ≃ (B × D) × I)
     (hside : ∀ i, G.side i = (e i).1.2) (hM : G.M = Nat.card I)
     (y : X → unitBall (Cp p))
     (hsep : ∀ i j, (e i).1 = (e j).1 → i ≠ j → ‖(y i : Cp p) - y j‖ = 1)
     (hr : G.r = .physical y)
 | box [Subsingleton D] (hM : G.M = p)
     {K : Type} [Field K] [NumberField K] (σ : K →+* Cp p)
     {ι : Type} [Finite ι] (e : Module.Basis ι ℤ (𝓞 K))
     (m : ℕ) (L : ι → ℕ) (hp : ∀ j, p^m ∣ L j)
     (y : X → 𝓞 K)
     (hbox : ∀ j, ∃ c : ℤ, ∀ i, e.repr (y i) j ∈ Set.Ico c (c + L j))
     (hinj : Function.Injective y)
     (hcard : Nat.card X = ∏ᶠ j, L j)
     (hr : G.r = .arith σ m y)
 | heat [Subsingleton D] (hr : G.r = .digit 0 0)

structure Valid : Prop where
  hu : G.u ≠ 0
  ha : 0 < G.a
  hM : 1 < G.M
  regime : G.Regime

variable [Finite D] [VerticalSystem] {N : Type} [Nontrivial N]
variable (c : LocalScene p N) (ap : Apt N)

/-- Pattern grammar. `G.Play c ap s g j d` says `s` is obtained as a pattern with
supports `g` (joint records), `j` (tests and joint records), `d` (spectator, using
also joint records). Start at a vertical record. Tests should be covered by records
off shell, and have integrable positive targets on shell.

Supports are actual pointwise maxima everywhere; pricing uses them a.e. on-shell.
For tests we ask the record be present and included in the support.
-/
inductive Play : State c.D.data X → (Plane → ℝ) → (Plane → ℝ) → (Plane → ℝ) → Prop
 | center (t : ℝ) :
    Play (c.D.record (0,t) id) (fun q => t*q.im) (fun q => t*q.im) (fun q => t*q.im)
 | record {s g j d} (h : Play s g j d) (v : Plane) :
    Play (s ⊔ c.D.record (ap.site v) id)
      (g ⊔ fun q => ⟪v,q⟫) (j ⊔ fun q => ⟪v,q⟫) (d ⊔ fun q => ⟪v,q⟫)
 | spectator {s g j d} (h : Play s g j d) (v : Plane) :
    Play (s ⊔ c.D.record (ap.site v) G.side) g j (d ⊔ fun q => ⟪v,q⟫)
 | test {s g j d} (h : Play s g j d) (t : ℝ)
    (hc : c.D.record (0,t) id ≤ s) (ht : ∀ q : Plane, t*q.im ≤ g q)
    {f} (hf : IsDepth f) (hi : Integrable (fun q => (f q)⁺) G.μ)
    (hoff : ∀ᵐ q ∂Λ Plane, q ∉ G.shell → f q + t*q.im ≤ g q) :
    Play (s ⊔ c.test ap t G.r f) g (j ⊔ fun q => f q + t*q.im) d
 | sup {s g j d} (h : Play s g j d) {s' g' j' d'} (h' : Play s' g' j' d') :
    Play (s ⊔ s') (g ⊔ g') (j ⊔ j') (d ⊔ d')

theorem center (t : ℝ) :
    G.Play c ap (c.D.record (0,t) id)
      (fun q => t*q.im) (fun q => t*q.im) (fun q => t*q.im) := .center t

variable {G c ap} in
theorem Play.congr {s g j d} (h : G.Play c ap s g j d) {g' j' d' : Plane → ℝ}
    (hg : ∀ q, g q = g' q) (hj : ∀ q, j q = j' q) (hd : ∀ q, d q = d' q) :
    G.Play c ap s g' j' d' := by
  rwa [← funext hg, ← funext hj, ← funext hd]

end Game
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
