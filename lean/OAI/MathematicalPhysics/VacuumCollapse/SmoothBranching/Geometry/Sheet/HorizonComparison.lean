module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.HorizonSheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# API for persistence of sheets

All NSA inputs are *absolute*: at every internal time
center there is an ordinary periodic model. After translation about that center one sees
weak convergence on bounded windows. This includes very long cycles, without complexity
bounds on the cycle. The only internal "locator" input needed is an approximate sheet
on each time slice (`Locates`), so the models know about one another.

* `TransferAPI`: given this comparison with valid model sheets, obtain a valid perturbed
  sheet (`Continued`). Strict bunching case and pin case. In the latter an already known
  ray marking the pin is used. Both also give an attraction `Wedge`.
* `DynamicsAPI`: persistence of north–south.
* `QuotientAPI` (upstream): contact estimates yield normal estimates; applies already
  to a single periodic sheet.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
noncomputable section

open Bichar Ultra
open Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-- Transfer decay from the contact multiplier to the normal cocycle. -/
class QuotientAPI : Prop where
  decay_normal {g : Met} {h : Sheet} {P σ : ℝ} {f : Score} :
    h.Valid g → h.Periodic g P → |σ| = 1 →
    h.Factor g f → ShortBound f →
    Decay σ (h.m g * f) → Decay σ (h.m g * h.a g * f) →
    Decay σ ((fun s x t => ‖h.normal g s x t‖) * f)

export QuotientAPI (decay_normal)

/-- Graph in corrected coordinates. Normalize after dressing. -/
def corrected (h : Sheet) (c : Corr) : Sheet :=
  ⟨fun v => (h.r v.1 v.2, (normed (c.dress v.1 (h.phase v.1 v.2))).2)⟩

/-- Error from graph in corrected coordinates, measured vertically, normalizing
momentum. -/
def drift (h : Sheet) (c : Corr) (s : ℝ) (e : Phase) : ℝ :=
  ‖(h.corrected c).defect s (normed (c.dress s e))‖

abbrev Weight := ℝ → V 3 → ℝ

def pinWeight (x : ℝ → V 3) : Weight := fun s y => dist y (x s)

/-- In a narrow wedge, weighted error contracts.
We express this without dividing by w (which may vanish at a pin). -/
structure Wedge (g : Met) (c : Corr) (h : Sheet) (σ : ℝ)
    (w : Weight) (T ε : ℝ) : Prop where
  /-- Contraction for every sufficiently long block. -/
  contracts {s : ℝ} {e : Phase} {d : ℝ} : d ∈ Icc 0 ε →
    h.drift c s e ≤ d * w s (angle e.1) →
    ∀ t, T ≤ σ * (t-s) →
      h.drift c t (pRay g s e t) ≤ d / 2 * w t (angle (pRay g s e t).1)
  lives {s : ℝ} {e : Phase} :
    h.drift c s e ≤ ε * w s (angle e.1) →
    ∀ t, 0 ≤ σ * (t-s) → Lives g s e t

  /-- Convergence also in ordinary coordinates for a fixed geometry. -/
  attracts {s : ℝ} {e : Phase} :
    h.drift c s e ≤ ε * w s (angle e.1) →
    ∀ δ : ℝ, 0 < δ → ∃ L, ∀ t, L ≤ σ * (t-s) →
      ‖h.defect t (pRay g s e t)‖ ≤ δ
  unique {s : ℝ} {e : Phase} :
    (∀ t, 0 ≤ σ * (s-t) →
      Lives g s e t ∧
      h.drift c t (pRay g s e t) ≤ ε * w t (angle (pRay g s e t).1)) →
    normed e = h.phase s (angle e.1)

/-- A marked orbit need not come with any information on a linearized map at the pin. -/
def Marked (g : Met) (e : ℝ → Phase) : Prop :=
  ∀ s t, Lives g s (e s) t ∧ pRay g s (e s) t = e t

def markDir (e : ℝ → Phase) (s : ℝ) : V 3 := angle (e s).1

/-! ## Comparison -/

/-- Slice locator match, through one spatial derivative. Offsets can vary with index. -/
def Locates (guide : Hy Sheet) (τ : Hy ℝ) (h₀ : Sheet) : Prop :=
  ∀ (s₀ : ℝ) (s : Hy ℝ), Near (𝓝 s₀) s →
  ∀ x : V 3, rad x = 1 →
    TendsCAt 1 uf (fun _ y => guide.state (s+τ, y)) (fun y => h₀.state (s₀, y)) x

/-- Spacetime tracking of a standard sheet. -/
def Tracks (k : ℕ∞ω) (h : Hy Sheet) (τ : Hy ℝ) (h₀ : Sheet) : Prop :=
  TendsCOn k uf (fun _ => (h.shift τ).state) h₀.state {v | rad v.2 = 1}

/-- Tracking for any time-marked quantity. -/
def Follows {E : Type*} [TopologicalSpace E] (q : Hy (ℝ → E)) (τ : Hy ℝ) (q₀ : ℝ → E) : Prop :=
  ∀ (s₀ : ℝ) (s : Hy ℝ), Near (𝓝 s₀) s → Near (𝓝 (q₀ s₀)) (q (s+τ))

def InRegion (h : Sheet) (U : Set (V 4)) : Prop :=
  ∀ s x, rad x = 1 → h.pt s x ∈ U

/-- Underlying comparison with a valid standard sheet in a spacetime region U.
Weak comparison only; the shape of U is irrelevant to persistence. -/
structure Window (g : Hy Met) (c : Hy Corr) (τ : Hy ℝ)
    (g₀ : Met) (h₀ : Sheet) (U : Set (V 4)) : Prop where
  valid : h₀.Valid g₀
  inside : h₀.InRegion U
  weak : Weak uf (fun _ => Bichar.shift τ g) (fun _ => c.shift τ) g₀ U

/-- Window together with assumptions for producing high regularity at each
individual model. Set high := False for weak comparison, True for high comparison
with no correction. -/
structure Model (k : ℕ) (high : Prop) (g : Hy Met) (c : Hy Corr) (guide : Hy Sheet)
    (τ : Hy ℝ) (g₀ : Met) (h₀ : Sheet) (U : Set (V 4)) : Prop
    extends Window g c τ g₀ h₀ U where
  periodic : ∃ P₀, h₀.Periodic g₀ P₀
  locates : Locates guide τ h₀
  regular : ∀ y ∈ U, ∀ᶠ z in uf ×ˢ 𝓝 y,
    letI : UIdx := z.1
    ContDiffAt ℝ (k+3 : ℕ) (Bichar.shift τ g) z.2 ∧
    (c.shift τ).Regular (k+2 : ℕ) z.2
  higher : high →
    TendsCOn (k+3 : ℕ) uf (fun _ => Bichar.shift τ g) g₀ U ∧ Ev (c = Corr.unit)

/-- Periodicity of all inputs. -/
def Repeat (g : Met) (c : Corr) (guide : Sheet) (P : ℝ) : Prop :=
  guide.Periodic g P ∧ c.shift P = c

/-- Output properties independent of the choice between strict and pin case. -/
structure Continued (k : ℕ) (high : Prop)
    (g : Hy Met) (c : Hy Corr) (guide : Hy Sheet) (P : Hy ℝ) (h : Hy Sheet) : Prop where
  valid : Ev (h.Valid g)
  periodic : Ev (h.Periodic g P)
  reg : Ev (h.Reg k)
  /-- Tracking formulated just in terms of locator: per center there is only
  one canonical sheet matching it in the limit. -/
  tracks {τ : Hy ℝ} {h₀ : Sheet} : h₀.Canonical → Locates guide τ h₀ →
    Tracks 1 (h.corrected c) τ h₀
  ordinary {τ : Hy ℝ} {h₀ : Sheet} : h₀.Canonical → Locates guide τ h₀ → Tracks 0 h τ h₀
  higher : high → ∀ {τ : Hy ℝ} {h₀ : Sheet},
    h₀.Canonical → Locates guide τ h₀ → Tracks k h τ h₀

class TransferAPI : Prop where
  /-- Strict case (Ac2.1 and [V] B3.1). -/
  strict {k : ℕ} {σ : ℝ} (high : Prop)
      {g : Hy Met} {c : Hy Corr} {guide : Hy Sheet} {P : Hy ℝ} :
    2 ≤ k → |σ| = 1 → Ev (Repeat g c guide P) →
    (∀ τ : Hy ℝ, ∃ g₀ h₀ U,
      Model k high g c guide τ g₀ h₀ U ∧ h₀.Strict g₀ σ (k+3)) →
    ∃ h : Hy Sheet, Continued k high g c guide P h ∧
      Ev (h.Strict g σ (k+3)) ∧
      ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Ev (Wedge g c h σ 1 T ε)

  /-- With a marked pin (Ac2.1). -/
  pin {k : ℕ} {σ : ℝ} (high : Prop)
      {g : Hy Met} {c : Hy Corr} {guide : Hy Sheet} {P : Hy ℝ}
      {e : Hy (ℝ → Phase)} :
    2 ≤ k → |σ| = 1 → Ev (Repeat g c guide P) →
    Ev (Marked g e ∧ Function.Periodic e P) →
    (∀ τ : Hy ℝ, ∃ g₀ h₀ U q₀,
      Model k high g c guide τ g₀ h₀ U ∧
      h₀.PinRates g₀ σ (k+3) q₀ ∧
      Follows e τ (fun s => h₀.phase s (q₀ s))) →
    ∃ h : Hy Sheet, Continued k high g c guide P h ∧
      Ev (h.PinRates g σ (k+3) (markDir e)) ∧
      Ev (∀ s, h.phase s (markDir e s) = e s) ∧
      ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Ev (Wedge g c h σ (pinWeight (markDir e)) T ε)

/-- Two angular locators agree up to infinitesimals. -/
def AngularClose (q q' : Hy (ℝ → V 3)) : Prop :=
  ∀ s : Hy ℝ, Near (𝓝 (0 : ℝ)) (dist (q s) (q' s))

class DynamicsAPI : Prop where
  /-- North–south transfer. Takes a valid continued sheet and approximate locators
  for marked poles. -/
  north_south {σ : ℝ} {g : Hy Met} (c : Hy Corr)
      {h : Hy Sheet} {P : Hy ℝ}
      {src sink : Hy (ℝ → V 3)} :
    |σ| = 1 →
    Ev (h.Valid g) → Ev (h.Periodic g P) →
    Ev (Function.Periodic src P) → Ev (Function.Periodic sink P) →
    (∀ τ : Hy ℝ, ∃ g₀ h₀ U src₀ sink₀,
      Window g c τ g₀ h₀ U ∧
      Tracks 1 (h.corrected c) τ h₀ ∧
      h₀.NS g₀ σ src₀ sink₀ ∧
      Follows src τ src₀ ∧ Follows sink τ sink₀) →
    ∃ src' sink' : Hy (ℝ → V 3), AngularClose src' src ∧ AngularClose sink' sink ∧
      Ev (Function.Periodic src' P) ∧ Ev (Function.Periodic sink' P) ∧
      Ev (h.NS g σ src' sink')

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
