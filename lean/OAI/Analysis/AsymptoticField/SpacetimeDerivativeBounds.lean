module

public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.Scalar
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OAI.Analysis.AsymptoticField.Ultrametric
public import OAI.Analysis.AsymptoticField.Vector


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol

variable [Scale]

/-! ## Local arcs -/

section

/-- Real diameter of the open standard disk. Not the valuation open unit ball. -/
def slit : Set 𝓡 := {x | ∃ r : ℝ, r < 1 ∧ |x| ≤ fixed r}

/-- The disk of points of modulus with standard part strictly less than one. -/
def disk : Set 𝓒 := {z | cabs z ∈ slit}

/-- Nearly-internal holomorphicity (to be used on open sets). -/
structure Hol (F : 𝓒 → 𝓒) (D : Set 𝓒) : Prop where
  reg : RegularOn F D
  cr : ∀ z ∈ D, dirDerivWithin univ cI F z = cI * dirDerivWithin univ 1 F z

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Like `Hol`, represented in real coordinates. -/
structure HolPair (F : 𝓒 → X × X) (D : Set 𝓒) : Prop where
  reg : RegularOn F D
  cr : ∀ z ∈ D, dirDerivWithin univ cI F z =
    (-(dirDerivWithin univ 1 F z).2, (dirDerivWithin univ 1 F z).1)

/-- Extension for real input to the open standard complex unit disk. -/
structure Arc (f : 𝓡 → X) (F : 𝓒 → X × X) : Prop where
  hol : HolPair F disk
  real : ∀ x ∈ slit, F x = (f x, 0)

/-- Canonical complex extension (if it exists). Only specified on `disk`. -/
def arc (f : 𝓡 → X) : 𝓒 → X × X := Classical.epsilon (Arc f)

/-- Scalar shorthand. Combines `arc` with complex arithmetic. -/
def carc (f : 𝓡 → 𝓒) : 𝓒 → 𝓒 :=
  fun z => (arc f z).1 + cI * (arc f z).2

/-- Same for a real-valued function. -/
def rarc (f : 𝓡 → 𝓡) : 𝓒 → 𝓒 :=
  fun z => (arc f z).1 + cI * (arc f z).2

/-! ## Sheets and Loans -/

/-- An estimate sheet: domain and tested directions. -/
structure Sheet (X : Type) where
  dom : Set X
  dir : X → Set X

def Sheet.restrict (S : Sheet X) (D : Set X) : Sheet X := { S with dom := D }

/-- A tested line. Include constant lines, exclude lines leaving the domain. -/
structure Ray (S : Sheet X) (x v : X) : Prop where
  dir : v ∈ S.dir x ∨ v = 0
  stays : ∀ t ∈ slit, x + t • v ∈ S.dom

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Price for a function on the sheet domain: nearly internal, and extends
along tested lines to a holomorphic function of valuation ≤ `A`. -/
structure LineExtensionBound (S : Sheet X) (f : X → Y) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  ni : NearlyInternalOn f S.dom
  extends' : ∀ ⦃x v⦄, Ray S x v →
    ∃ F, Arc (fun t => f (x + t • v)) F ∧ ∀ z ∈ disk, ‖F z‖ ≤ A

/-- Has some Loan (no specified price). -/
def HasLineExtensionBound (S : Sheet X) (f : X → Y) : Prop := ∃ A, LineExtensionBound S f A

/-- Test only at the origin, width one. -/
def solo : Sheet 𝓡 := ⟨slit, fun t => {v | t = 0 ∧ v = 1}⟩

/-- `Fare f A`: `f` on `slit` extends holomorphically with valuation ≤ `A`. -/
scoped notation "Fare" => LineExtensionBound solo

end

/-- Subsheet (for restricting Loans). -/
structure Sheet.Sub {X : Type} (S T : Sheet X) : Prop where
  dom : S.dom ⊆ T.dom
  dir : ∀ {x}, x ∈ S.dom → S.dir x ⊆ T.dir x

/-- Conditions for full differentiated Loan calculus; not needed for algebra,
gauge properties, integration or convergence. -/
structure Sheet.OK {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (S : Sheet X) : Prop where
  open_dom : IsOpen S.dom
  zero : ∀ {x}, x ∈ S.dom → (0 : X) ∈ S.dir x
  move : ∀ {x v}, x ∈ S.dom → v ∈ S.dir x → ∀ a ∈ slit,
    x + a • v ∈ S.dom ∧ S.dir (x + a • v) = S.dir x
  span : Submodule.span 𝓡 {v | ∀ x ∈ S.dom, v ∈ S.dir x} = ⊤

/-!
## Clocks

A clock tracks time scales as valuation spans, and also precisely which
widths are required within those spans. For instance: the spans may encode
all-order smooth rates, while in addition we request analytic extension
on discs of given widths that realize the full valuation spans.

A clock is local in time: its specification at t holds on an entire
`same` patch around t. The domain is bounded, need not be an interval.
-/

/-- A clock: temporal domain, valuation spans and widths to be tested. See `Clock.OK`. -/
structure Clock where
  dom : Set 𝓡
  span : 𝓡 → ℝ
  width : 𝓡 → Set 𝓡

namespace Clock

def same (c : Clock) (t s : 𝓡) := ‖s - t‖ ≤ c.span t

structure OK (c : Clock) : Prop where
  openRep : OpenRep c.dom
  bounded : ∃ R, ∀ t ∈ c.dom, ‖t‖ ≤ R
  lower : ∃ r > 0, ∀ t ∈ c.dom, r ≤ c.span t
  upper : ∃ R, ∀ t ∈ c.dom, c.span t ≤ R
  small : ∀ {t w}, t ∈ c.dom → ‖w‖ < c.span t → w ∈ c.width t
  norm_le : ∀ {t w}, t ∈ c.dom → w ∈ c.width t → ‖w‖ ≤ c.span t
  down : ∀ {t w v}, t ∈ c.dom → w ∈ c.width t → |v| ≤ |w| → v ∈ c.width t
  mem : ∀ {t s}, t ∈ c.dom → c.same t s → s ∈ c.dom
  span_eq : ∀ {t s}, t ∈ c.dom → c.same t s → c.span s = c.span t
  width_eq : ∀ {t s}, t ∈ c.dom → c.same t s → c.width s = c.width t

/-- Use the same widths on a smaller domain. -/
def restrict (c : Clock) (D : Set 𝓡) : Clock := { c with dom := D }

/-- Transfer to a smaller clock. -/
structure Sub (c d : Clock) : Prop where
  dom : c.dom ⊆ d.dom
  span : ∀ {t}, t ∈ c.dom → c.span t ≤ d.span t
  width : ∀ {t}, t ∈ c.dom → c.width t ⊆ d.width t

variable {c d e : Clock} {t s u w : 𝓡}

namespace OK

theorem pos (h : c.OK) (ht : t ∈ c.dom) : 0 < c.span t :=
  let ⟨_, hr, hr'⟩ := h.lower
  hr.trans_le (hr' _ ht)

theorem zero (h : c.OK) (ht : t ∈ c.dom) : (0 : 𝓡) ∈ c.width t :=
  h.small ht <| norm_zero.trans_lt (h.pos ht)

theorem refl (h : c.OK) (ht : t ∈ c.dom) : c.same t t := by
  rw [same, sub_self, norm_zero]
  exact (h.pos ht).le

theorem symm (h : c.OK) (ht : t ∈ c.dom) (hs : c.same t s) : c.same s t := by
  rw [same, h.span_eq ht hs, norm_sub_rev]
  exact hs

theorem trans (h : c.OK) (ht : t ∈ c.dom) (hs : c.same t s) (hu : c.same s u) :
    c.same t u :=
  um_trans (le_trans hu (h.span_eq ht hs).le) hs

theorem same_iff (h : c.OK) (ht : t ∈ c.dom) (hs : c.same t s) :
    c.same s u ↔ c.same t u :=
  ⟨h.trans ht hs, h.trans (h.mem ht hs) (h.symm ht hs)⟩

theorem same_add (h : c.OK) (ht : t ∈ c.dom) (hw : w ∈ c.width t) : c.same t (t + w) := by
  rw [same, add_sub_cancel_left]
  exact h.norm_le ht hw

theorem add_mem (h : c.OK) (ht : t ∈ c.dom) (hw : w ∈ c.width t) : t + w ∈ c.dom :=
  h.mem ht (h.same_add ht hw)

theorem restrict (h : c.OK) {D : Set 𝓡} (hD : OpenRep D) (hs : D ⊆ c.dom)
    (hm : ∀ {t s}, t ∈ D → c.same t s → s ∈ D) : (c.restrict D).OK where
  openRep := hD
  bounded :=
    let ⟨_, H⟩ := h.bounded
    ⟨_, fun t ht => H t (hs ht)⟩
  lower :=
    let ⟨_, hr, H⟩ := h.lower
    ⟨_, hr, fun t ht => H t (hs ht)⟩
  upper :=
    let ⟨_, H⟩ := h.upper
    ⟨_, fun t ht => H t (hs ht)⟩
  small ht := h.small (hs ht)
  norm_le ht := h.norm_le (hs ht)
  down ht := h.down (hs ht)
  mem := hm
  span_eq ht := h.span_eq (hs ht)
  width_eq ht := h.width_eq (hs ht)

end OK

theorem Sub.same (h : c.Sub d) (ht : t ∈ c.dom) (hs : c.same t s) : d.same t s :=
  le_trans hs (h.span ht)

theorem Sub.refl (c : Clock) : c.Sub c :=
  ⟨.rfl, fun _ => le_rfl, fun _ => .rfl⟩

theorem Sub.trans (h : c.Sub d) (h' : d.Sub e) : c.Sub e where
  dom := h.dom.trans h'.dom
  span ht := (h.span ht).trans (h'.span (h.dom ht))
  width ht := (h.width ht).trans (h'.width (h.dom ht))

theorem restrict_sub {D : Set 𝓡} (h : D ⊆ c.dom) : (c.restrict D).Sub c :=
  ⟨h, fun _ => le_rfl, fun _ => .rfl⟩

end Clock

/-- View a clock as an estimate sheet. -/
def Clock.sheet (c : Clock) : Sheet 𝓡 := ⟨c.dom, c.width⟩

instance : Coe Clock (Sheet 𝓡) := ⟨Clock.sheet⟩

/-- Sheet for one day. Unlike `Clock.restrict`, not expected to yield an
`OK` clock (a valuation closed ball need not be `OpenRep`). -/
def Clock.page (c : Clock) (t : 𝓡) : Sheet 𝓡 :=
  c.sheet.restrict {s | s ∈ c.dom ∧ c.same t s}

/-!
## History bounds

On a clock, a Loan bounds an undifferentiated history.
We will also use bounds including the first derivative
(`PathExtensionBound`) or through the second derivative (`Hist2`).
These derivatives are in the **original** time variable,
not rescaled by clock widths.
-/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

structure PathExtensionBound (c : Clock) (f : 𝓡 → X) (A : ℝ) : Prop where
  val : LineExtensionBound c f A
  dot : LineExtensionBound c (deriv f) A

structure Hist2 (c : Clock) (f : 𝓡 → X) (A : ℝ) : Prop extends PathExtensionBound c f A where
  ddot : LineExtensionBound c (deriv (deriv f)) A

theorem Hist2.pathExtensionBound_dot {c : Clock} {f : 𝓡 → X} {A : ℝ} (h : Hist2 c f A) :
    PathExtensionBound c (deriv f) A := ⟨h.dot, h.ddot⟩

end

/-! ## Spacetime ledgers -/

/-- Spacetime ledger. The cap map normalizes the spatial rates (a direction
`v` is in the cap at `t` if `‖L.cap t v‖ ≤ 1`). -/
structure Ledger (X : Type) where
  clock : Clock
  cap : 𝓡 → X → X
  dom : Set (𝓡 × X)

namespace Ledger

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Pure time and pure (petite) space directions. -/
def sheet (L : Ledger X) : Sheet (𝓡 × X) :=
  ⟨L.dom, fun p => {v | (v.2 = 0 ∧ v.1 ∈ L.clock.width p.1) ∨
    (v.1 = 0 ∧ ‖L.cap p.1 v.2‖ < 1)}⟩

instance : Coe (Ledger X) (Sheet (𝓡 × X)) := ⟨sheet⟩

/-- Same ledger patch. -/
def same (L : Ledger X) (p q : 𝓡 × X) : Prop :=
  L.clock.same p.1 q.1 ∧ ‖L.cap p.1 (q.2 - p.2)‖ < 1

/-- Admissible ledger. Cap maps are linear with uniform two-sided bounds,
and constant within a day. The domain must be a union of patches. -/
structure OK (L : Ledger X) : Prop where
  clock : L.clock.OK
  time : ∀ {p}, p ∈ L.dom → p.1 ∈ L.clock.dom
  mem : ∀ {p q}, p ∈ L.dom → L.same p q → q ∈ L.dom
  cap_eq : ∀ {t s}, t ∈ L.clock.dom → L.clock.same t s → L.cap s = L.cap t
  linear : ∀ {t}, t ∈ L.clock.dom → IsLinearMap 𝓡 (L.cap t)
  upper : ∃ C, ∀ t ∈ L.clock.dom, ∀ v, ‖L.cap t v‖ ≤ C * ‖v‖
  lower : ∃ C, ∀ t ∈ L.clock.dom, ∀ v, ‖v‖ ≤ C * ‖L.cap t v‖

def restrict (L : Ledger X) (D : Set (𝓡 × X)) : Ledger X := { L with dom := D }

/-- Domain restricted to one day. -/
def day (L : Ledger X) (t : 𝓡) : Ledger X :=
  L.restrict {p | p ∈ L.dom ∧ L.clock.same t p.1}

/-- Domain restricted to one patch. -/
def patch (L : Ledger X) (p : 𝓡 × X) : Ledger X :=
  L.restrict {q | q ∈ L.dom ∧ L.same p q}

/-- Spacetime rates for CJet. -/
def dirs (L : Ledger X) (t : 𝓡) : Set (𝓡 × X) :=
  {v | ‖v.1‖ ≤ L.clock.span t ∧ ‖L.cap t v.2‖ ≤ 1}

def slice (L : Ledger X) (t : 𝓡) : Sheet X :=
  ⟨{x | (t, x) ∈ L.dom}, fun _ => {v | ‖L.cap t v‖ < 1}⟩

end Ledger

/-! ## Pair movement conditions -/

/-- Health of a separation path: extends on disk such that the
(analytically continued) regularized squared norm maintains full size there. -/
structure Keel (r : 𝓡 → AsymptoticVector3) : Prop where
  fare : Fare r ‖r 0‖
  clear : ∀ z ∈ disk, ∀ δ : 𝓡,
    ‖(∑ i, (rarc (fun t => r t i) z) ^ 2) + (δ : 𝓒) ^ 2‖ = max ‖r 0‖ ‖δ‖ ^ 2

namespace Ledger

/-- Kernel movement condition. No price on absolute positions is required.
Along temporal or spatial lines all pairs have healthy separations. -/
def Slip (L : Ledger AsymptoticVector3) (Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ ⦃t x y⦄, (t, x) ∈ L.dom → (t, y) ∈ L.dom →
  ∀ v ∈ L.sheet.dir (t, x), Keel (fun s => Y ((t, x) + s • v) - Y ((t, y) + s • v))

/-- Pair Lipschitz condition on perturbation W, tested only along
temporal lines. -/
structure Lips (L : Ledger AsymptoticVector3)
    (Y W : 𝓡 × AsymptoticVector3 → AsymptoticVector3) (P : ℝ) : Prop where
  nonneg : 0 ≤ P
  fare : ∀ ⦃t x y⦄, (t, x) ∈ L.dom → (t, y) ∈ L.dom →
    ∀ w ∈ L.clock.width t,
      Fare (fun s => W (t + s * w, x) - W (t + s * w, y)) (P * ‖Y (t, x) - Y (t, y)‖)

end Ledger

end AsymptoticField.MovingDomain

namespace AsymptoticField
variable [Scale]

/-- Abbreviation to speed up elaboration of repetitive finite-dimensionality assumptions. -/
abbrev ColFD (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝓡 X] :=
  FiniteDimensional 𝓡 X

end AsymptoticField

end

end OAI.Analysis
