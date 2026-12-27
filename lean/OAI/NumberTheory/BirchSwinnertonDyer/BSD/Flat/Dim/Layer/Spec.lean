module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params

/-!
### Layer device interface

One box replaces s parent tags, parent height g, child height g'.
May use arbitrarily many identical boxes in product.

Quantifier hierarchy:
* universal constants implicit here (e.g. $2^{20}$);
* dimension k, a, ratio t;
* constants catalyst slot ratio C₀ and outer ray radius M;
* allowance parameter B sufficiently high;
* other constants (not appearing here; may depend arbitrarily on B);
* n tending to infinity along factorials and (for positive rational a) eventually F = $2^{na}$;
* g,g',s.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer

noncomputable section

open Filter BSD.H

/-- Four counters: stage (false = first) × denomination (true = high). -/
abbrev Four := Bool × Bool

/-- Report fields: enabled count; exponent positive and negative parts
(needn't be reduced); four correction counters. Fields in [0,limit]. -/
abbrev Report (limit : ℕ) :=
  Fin (limit+1) × Fin (limit+1) × Fin (limit+1) × (Four → Fin (limit+1))

namespace Report

variable {limit : ℕ} (r : Report limit)

abbrev enabled : ℕ := r.1.val
abbrev pos : ℕ := r.2.1.val
abbrev neg : ℕ := r.2.2.1.val
abbrev f (j : Four) : ℕ := (r.2.2.2 j).val

def exponent : ℤ := (r.pos : ℤ) - r.neg

theorem exponent_le : r.exponent.natAbs ≤ limit := by unfold exponent pos neg; omega

theorem card (limit : ℕ) : Fintype.card (Report limit) = (limit+1)^7 := by
  simp [Report, Four]
  ring

end Report

/-- Layer device parameters at one size. -/
structure Config where
  k : ℕ
  C₀ : ℕ
  M : ℕ
  B : ℕ
  n : ℕ
  F : ℕ
  g : ℕ
  g' : ℕ
  s : ℕ

namespace Config

variable (c : Config)

def v := c.g * c.F
def v' := c.g' * c.F

/-- Parent unit volume. -/
def R := 2^c.g * c.v

/-- Child unit volume. -/
def R' := 2^c.g' * c.v'

/-- Device volume. -/
def w := c.s * c.R

abbrev Msg := Report (c.n * c.w)

abbrev Parent := Fin c.s → TagTape c.g c.v
abbrev Child (Slot : Type) := Slot → FlagTape c.g' c.v'
abbrev Pins (Cat : Type) := c.Parent × Rail c.k Cat

def fmt (Cat : Type) : Format (Plane c.k) (c.Pins Cat) :=
  (Format.leg 0 _).prod (railFmt c.k Cat c.M)

def price (r : c.Msg) : ℝ :=
  2 * c.k * c.M * c.C₀ * c.w + 2^20 * c.w
  - r.enabled * (c.R' : ℝ) / 2^20 + (c.B : ℝ)^100 * ∑ j, (r.f j : ℝ)

/-- Total volume of a family of boxes. -/
def W (I : Type) [Fintype I] := Fintype.card I * c.w

def Cut {I : Type} [Fintype I] (r : I → c.Msg) : Prop :=
  ∀ j, c.B^200 * ∑ i, (r i).f j ≤ c.W I

instance {I : Type} [Fintype I] (r : I → c.Msg) : Decidable (c.Cut r) := by
  unfold Cut; infer_instance

def target {Cat : Type} (p : c.Pins Cat) : ℚ :=
  (∏ i, (p.1 i).wt) * railId p.2

end Config

/-- A layer substitution device. -/
structure Device (c : Config) where
  /-- Catalyst slots. -/
  Cat : Type
  [catFin : Fintype Cat]
  [catEq : DecidableEq Cat]
  /-- Physical child slots. -/
  Slot : Type
  [slotFin : Fintype Slot]
  [slotEq : DecidableEq Slot]
  /-- Open device kernel. -/
  core : c.Pins Cat × c.Msg × c.Child Slot → ℚ
  /-- Device kernel with child tapes closed. -/
  closed : c.Msg → c.Pins Cat → ℚ
  cat_card : Fintype.card Cat = c.C₀ * c.w
  physical : Fintype.card Slot * c.R' ≤ c.B^100 * c.w
  easy : Easy (c.n^1000 * c.w) core
  mag (x) : PowBd ((c.B^100 * c.w : ℕ) : ℤ) (core x)
  enabled (p r y) : core (p,r,y) ≠ 0 → FlagTape.enabled y = r.enabled
  closed_eq (r p) :
    closed r p = ∑ y, core (p,r,y) * ∏ i, (y i).wt
  cheap (r) : Cheap (c.fmt Cat) (c.price r) (closed r)
  through {I : Type} [Fintype I] [DecidableEq I] (p : I → c.Pins Cat) :
    Through ((c.B^1000 * c.W I : ℕ) : ℤ) (∏ i, c.target (p i))
      (∑ r : I → c.Msg,
        if c.Cut r then 2^(∑ i, (r i).exponent) * ∏ i, closed (r i) (p i) else 0)

attribute [instance] Device.catFin Device.catEq Device.slotFin Device.slotEq

def Available (k C₀ M B n F t : ℕ) : Prop :=
  ∀ g g' s : ℕ, let c : Config := ⟨k, C₀, M, B, n, F, g, g', s⟩
    g = t * g' → g ≤ 2^n → n^3 < g → g'.isPowerOfTwo → 0 < s →
    n * c.w < 2^((2^n)^2) → Nonempty (Device c)

/-- Conclusion for fixed k,a,t. -/
def Claim (k : ℕ) (a : ℚ) (t : ℕ) : Prop :=
  ∃ C₀ M : ℕ, C₀.isPowerOfTwo ∧ 0 < M ∧ ∀ᶠ B in atTop, ∀ᶠ n in large,
    Available k C₀ M B n (hpow n a) t

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
