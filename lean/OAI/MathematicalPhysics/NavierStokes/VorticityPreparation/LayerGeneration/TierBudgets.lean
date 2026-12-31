module

public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Tiered budgets for the preparation construction

Work pointwise, at ordinary scales. A ladder indexed by ℕ, separated by huge powers.
This lets us insert intermediate steps in estimates as needed. The `payfund` tactic
is `pay` with knowledge of the ladder built in. Example:

    example (p : Bank) : 42 * p.cash 101 + p.cash 30 ^ 2 ≤ p.cash 103 := by payfund []

Think of limits where all standard constants are cheap in tier 0 and any fixed power
of any tier is cheap in the next. The `funded` filter provides these margins on request.

The first block of 300000 tiers models powers of a large parameter; then the ladder
repeats, exponentially above the first (needed for tails, Grönwall, etc.). Throughout
the proof, we needn't know the actual powers. Some widely spaced tiers are reserved
and connected externally to choices of the exponents (see Pins).
-/

open OAI.Analysis.AsymptoticField Tropical

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration

open Filter Trop

/-- More cash than required even at tier 0. -/
structure Pockets (gap : ℝ) (levels : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < levels i
  large : ∀ i, (2 : ℝ) ^ gap ≤ levels i
  steep : ∀ {i j}, i < j → levels i ^ gap ≤ levels j

namespace Pockets
variable {f : ℕ → ℝ} {a : ℝ}

lemma mono (ha : Pockets a f) (ha1 : 1 ≤ a) {b} (hba : b ≤ a) : Pockets b f where
  pos := ha.pos
  large i := le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hba) (ha.large i)
  steep {i _} h := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le ?_ hba) (ha.steep h)
    refine le_trans (Real.one_le_rpow (by norm_num) ?_) (ha.large i)
    exact zero_le_one.trans ha1

end Pockets

/-- Tier budgets. -/
structure TierBudgets where
  levels : ℕ → ℝ
  guaranty : Pockets 1e30 levels
  certificate (i) : levels (300000 + i) = Real.exp (levels i)

namespace TierBudgets

/-- Tier budgets of a bank (`def` for tactic matching). -/
def tierBudget (f : TierBudgets) := f.levels

lemma pos (f : TierBudgets) : ∀ i, 0 < f.tierBudget i := f.guaranty.pos

@[trop_rule]
lemma two (f : TierBudgets) (i) : Trop.Trigger (f.tierBudget i)
    (0 < f.tierBudget i ∧ (2 : ℝ) ^ (1e30 : ℝ) ≤ f.tierBudget i) :=
  ⟨f.pos i, f.guaranty.large i⟩

abbrev bond (p : TierBudgets) (i : ℕ) : ℝ := p.tierBudget (300000+i)

/-- For trading between powers and exponentials (also as input for payfund). -/
lemma bond_eq (p : TierBudgets) (i) : p.bond i = Real.exp (p.tierBudget i) :=
  p.certificate _

end TierBudgets

lemma cashMono (p : TierBudgets) {i j : ℕ} (h : i ≤ j) : p.tierBudget i ≤ p.tierBudget j := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · exact (Real.self_le_rpow_of_one_le (by pay []) (by norm_num)).trans (p.guaranty.steep h)

lemma log_tierBudget {p : TierBudgets} {i : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ p.bond i) :
    Real.log x ≤ p.tierBudget i :=
  (Real.log_le_iff_le_exp hx).mpr (h.trans (p.bond_eq i).le)

lemma log_cost (p : TierBudgets) (i : ℕ) {x : ℝ} (hx : 1 ≤ x) (h : x ≤ p.bond i) :
    0 ≤ Real.log x ∧ Real.log x ≤ p.tierBudget i :=
  ⟨Real.log_nonneg hx, log_tierBudget (lt_of_lt_of_le zero_lt_one hx) h⟩

/-! ### Arbitrarily large margins -/

def TierBudgets.Rich (p : TierBudgets) (c : ℝ) : Prop := Pockets c p.levels

/-- The filter for "given adequate separation between tiers". -/
def funded : Filter TierBudgets where
  sets := {s | ∃ c, 1 ≤ c ∧ ∀ p : TierBudgets, p.Rich c → p ∈ s}
  univ_sets := ⟨1, le_rfl, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨c, hc, h⟩ incl
    exact ⟨c, hc, fun p hp => incl (h p hp)⟩
  inter_sets := by
    rintro _ _ ⟨c, hc, h⟩ ⟨d, _, g⟩
    have he : 1 ≤ max c d := le_max_of_le_left hc
    exact ⟨max c d, he, fun p hp =>
      ⟨h p (hp.mono he (le_max_left ..)), g p (hp.mono he (le_max_right ..))⟩⟩

theorem rich (c : ℝ) : ∀ᶠ p in funded, p.Rich c :=
  ⟨max c 1, le_max_right .., fun _ h => h.mono (le_max_right ..) (le_max_left ..)⟩

theorem steep (c : ℝ) :
    ∀ᶠ p in funded, ∀ i j : ℕ, i < j → p.tierBudget i ^ c ≤ p.tierBudget j :=
  (rich c).mono fun _ h _ _ hi => h.steep hi

theorem pennies (c : ℝ) : ∀ᶠ p in funded, c ≤ p.tierBudget 0 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c one_lt_two
  apply (rich k).mono
  intro p hp
  refine hk.le.trans ?_
  simpa [TierBudgets.tierBudget] using hp.large 0

/-!
## Reserved and derived scales

Here are the main scales for Ascent, roughly in order (development of Paper I §39).
-/

namespace TierBudgets

variable (p : TierBudgets)

/-- Lower buffer scale inverse; model winding base costs. -/
abbrev keel := p.tierBudget 30000

/-- Writing region size. -/
abbrev grid := p.tierBudget 40000

/-- Spectator storage radius. -/
abbrev storage := p.tierBudget 50000

/-- Device radius, also for working seat buffers. -/
abbrev seat := p.tierBudget 70000

/-- Geometry input budget ceiling. -/
abbrev geom := p.tierBudget 110000

/-- Endpoint spectral approximation error. -/
abbrev err := (p.bond 140000)⁻¹

/-- Length through which carrier sums have probe numbers & gaps. -/
def rows : ℕ := ⌈p.tierBudget 150000⌉₊

/-- Carrier scale. -/
abbrev κ := p.tierBudget 160000

/-- Envelope/incident input budget, also for carrier counts. -/
abbrev P := p.tierBudget 170000

/-- Final depth. -/
abbrev Rf := p.tierBudget 180000

/-- Registration output cost. -/
abbrev reg := p.tierBudget 190000

/-- Gain, the amplitude ratio itself, not its logarithm. -/
abbrev Λ := p.tierBudget 200000

/-- Envelope mixed jet allowance. -/
abbrev mixed := p.tierBudget 210000

/-- Nominal deep comparison: initial winding depth (without geometrical rounding). -/
abbrev Rs := p.tierBudget 220000

/-- Cell scale factor. -/
abbrev E := p.tierBudget 230000

/-- Memory rate (spectator). -/
abbrev Ts := p.tierBudget 240000

/-- Viscosity scale (nominal viscosity V⁻²). -/
abbrev V := p.tierBudget 250000

/-- Crude input and output costs. -/
abbrev crude := p.tierBudget 260000
abbrev loose := p.tierBudget 270000

/-- Memory rate. -/
def T := p.E ^ (1e-5 : ℝ)
def b := p.T ^ (-1e-10 : ℝ)
def D := p.b ^ (1e-5 : ℝ)
def a := p.E ^ (-30 : ℝ)

attribute [trop_rule] T.eq_1 b.eq_1 D.eq_1 a.eq_1

def h₀ := p.V ^ (-(2/3):ℝ) * p.E

def r := p.E ^ (-1.5:ℝ) * p.T ^ (-0.2:ℝ)

def Sc₀ := p.h₀ ^ (-1.5:ℝ)
def Rt₀ := p.V ^ (0.22:ℝ)
def q₀ := (p.a * p.D * p.r^2)⁻¹
def Rg := p.V ^ (0.60:ℝ)
def Rb := p.V ^ (0.11:ℝ)

/-- Accuracy tier for comparison estimates. -/
def τ := p.Rs ^ (-1e-12:ℝ)

attribute [trop_rule] h₀.eq_1 r.eq_1 Sc₀.eq_1 Rt₀.eq_1 q₀.eq_1 Rg.eq_1 Rb.eq_1 τ.eq_1

end TierBudgets

/-! ### Further conventions -/

/-- Within a factor of. -/
abbrev Within (K a b : ℝ) : Prop := a ≤ K * b ∧ b ≤ K * a

/-- Input derivative budget needed for k output derivatives. -/
def high (k : ℕ) : ℕ := 300 * (k + 100)

/-- Beginning of frequency preparation. -/
def start : ℝ := 0.18

/-!
## Automation

`payfund` is a small extension of `pay`. As we see budgets, we automatically
contribute comparisons between adjacent requested ones (don't need quadratically
many facts). Use literal indices or closed expressions normalizing efficiently;
can also use reducible abbreviations, and add defining formulas/backstops as
`trop_rule`s. Use `p.bond_eq i` explicitly to convert between cash and exponential.
-/

namespace TierBudgets.Paying

lemma cast (f g : TierBudgets) (i j : ℕ) (he : f = g) (h : decide (i < j) = true) :
    f.tierBudget i ^ (1e30 : ℝ) ≤ g.tierBudget j := by
  rw [← he]
  exact f.guaranty.steep (of_decide_eq_true h)

lemma castEq (f g : TierBudgets) (i j : ℕ) (he : f = g) (h : decide (i = j) = true) :
    f.tierBudget i = g.tierBudget j := by rw [he, of_decide_eq_true h]

end TierBudgets.Paying
end VorticityPreparation.LayerGeneration
end

namespace VorticityPreparation.LayerGeneration.TierBudgets.Paying
meta section
open Lean Meta Trop

structure Key where
  fund : Expr
  tier : Expr
  num : Nat

private def castExpr (thm : Name) (a b : Key) : Expr :=
  mkApp6 (mkConst thm) a.fund b.fund a.tier b.tier eqBank eqBool
where
  eqBank := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``TierBudgets) a.fund
  eqBool := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def casts (k : Key) (prev : Array Key) : MetaM (Array Expr) := do
  let mut lower := none
  let mut upper := none
  for p in prev do
    if ← isDefEq p.fund k.fund then
      if p.num < k.num then
        if lower.all (fun q : Key => q.num < p.num) then lower := some p
      else if p.num > k.num then
        if upper.all (fun q : Key => q.num > p.num) then upper := some p
      else return #[castExpr ``Paying.castEq p k]
  let mut out := #[]
  if let some p := lower then out := out.push (castExpr ``Paying.cast p k)
  if let some p := upper then out := out.push (castExpr ``Paying.cast k p)
  return out

private def tier? (e : Expr) : MetaM (Option Nat) := do
  if let some n ← getNatValue? e then return some n
  if e.isConstOf ``Nat.zero then return some 0
  if e.hasFVar || e.hasMVar then return none
  let e ← whnfD e
  if e.isConstOf ``Nat.zero then return some 0
  getNatValue? e

def extra (ref : IO.Ref (Array Key)) (x : Expr) : MetaM (Array Expr) := do
  if !x.isAppOfArity ``TierBudgets.tierBudget 2 then return ← Pay.extra x
  let some n ← tier? x.appArg! | return #[]
  let k := Key.mk x.appFn!.appArg! x.appArg! n
  let facts ← casts k (← ref.get)
  ref.modify (·.push k)
  return facts

def prove (goal : Expr) (facts : Array Expr) : MetaM Expr := do
  let ref ← IO.mkRef #[]
  proveWith goal facts (extra ref) `pay

public section
open Elab.Tactic in
/-- Like `pay`, also comparing different tiers of the same Bank. -/
elab &"payfund" args:(tropArgs)? : tactic =>
  closeMainGoalUsing `payfund fun goal _ => do
    prove goal (← elabFacts args)

end
end
end VorticityPreparation.LayerGeneration.TierBudgets.Paying

end OAI.MathematicalPhysics.NavierStokes
