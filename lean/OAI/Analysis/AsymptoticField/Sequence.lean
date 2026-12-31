module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Filter

/-- Sequences represent elements of an ultrapower. -/
abbrev RepresentativeSequence (α : Sort*) := ℕ → α

/-- The fixed free ultrafilter. -/
abbrev ultra : Ultrafilter ℕ := hyperfilter ℕ

/-- Truth of an internal proposition. -/
abbrev Holds (p : RepresentativeSequence Prop) : Prop := ∀ᶠ i in ultra, p i

scoped notation "Ev " i ", " p:0 => Holds (fun i => p)

/-- The large scale parameter `n`. Independent of the sequence index.
Its 10^100-th power is integral; this accommodates both integer scale
parameters and a normalization used for Paper II. -/
class Scale where
  n : RepresentativeSequence ℝ
  two : ∀ i, 2 ≤ n i
  huge : ∀ m, Ev i, m ≤ n i
  integral : ∀ i, ∃ k : ℕ, (k : ℝ) = n i ^ (1e100 : ℝ)
  /-- Auxiliary parameter (for tuning the pressure mesh); unconstrained. -/
  bonus : RepresentativeSequence ℝ := 0

/-- A real power of the large parameter. -/
def scalePower [Scale] (a : ℝ) : RepresentativeSequence ℝ := fun i => Scale.n i ^ a

/-- Build a Scale from any large integer sequence. -/
@[implicit_reducible]
def Scale.ofNat (n : RepresentativeSequence ℕ)
    (two : ∀ i, 2 ≤ n i) (huge : ∀ m, Ev i, m ≤ n i) : Scale where
  n i := n i
  two i := by exact_mod_cast two i
  huge m :=
    let ⟨k, hk⟩ := exists_nat_gt m
    (huge k).mono fun _ h => hk.le.trans (Nat.cast_le.mpr h)
  integral i := by
    refine ⟨n i ^ (10 ^ 100 : ℕ), ?_⟩
    rw [Nat.cast_pow, ← Real.rpow_natCast, show ((10 ^ 100 : ℕ) : ℝ) = 1e100 by norm_num]

section

variable {E : ℕ → Type*} [∀ i, SeminormedAddCommGroup (E i)]

/-- Pointwise norm of a sequence. -/
def mag (x : ∀ i, E i) : RepresentativeSequence ℝ := fun i => ‖x i‖

/-- Comparison up to a constant factor. -/
def BoundedBy (x : ∀ i, E i) (R : RepresentativeSequence ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Ev i, ‖x i‖ ≤ C * |R i|

scoped infix:50 " ≲ " => BoundedBy

variable [Scale]

/-- Comparison up to a sub-power loss. -/
def Growth (x : ∀ i, E i) (R : RepresentativeSequence ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Ev i, ‖x i‖ ≤ scalePower ε i * |R i|

scoped infix:50 " ≼ " => Growth

/-- Strict power gain, including a strict comparison (so zero is not
strictly smaller than zero). -/
def Smaller (x : ∀ i, E i) (R : RepresentativeSequence ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ Ev i, ‖x i‖ < scalePower (-ε) i * |R i|

scoped infix:50 " ≺ " => Smaller

/-- Polynomial growth. -/
def PolyGrowth (x : ∀ i, E i) : Prop := ∃ a, x ≼ scalePower a

/-- Decay faster than any power. -/
def Rapid (x : ∀ i, E i) : Prop := ∀ a, x ≼ scalePower a

end

/-! ## A useful scale

One can even take the scale sequence such that for every rational
exponent, the corresponding power is eventually a power of two. -/

/-- Every rational power of the scale is dyadic. -/
class DyadicScale [Scale] : Prop where
  holds_two_zpow (q : ℚ) : Ev i, ∃ z : ℤ, scalePower (q : ℝ) i = 2 ^ z

namespace DyadicScale

theorem exists_scale : ∃ _ : Scale, DyadicScale := by
  let : Scale :=
    Scale.ofNat (fun i => 2 ^ i.factorial)
      (fun i => Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.factorial_pos i)
        Nat.lt_two_pow_self))
      (by
        intro m
        exact Nat.hyperfilter_le_atTop <| (eventually_ge_atTop m).mono fun i h =>
          (h.trans <| Nat.self_le_factorial _).trans Nat.lt_two_pow_self.le)
  refine ⟨inferInstance, ⟨fun q => ?_⟩⟩
  apply Nat.hyperfilter_le_atTop
  refine (eventually_ge_atTop q.den).mono fun i hi => ?_
  obtain ⟨k, hk⟩ := Nat.dvd_factorial q.den_pos hi
  refine ⟨q.num * k, ?_⟩
  change (((2 ^ i.factorial : ℕ) : ℝ)) ^ (q : ℝ) = _
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_intCast, hk]
  have h : (q.den : ℝ) * (q : ℝ) = q.num := by exact_mod_cast q.den_mul_eq_num
  push_cast
  rw [mul_right_comm, h]

end DyadicScale

/-! ## Internal reasoning -/

variable {p q : RepresentativeSequence Prop}

theorem holds_of_all (h : ∀ i, p i) : Holds p := Eventually.of_forall h

theorem holds_mp (hp : Holds p) (h : Ev i, p i → q i) : Holds q := hp.mp h

theorem holds_const {a : Prop} : (Ev _i, a) ↔ a := eventually_const

theorem of_holds_const {a : Prop} : (Ev _i, a) → a := holds_const.mp

theorem holds_and : (Ev i, p i ∧ q i) ↔ Holds p ∧ Holds q := eventually_and

theorem holds_not : (Ev i, ¬p i) ↔ ¬Holds p := Ultrafilter.eventually_not

theorem holds_or : (Ev i, p i ∨ q i) ↔ Holds p ∨ Holds q := Ultrafilter.eventually_or

theorem holds_imp : (Ev i, p i → q i) ↔ (Holds p → Holds q) := Ultrafilter.eventually_imp

theorem holds_iff : (Ev i, p i ↔ q i) ↔ (Holds p ↔ Holds q) := by
  simp only [iff_iff_implies_and_implies, holds_and, holds_imp]

theorem holds_em (p : RepresentativeSequence Prop) : Holds p ∨ (Ev i, ¬p i) := by
  rw [holds_not]
  exact em _

section

variable {α : Type*} {P : ℕ → α → Prop}

theorem holds_exists : (Ev i, ∃ x, P i x) ↔ ∃ x : RepresentativeSequence α, Ev i, P i (x i) := by
  refine ⟨Eventually.choice, ?_⟩
  rintro ⟨x, h⟩
  exact h.mono fun i hx => ⟨_, hx⟩

theorem holds_all : (Ev i, ∀ x, P i x) ↔ ∀ x : RepresentativeSequence α, Ev i, P i (x i) := by
  rw [← not_iff_not]
  simp only [← holds_not, not_forall, holds_exists]

theorem holds_all_fin [Finite α] : (Ev i, ∀ x, P i x) ↔ ∀ x, Ev i, P i x :=
  eventually_all

theorem holds_exists_fin [Finite α] : (Ev i, ∃ x, P i x) ↔ ∃ x, Ev i, P i x := by
  rw [← not_iff_not]
  simp only [← holds_not, not_exists, holds_all_fin]

/-- A sequence taking values in a fixed finite type is represented by a standard term. -/
theorem holds_eq_fin [Finite α] (x : RepresentativeSequence α) : ∃ a, Ev i, x i = a :=
  holds_exists_fin.mp (holds_of_all fun _ => ⟨_, rfl⟩)

end

section

variable {α : ℕ → Type*} [∀ i, Nonempty (α i)] {P : (i : ℕ) → α i → Prop}

theorem holds_exists_dep : (Ev i, ∃ x, P i x) ↔ ∃ x : ∀ i, α i, Ev i, P i (x i) := by
  constructor
  · intro h
    exact ⟨fun i => Classical.epsilon (P i), h.mono (fun _ hi => Classical.epsilon_spec hi)⟩
  · rintro ⟨x, h⟩
    exact h.mono fun i hx => ⟨_, hx⟩

theorem holds_all_dep : (Ev i, ∀ x, P i x) ↔ ∀ x : ∀ i, α i, Ev i, P i (x i) := by
  rw [← not_iff_not]
  simp only [← holds_not, not_forall, holds_exists_dep]

end

end AsymptoticField
end

public meta section

namespace AsymptoticField

open Lean Meta Elab Tactic

/-- Rewrite `Ev` at the goal or hypotheses through logical connectives and quantifiers.
For a dependent quantifier domain (`α i`), requires `[∀ i, Nonempty (α i)]`.
For fixed finite domains, one can separately rewrite using `holds_all_fin` or
`holds_exists_fin` to obtain standard instead of sequence binders. -/
macro &"nonstandard" loc:(Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [holds_const, holds_and, holds_or, holds_imp, holds_iff, holds_not,
      holds_exists_dep, holds_all_dep, holds_exists, holds_all] $[$loc]?)

namespace InternalTac

/-- Recognize the (syntactic) `Ev` form. -/
def holds? (e : Expr) : Option Expr :=
  let t := e.consumeMData
  if t.isAppOfArity ``Holds 1 then some t.appArg! else none

/-- Build the iterated `holds_mp`, reducing to a pointwise forall goal. -/
def descend (idx : Name) (target : Expr) : List (FVarId × Expr) → MetaM (Expr × MVarId)
  | [] => do
    let ty ← withLocalDeclD idx (mkConst ``Nat) fun i =>
      mkForallFVars #[i] (target.beta #[i])
    let goal ← mkFreshExprSyntheticOpaqueMVar ty
    return (mkApp2 (mkConst ``holds_of_all) target goal, goal.mvarId!)
  | (h, hyp) :: rest => do
    let impl ← withLocalDeclD idx (mkConst ``Nat) fun i => do
      mkLambdaFVars #[i] (← mkArrow (hyp.beta #[i]) (target.beta #[i]))
    let (pf, g) ← descend idx impl rest
    return (mkApp4 (mkConst ``holds_mp) hyp target (.fvar h) pf, g)

/-- Internal tactic core. -/
def enter (goal : MVarId) (idx : Name) (selected : Option (Array FVarId)) :
    MetaM MVarId := goal.withContext do
  goal.checkNotAssigned `internal
  let mut hyps := #[]
  let mut names := #[idx]
  for f in selected.getD (← getLCtx).getFVarIds do
    if (← f.getDecl).isImplementationDetail then continue
    match holds? (← instantiateMVars (← f.getType)) with
    | some pred =>
      hyps := hyps.push (f, pred)
      names := names.push (← f.getUserName)
    | none =>
      if selected.isSome then
        throwError "{mkFVar f} is not an Ev hypothesis"
  let ty ← instantiateMVars (← goal.getType)
  let g ← match holds? ty with
    | some target => do
      let (pf, g) ← descend idx target hyps.toList.reverse
      goal.assign pf
      pure g
    | none => do
      unless ← isProp ty do throwError "expected a proposition"
      let target := mkLambda idx .default (mkConst ``Nat) ty
      let (pf, g) ← descend idx target hyps.toList.reverse
      goal.assign (mkApp2 (mkConst ``of_holds_const) ty pf)
      pure g
  let g ← g.tryClearMany (hyps.map Prod.fst)
  return (← g.introN names.size names.toList).2

end InternalTac

/-- `internal i` proves an `Ev` goal by entering the pointwise reasoning context at
a sequence index named `i`, also specializing all the `Ev` hypotheses. If goal
is not of the form `Ev`, it is treated as a constant proposition. Recognition of
`Ev` is syntactic (i.e., head symbol `Holds`). `internal i [h₁, h₂]` uses
only the selected hypotheses. For more complex arguments, one can also
use mathlib's `filter_upwards`. -/
syntax &"internal " ident (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| internal $idx $[[$hs,*]]?) => do
      let selected ← withMainContext <| hs.mapM fun args => args.getElems.mapM getFVarId
      liftMetaTactic1 fun g => some <$> InternalTac.enter g idx.getId selected

end AsymptoticField

end

end OAI.Analysis
