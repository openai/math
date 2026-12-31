module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Growth

/-!
# Sequences and their default index

We work along a single non-principal ultrafilter on a copy of ℕ (`Cur`). Treating
sequences *directly*, rather than quotiented by eventual equality, makes the
calculus of pointwise operations simple (definitional equality for composition,
also for dependent types). `Ev` is eventual truth. The ultrafilter gives the usual
Łoś rules, e.g. `Ev.imp_iff`.

Notation `ℋ α` is shorthand for `[Cur] → α`. This binder *introduces* a typeclass
instance: `α` itself can depend on the current index. In terms *expected* to be a
sequence, Lean inserts an implicit lambda, so e.g. with `x y : ℋ ℝ`, write
`Ev (x + y ≤ 0)`. Here x and y also get the implicit current-index argument.
Careful of scope with nested sequences. Always annotate sequence quantifier
binders with their types explicitly; e.g. with `x : ℋ ℕ`, `∀ y, Ev (x ≤ y)`
infers a scalar, not a sequence.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter

/-- Index type for sequences. -/
class Cur where
  n : ℕ

/-- Sequence (possibly dependent), with index implicit. -/
scoped macro:max "ℋ " x:term:max : term => `([Cur] → $x)

/-- Our non-principal ultrafilter. Irreducible during elaboration to avoid
unfolding filter internals in unification; normally treat `Ev` itself abstractly. -/
@[irreducible]
noncomputable def curU : Ultrafilter Cur :=
  Growth.uf.map Cur.mk

/-- Eventual truth along our fixed ultrafilter. -/
def Ev (p : ℋ Prop) : Prop :=
  ∀ᶠ i in curU, @p i

namespace Ev

variable {p q : ℋ Prop}

theorem all (h : ∀ [Cur], p) : Ev p :=
  Eventually.of_forall @h

theorem mono (h : Ev p) (f : ∀ [Cur], p → q) : Ev q :=
  Eventually.mono h @f

theorem and_iff : Ev (p ∧ q) ↔ Ev p ∧ Ev q :=
  eventually_and

theorem and (hp : Ev p) (hq : Ev q) : Ev (p ∧ q) :=
  and_iff.mpr ⟨hp, hq⟩

theorem or_iff : Ev (p ∨ q) ↔ Ev p ∨ Ev q :=
  Ultrafilter.eventually_or

theorem not_iff : Ev (¬ p) ↔ ¬ Ev p :=
  Ultrafilter.eventually_not

theorem imp_iff : Ev (p → q) ↔ (Ev p → Ev q) :=
  Ultrafilter.eventually_imp

theorem mp (hp : Ev p) (h : Ev (p → q)) : Ev q :=
  imp_iff.mp h hp

theorem iff_iff : Ev (p ↔ q) ↔ (Ev p ↔ Ev q) := by
  simp only [iff_iff_implies_and_implies, and_iff, imp_iff]

@[simp] theorem const_iff {P : Prop} : Ev P ↔ P :=
  eventually_const

section dependent
variable {α : ℋ (Type*)} {r : ℋ (α → Prop)}

theorem of_ex (h : ∃ x : ℋ α, Ev (r x)) : Ev (∃ x, r x) :=
  let ⟨x, hx⟩ := h
  hx.mono fun h => ⟨x, h⟩

theorem exists_dep [∀ [Cur], Nonempty α] :
    Ev (∃ x, r x) ↔ ∃ x : ℋ α, Ev (r x) := by
  classical
  refine ⟨fun h => ?_, of_ex⟩
  let x : ℋ α := if h : ∃ x, r x then h.choose else Classical.ofNonempty
  exact ⟨x, h.mono fun h => by simpa only [x, dite_eq_left h] using h.choose_spec⟩

theorem forall_dep [∀ [Cur], Nonempty α] :
    Ev (∀ x, r x) ↔ ∀ x : ℋ α, Ev (r x) := by
  rw [← not_iff_not, ← not_iff]
  simp only [not_forall, exists_dep, not_iff]

end dependent

section
variable {α : Type*} {r : ℋ (α → Prop)}

theorem exists_iff :
    Ev (∃ x, r x) ↔ ∃ x : ℋ α, Ev (r x) := by
  refine ⟨fun h => ?_, of_ex⟩
  obtain ⟨_, x, _⟩ := Eventually.exists h
  let : Nonempty α := ⟨x⟩
  exact exists_dep.mp h

theorem forall_iff :
    Ev (∀ x, r x) ↔ ∀ x : ℋ α, Ev (r x) := by
  rw [← not_iff_not, ← not_iff]
  simp only [not_forall, exists_iff, not_iff]

end

theorem le_n (n : ℕ) : Ev (n ≤ Cur.n) := by
  unfold Ev curU
  exact Growth.le_id n

end Ev

open Lean Lean.Elab.Tactic

/-- β-reduce the current target (used in `evt` so introduced facts are immediately
usable even when specializing data expressed by λ terms). -/
scoped elab "evt_beta" : tactic =>
  liftMetaTactic fun g => do
    return [← g.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← g.getType)))]

/-- Prove `Ev` pointwise using specified other `Ev` facts. Reuses their names if
bare identifiers. Use `evt [ha, foo b] with ha hb` for manual naming.
Don't leave goals in the supplied terms. -/
scoped syntax "evt " "[" term,* "]" (" with" (ppSpace colGt ident)+)? : tactic

macro_rules | `(tactic| evt [$hs,*] $[with $xs*]?) => do
  let anon ← `(ident| _evt)
  let xs : Array Ident :=
    if let some xs := xs then xs
    else hs.getElems.map fun h => if h.raw.isIdent then ⟨h.raw⟩ else anon
  unless xs.size == hs.getElems.size do Macro.throwError "wrong number of names"
  -- Nest `mp`s so after opening the `Ev.all` goal we need pointwise
  -- implications with binders in the user's order.
  let mut proof ← `(Ev.all (fun [Cur] => ?_))
  for h in hs.getElems do
    proof ← `(Ev.mp $h $proof)
  if xs.isEmpty then
    `(tactic| (refine $proof; evt_beta))
  else
    `(tactic| (refine $proof; evt_beta; intro $[$xs:ident]*))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
