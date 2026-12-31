module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum

/-!
# Relative negligible estimates on packets

A tactic `dust [facts]` and a small API. Here
`Dust x a` means negligible relative to `a` (which may even vanish).
Thus one can track errors relative to the scale in an input
hypothesis (e.g. `Roll`), even if that scale is itself negligible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology
open scoped Dominance

open Ep (K)

variable {E : Type} [NormedAddCommGroup E]

/-- The two tests for relative negligibility: a zeroth-order comparison
(to cover zero scales) and negligibility of the ratio. -/
theorem dust_tests (x : ℋ E) (a : ℋ ℝ) :
    Dust x a → K.g.Dom x a ∧ K.Negl (‖x‖ / a) := by
  intro h
  constructor
  · dominance only [h 0]
  · intro b
    dominance only [h b]

theorem not_dust_tests (x : ℋ E) (a : ℋ ℝ) :
    ¬ Dust x a → Ev (x ≠ 0) ∧ K.Modt (a / ‖x‖) := by
  intro h
  obtain ⟨b, hb⟩ := not_forall.mp h
  constructor <;> dominance only [hb]

end

section

meta section
open Lean Meta Elab Tactic

private def dustInput (proof : Expr) : MetaM Expr := do
  let p := (← instantiateMVars (← inferType proof)).consumeMData.headBeta.consumeMData
  if p.isAppOf ``Dust then
    return ← mkAppM ``dust_tests #[p.appFn!.appArg!, p.appArg!, proof]
  if p.isAppOfArity ``Not 1 then
    let q := p.appArg!.consumeMData.headBeta.consumeMData
    if q.isAppOf ``Dust then
      return ← mkAppM ``not_dust_tests #[q.appFn!.appArg!, q.appArg!, proof]
    if q.isAppOfArity ``Not 1 then
      let r := q.appArg!.consumeMData.headBeta.consumeMData
      unless r.isAppOf ``Dust do return proof
      let h := mkApp2 (mkConst ``Classical.byContradiction) r proof
      return ← mkAppM ``dust_tests #[r.appFn!.appArg!, r.appArg!, h]
  return proof

/-- Like `dominance only [facts]` but also recognizes Dust and its negation.
As with dominance, canonical instances (normed additive groups).
Does not scan context or decompose conjunctions to recognize Dust. -/
scoped elab &"dust" cfg:optConfig " [" hs:term,* "]" : tactic => withMainContext do
  let c ← Dominance.elabDominanceConfig cfg
  let g ← getMainGoal
  let p ← instantiateMVars (← g.getType)
  -- Preprocess stated facts, and also the negated goal as one more fact.
  let facts ← hs.getElems.mapM fun stx => do dustInput (← elabTerm stx none)
  let proof ← withLocalDeclD `h (mkNot p) fun h => do
    let f ← Dominance.prove (mkConst ``False) (#[← dustInput h] ++ facts) { c with only := true }
    return mkApp2 (mkConst ``Classical.byContradiction) p (← mkLambdaFVars #[h] f)
  g.checkNotAssigned `dust
  unless ← g.checkedAssign proof do throwError "assignment failed"
  replaceMainGoal []

end
end

noncomputable section
namespace Dust
open Ep (K)

variable {E : Type} [NormedAddCommGroup E]
    {x y z : ℋ E} {a : ℋ ℝ}

theorem congr (hx : Dust x a) (he : Ev (x = y)) : Dust y a :=
  fun _ => (hx _).congr he

theorem dom (hx : Dust x a) : K.g.Dom x a :=
  (dust_tests _ _ hx).1

theorem zero : Dust (0 : ℋ E) a := by dust []

theorem add (hx : Dust x a) (hy : Dust y a) : Dust (x+y) a :=
  fun _ => (hx _).add (hy _)

theorem sub (hx : Dust x a) (hy : Dust y a) : Dust (x-y) a :=
  fun _ => (hx _).sub (hy _)

theorem refl : Dust (x-x) a :=
  zero.congr (Ev.all (by simp))

theorem of_eq (he : Ev (x = y)) : Dust (x-y) a :=
  zero.congr (by evt [he]; simp [he])

theorem symm (h : Dust (x-y) a) : Dust (y-x) a :=
  (zero.sub h).congr (Ev.all (by simp))

theorem trans (h : Dust (x-y) a) (h' : Dust (y-z) a) : Dust (x-z) a :=
  (h.add h').congr (Ev.all (by simp))

theorem negl (hx : Dust x a) (ha : K.Modt a) : K.Negl x := by dust [hx, ha]

variable {I : Type} {s : ℋ (Finset I)} {f g : ℋ (I → E)}

theorem hsum {w : ℋ (I → ℝ)}
    (h : ∀ i : ℋ I, Ev (i ∈ s) → Dust (f i) (w i)) :
    Dust (∑ i ∈ s, f i) (∑ i ∈ s, |w i|) := by
  intro r
  refine (Gauge.Dom.hsum (w := fun i => w i * K.val ^ r) (f := f)
    (s := s) fun i hi => h i hi r).congr_right ?_
  evt []
  simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos K.pos _), Finset.sum_mul]

theorem sum (hs : K.Modt (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → Dust (f i) a) : Dust (∑ i ∈ s, f i) a := by
  have he : Ev ((∑ _ ∈ s, |a|) = (s.card : ℝ) * |a|) := by evt []; simp
  have hh := hsum (w := fun _ => a) (f := f) h
  dust [hs, hh, he]

theorem sum_sub (hs : K.Modt (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → Dust (f i - g i) a) :
    Dust ((∑ i ∈ s, f i) - ∑ i ∈ s, g i) a :=
  (sum (f := fun i => f i - g i) hs h).congr (Ev.all (by simp [Finset.sum_sub_distrib]))

end Dust

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
