module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Stage
public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Code

/-! Forming tasks from circuit-generated orders. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

/-- Exponent, public filter, jobs. -/
@[oom_inline] abbrev Order (c : Scale) (I : Type) :=
  Signed c.shellExp × Prop × (I → c.Job)

variable {c : Scale} {I : Type} [Fintype I]

/-- Contribution of one order and scratch. -/
def assess (d : c.Dictionary) (x : c.Exterior) (a : Order c I) (u : c.Scratch) :=
  2 ^ a.1.val * audit d x u a.2

namespace Order

variable (d : c.Dictionary) (x : c.Exterior) (a : Order c I)

/-- Enumerate jobs for roster. -/
def list : c.Roster (Nat.card I) :=
  ⟨fun i => a.2.2 ((Finite.equivFin I).symm i), a.1⟩

/-- Output after filter. -/
def output : Option (c.Roster (Nat.card I)) :=
  if a.2.1 then some a.list else none

lemma value : a.output.elim 0 (fun r => r.eval d x) = ∑ u, assess d x a u := by
  by_cases h : a.2.1
  · simp only [output, ite_eq_left h, Option.elim_some, Scale.Roster.eval, list,
      assess, audit, mul_sum]
    refine sum_congr rfl fun u _ => congrArg (_ * ·) ?_
    exact Fintype.prod_equiv (Finite.equivFin I).symm _ _ (fun _ => rfl)
  · simp [output, h, assess, audit]

/-- Planning budget before final encoding. -/
@[oom_hint] def budget (c : Scale) := toll c ⌜2000000000⌝

/-- Implement a sum over letters of a typed seed alphabet: encode/decode, convert to
optional roster. For quota it suffices to handle one scratch with nonzero assessment. -/
lemma tasks {A : Type} [Fintype A] [Bus A] [Finite (Pin A)] [Ready A]
    (order : A → Order c I)
    (short : width A ≤ budget c)
    (count : Nat.card I ≤ budget c)
    (gates : Gates order (budget c))
    (load : ∀ b x u p, assess d x (order b) u ≠ 0 →
      (∑ i, ((order b).2.2 i).uses p) ≤ c.quota) :
    ∃ t : c.Tasks, ∀ x, t.eval x = ∑ b, ∑ u, assess d x (order b) u := by
  let emit := fun z : Option A =>
    if h : z.isSome then (let a := order (z.get h); a.output) else none
  refine ⟨{
    dictionary := d
    n := Nat.card I
    small := by oom
    bits := budget c
    short := by oom
    plan := fun b => let z := dec short b; emit z
    gates := by unfold emit; wire [gates, output, list]; oom
    uses := ?_
  }, ?_⟩
  · intro bits r x p eqn nz
    change emit (dec short bits) = _ at eqn
    cases h : dec short bits with
    | none => simp [h, emit] at eqn
    | some b =>
      have out : (order b).output = some r := by simpa [h, emit] using eqn
      have ne : (∑ u, assess d x (order b) u) ≠ 0 := by
        rw [← value, out]; exact nz
      obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero ne
      have e : (order b).list = r := by
        unfold output at out
        split at out
        · exact Option.some.inj out
        · contradiction
      rw [← e]
      exact (Fintype.sum_equiv (Finite.equivFin I).symm _ _ (fun _ => rfl)).trans_le
        (load b x u p hu)
  · intro x
    exact (sum_dec short (fun z => (emit z).elim 0 (fun r => r.eval d x)) rfl).trans
      (sum_congr rfl (fun b _ => value d x (order b)))

end Order

namespace Tape

variable {A B : Type} [Fintype A] [Fintype B] (t : Tape c A) (s : Tape c B) {m : ℕ}

/-- Sum one evaluation fiber, with exponent normalization. -/
lemma account (ht : t.Before m) (hs : s.After m) (a : A) (f : c.Scratch → ℚ) (g : B → ℚ)
    (matchup : ∀ u, t.get u = a →
      f u = 2 ^ ((t.fee : ℤ) + s.fee - volume c) * g (s.get u)) :
    (∑ u ∈ univ.filter (fun u => t.get u = a), f u) = ∑ b, g b := by
  rw [← sum_fiberwise _ s.get]
  refine sum_congr rfl fun b _ => ?_
  rw [filter_filter]
  let z := 2 ^ ((t.fee : ℤ) + s.fee - volume c) * g b
  rw [sum_congr (g := fun _ => z) rfl]
  · have h := (t.join s ht hs).uniform (a, b) z
    simp only [get_join, Prod.mk.injEq, fee_join, ← sum_filter] at h
    rw [h]; dsimp only [z]
    rw [← mul_assoc, ← zpow_add₀ (by decide)]
    push_cast
    rw [show _ - (_ + _) + (_ + _ - _) = (0 : ℤ) from
      sub_add_sub_cancel _ _ _ |>.trans (sub_self _)]
    simp
  · intro u hu
    obtain ⟨_, e, h⟩ := mem_filter.mp hu
    rw [matchup _ e, h]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Tape
