module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCable

/-!
# Microscopic rate systems through epochs

Here we just allow any predicate on a frozen inventory,
guaranteed after entering an epoch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Filter

structure Micron where
  /-- Appropriate speeds through a regime. -/
  fast {I : Type} : UFrame I → Face → (I → Sigils) → Prop
  around {I : Type} {U : UFrame I} {d : Deck U} {F} :
    d.Under F → ∀ᶠ i in U.f, fast (d.epoch.inn i) F (fun j => (d.tray j).sigils)

/-- Recordwise cable. -/
abbrev TimesCable {I J : Type} {U : UFrame I} {V : UFrame J}
    (_ : U.Branch V) (P Q : Script) := (P.theme I).Cable (Q.theme J)

namespace Micron

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {P Q : Script}

abbrev Link (b : U.Branch V) (r : TimesCable b P Q)
    (a : I → Sigils) (m : (P.theme I).Records) (n : (Q.theme J).Records) :=
  ∀ᶠ i in U.f, (r.line i).On (a i) (m.plan i) n.plan

/-- Lift at a pointwise motion, before advancing the year. -/
lemma lift {r : TimesCable (.id U) P Q}
    (h : r.Works (.id U)) (a : I → Sigils) (m : (P.theme I).Records) :
    ∃ n, Link (.id U) r a m n := by

  classical
  let q (i w) := Classical.epsilon ((r.line i).rel w (m.plan i w))
  let n : (Q.theme I).Records := fun i => { (default : Q.Record) with plan := fun w => q i w i }
  refine ⟨n, Eventually.mono h ?_⟩
  intro i hi w _
  have hh : (r.line i).rel w (m.plan i w) (q i w) :=
    Classical.epsilon_spec (hi.lifts ..)
  refine hi.congr ?_ hh
  change ∀ᶠ j in (pure i : Filter I), q i w j = q j w j
  exact eventually_pure.mpr rfl

end Micron
end OAI.NumberTheory.Langlands.ArithmeticShtukas
