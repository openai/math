module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Service
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Pantry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Potential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short

/-!
# Machine potentials and primary potentials

Access on eligible puncture sets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec Abelian Ports _root_.CategoryTheory CategoryTheory Common P3 Depth Vol
open Relative OpenPort

variable (B : Basin)

/-- Pair of a projected summand (expanded mask). -/
abbrev selected (A : Primary) (b : Tx A.obj A.obj) (S : Finset Nat.Primes)
    (hs : Guarded S) (he : Entry S A) (hb : stack b b = b) :=
  ((analytic B S hs).obj ⟨A, he⟩).mask _ (act_sq _ ⟨A, he⟩ hb)

lemma machine_potential (A : Primary) (b : Tx A.obj A.obj)
    (S : Finset Nat.Primes) (hs : Guarded S) (he : Entry S A) (hb : stack b b = b) :
    (machine B).potential A b S = Relative.potential (selected B A b S hs he hb) := by
  rw [Machine.potential, dite_eq_left ⟨hs, he, hb⟩]
  exact potential_eq B.toContext (selected B A b S hs he hb)
    ((analytic_ready _ _ _).strict_mask (act_mem _ _ _) _)

lemma machine_potential_eye (A : Primary)
    (S : Finset Nat.Primes) (hs : Guarded S) (he : Entry S A) :
    (machine B).potential A (eye A.obj) S =
      Relative.potential ((analytic B S hs).obj ⟨A, he⟩) := by
  rw [machine_potential _ _ _ _ hs he (stack_eye _)]
  have h : act (analytic B S hs) ⟨A,he⟩ ⟨A,he⟩ (eye A.obj) = 𝟙 _ := act_id _ _
  simp only [selected, h, Paired.Pair.mask_id]

lemma order_eq (S : Finset Nat.Primes) (hs : Guarded S)
    (Y : GS ℚ) [Y.IsSplitSemiAV] (he : Entry S Y.primary)
    (b : Y.spec.Coeff) (hb : IsIdempotentElem b) :
    pantry.order (machine B) S hs Y.spec (pantry_valid Y) he b hb =
      promote (machine B).D (sheet B hs he (hb.map (coeffEquiv Y))) := by
  rfl

/-- Lifting the external summand corresponds to the internal Gact lift. -/
lemma orderBloch_eq (S : Finset Nat.Primes) (hs : Guarded S)
    (A : AV ℚ) (he : Entry S A.G.primary)
    (b : A.spec.Coeff) (hb : IsIdempotentElem b) :
    pantry.orderBloch (machine B) S hs A.spec A.spec_isAV he b hb =
      promote (machine B).D (markedSheet B A hs he
        (hb.map (coeffEquiv A.toGS))) := by
  refine (order_eq _ S hs A.G he _ (hb.map
    (pantry.lift A.spec A.spec_isAV))).trans ?_
  simp only [lift_eq A b, markedSheet]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
