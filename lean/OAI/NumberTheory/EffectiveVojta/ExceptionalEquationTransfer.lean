module

public import OAI.NumberTheory.EffectiveVojta.FinitePresentations
public import OAI.NumberTheory.EffectiveVojta.CutSolver.Properness

/-!
# Transfer of the patch and nonvanishing conditions

The quoted arity fixes the length of the internal coordinate tuple. The method
for clauses in `FinitePresentations` then applies to the equations and to the
condition that the point lies off the proposed exceptional set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open ManySortedModel CutSolver

universe u
variable {C : Type u}

namespace ManySortedModel

variable (M : ManySortedModel C) {F : Fam C} [∀ c, Field (F c)]

def eqPatch (q : M.ty (.quote EqPatch)) (β : M.ty F) (X : M.ty F.list) : Prop :=
  M.fn (.quote EqPatch ⟶ₛ F ⟶ₛ F.list ⟶ₛ .prop) (tag% "CutSolver.eqPatch")
    (fun _ q => EqPatch.Holds q) q β X

def eqPatchOff (k : M.ty (.quote Coeff)) (q : M.ty (.quote EqPatch)) (p : M.ty (.quote Poly))
    (β : M.ty F) (X : M.ty F.list) : Prop :=
  M.fn (.quote Coeff ⟶ₛ .quote EqPatch ⟶ₛ .quote Poly ⟶ₛ F ⟶ₛ F.list ⟶ₛ .prop)
    (tag% "CutSolver.Off") (fun _ k q p => Off k q p) k q p β X

end ManySortedModel

variable (F : Fam C) [∀ c, Field (F c)]

def EqPatch.shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (q : EqPatch) (β : M.ty F) (X : M.ty F.list),
        M.eqPatch (M.quote q) β X ↔ ∃ xs, M.list xs = X ∧ q.Holds β xs := by
  at_generic M =>
  rintro _ _ ⟨n, ps⟩ β X
  trans M.llength (A := F) X = (n : M.N) ∧ M.eqs (M.quote ps) β X
  · rw [here% (quote_prod ℕ (List Poly)), here% quote_nat]
    transfer
    intros; rfl
  · have h := here% (Poly.shadow_eqs F) ps β
    constructor
    · rintro ⟨hx, he⟩
      obtain ⟨xs, len, rfl⟩ := here% (exists_list F) n X hx
      exact ⟨xs, rfl, len, (h xs).mp he⟩
    · rintro ⟨xs, rfl, len, he⟩
      change xs.length = n at len
      exact ⟨len ▸ here% (length_list F) xs, (h xs).mpr he⟩

def CutSolver.Off.shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (k : Coeff) (q : EqPatch) (p : Poly)
        (β : M.ty F) (X : M.ty F.list),
        M.eqPatchOff (M.quote k) (M.quote q) (M.quote p) β X ↔
        ∃ xs, M.list xs = X ∧ Off k q p β xs := by
  at_generic M =>
  intro _ _ k q p β X
  trans M.evalCoeff (M.quote k) β = 0 ∧
    M.eqPatch (M.quote q) β X ∧ M.evalPoly (M.quote p) β X ≠ 0
  · transfer
    intros; rfl
  · rw [here% (Coeff.shadow F), here% (EqPatch.shadow F)]
    have e := here% (Poly.shadow F) p β
    constructor
    · rintro ⟨h, ⟨xs, rfl, hx⟩, hp⟩
      exact ⟨xs, rfl, h, hx, (e xs).symm.trans_ne hp⟩
    · rintro ⟨xs, rfl, h, hx, hp⟩
      exact ⟨h, ⟨xs, rfl, hx⟩, (e xs).trans_ne hp⟩

end OAI.NumberTheory.EffectiveVojta
