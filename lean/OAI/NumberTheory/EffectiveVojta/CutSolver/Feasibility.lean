module

public import OAI.NumberTheory.EffectiveVojta.CutSolver.Specification
public import OAI.NumberTheory.EffectiveVojta.ExceptionalEquationTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.AlgebraicClosure

/-!
# Rejection of feasible exceptional equations

Suppose a patch contains a point outside the proposed zero locus over every
algebraically closed extension of ℚ. Transfer to the interpreted algebraic closure
then establishes validity of the equation internally. Rejection therefore yields
a counterexample with the required slack, uniformly in the input codes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
open ManySortedModel

universe u
variable {C : Type u}

/-- Hypothesis ensuring shadows see this cut as valid. -/
def Feasible (k : Coeff) (q : EqPatch) (p : Poly) : Prop :=
  ∀ (T : Type) [Field T] [CharZero T] [IsAlgClosed T],
    ∃ β : T, ∃ xs, Off k q p β xs

/-- Indexing a quoted list at a standard index. -/
def quotedRow (A : Type) [Primcodable A] [Nonempty A] [Named A] [ValidCode C A] :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] (rows : List A) (j : ℕ) (a : A),
        rows[j]? = some a →
        (j : M.N) < M.llength (A := .quote A) (M.quote rows) ∧
        M.lgetD (A := .quote A) (M.quote rows) j (M.quote a) = M.quote a := by
  at_generic M =>
  intro _ rows j a ha
  rw [here% (quote_list A), here% (length_list (.quote A)),
    here% (getD_list (.quote A))]
  constructor
  · rw [List.length_map]
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp ha
    exact Nat.cast_lt.mpr h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, ha]; rfl

variable {L G : Type} {F : Fam C} [∀ c, Field (F c)] (D : Ctx L G F)

/-- Interpretation over a standard context at a valid cut. -/
theorem reject_at (c : C) (k : Coeff) (rows : List (EqPatch × L)) (g : G)
    (j : ℕ) (q : EqPatch) (l : L) (p : Poly) (n : ℕ)
    (h : j < rows.length ∧ rows.getD j (q, l) = (q, l)) (hv : Valid k q p) :
    D.Reject c ((k, rows), g) ((j, p), n) ↔
    Off k q p (D.β c) (D.xs c) ∧ n ≤ D.slack c ∧ D.Bad c l g := by
  have e : rows[j]? = some (q, l) := by
    refine List.getElem?_eq_some_iff.mpr ⟨h.1, ?_⟩
    have hg := h.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1] at hg
    exact hg
  simp [Reject, e, hv]

variable [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G]

/-- Interpretation of rejection at feasible candidates. -/
def Reliable (M : ManySortedModel C) : Prop :=
  ∃ (_ : M.Basic) (_ : M.FieldLaws F),
  Function.Injective (M.list (A := F)) ∧
  ∀ (k : Coeff) (rows : List (EqPatch × L)) (g : G)
    (j : ℕ) (q : EqPatch) (l : L) (p : Poly) (n : ℕ),
    rows[j]? = some (q, l) → Feasible k q p →
    (M.test D.Reject ((k, rows), g) ((j, p), n) ↔
      (∃ xs, M.list xs = D.iXs M ∧ Off k q p (D.iBeta M) xs) ∧
      (n : M.N) ≤ D.iSlack M ∧ D.iBad M (M.quote l) (M.quote g))

variable [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G]

set_option synthInstance.maxSize 2048 in -- ValidCode instance tree
def reliable : Event D.Reliable := by
  let T : Fam C := ⟨tag% "CutSolver.algcl", fun _ => AlgebraicClosure ℚ, fun _ => inferInstance⟩
  at_generic M =>
  have hb := here% (basic C)
  have hf := here% (fieldLaws F)
  refine ⟨hb, hf, here% (list_injective F), ?_⟩
  intro k rows g j q l p n e feasible
  have hv : ∃ β : M.ty T, ∃ X, M.eqPatchOff (M.quote k) (M.quote q) (M.quote p) β X := by
    have ht := here% (fieldLaws T)
    have := here% (isAlgClosed T)
    obtain ⟨β, xs, ho⟩ := feasible (M.ty T)
    exact ⟨β, M.list xs, (here% (Off.shadow T) k q p β _).mpr ⟨xs, rfl, ho⟩⟩
  have idx := here% (quotedRow (EqPatch × L)) rows j _ e
  rw [here% (quote_prod EqPatch L)] at idx
  rw [← here% (Off.shadow F)]
  unfold test
  rw [here% (quote_prod (Coeff × List (EqPatch × L)) G),
    here% (quote_prod Coeff (List (EqPatch × L))),
    here% (quote_prod (ℕ × Poly) ℕ), here% (quote_prod ℕ Poly),
    here% quote_nat, here% quote_nat]
  revert idx hv
  transfer
  intros; apply reject_at <;> assumption

end OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
