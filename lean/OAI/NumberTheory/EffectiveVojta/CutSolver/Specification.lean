module

public import OAI.NumberTheory.EffectiveVojta.CutSolver.Properness
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Arithmetic
public import OAI.NumberTheory.EffectiveVojta.FiniteTuples
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchCriterion

/-!
# Search for an exceptional equation and bound

The input specifies a number field, a list of patches and auxiliary data.
Acceptance implies validity and rules out counterexamples with sufficient
slack on the indicated principal open. A condition at a generic point of
one nonempty patch suffices to guarantee termination.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.CutSolver

/-- The list of patches and payloads. -/
abbrev Instance (L G : Type) := (Coeff × List (EqPatch × L)) × G

/-- A cut and a bound. -/
abbrev Answer := (ℕ × Poly) × ℕ

universe u
variable {C : Type u}

/-- Client data for the search problem. -/
structure Ctx (L G : Type) (F : Fam C) where
  β : ∀ c, F c
  xs : ∀ c, List (F c)
  slack : C → ℕ
  Bad : C → L → G → Prop

namespace Ctx

variable {L G : Type} {F : Fam C} (D : Ctx L G F)

section

variable [∀ c, Field (F c)]

/-- Guarantee about an answer, in standard semantics. -/
def Accepts (i : Instance L G) (a : Answer) : Prop :=
  ∃ q l, i.1.2[a.1.1]? = some (q, l) ∧ Valid i.1.1 q a.1.2 ∧
    ∀ c, Off i.1.1 q a.1.2 (D.β c) (D.xs c) → a.2 ≤ D.slack c →
      ¬ D.Bad c l i.2

/-- Search test (candidate is bad in a particular context). -/
def Reject (c : C) (i : Instance L G) (a : Answer) : Prop :=
  ¬ ∃ q l, i.1.2[a.1.1]? = some (q, l) ∧ Valid i.1.1 q a.1.2 ∧
    (Off i.1.1 q a.1.2 (D.β c) (D.xs c) → a.2 ≤ D.slack c → ¬ D.Bad c l i.2)

/-- Solver postcondition follows from no rejection. -/
theorem accepts [Nonempty C] (i : Instance L G) (a : Answer)
    (h : ∀ c, ¬D.Reject c i a) : D.Accepts i a := by
  simp only [Reject, not_not] at h
  obtain ⟨q, l, e, hv, -⟩ := h (Classical.arbitrary C)
  refine ⟨q, l, e, hv, fun c => ?_⟩
  obtain ⟨_, _, e', -, hc⟩ := h c
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
  exact hc

end

def iBeta (M : ManySortedModel C) : M.ty F :=
  M.fn F (tag% "CutSolver.beta") D.β

def iXs (M : ManySortedModel C) : M.ty F.list :=
  M.fn F.list (tag% "CutSolver.xs") D.xs

def iSlack (M : ManySortedModel C) : M.N :=
  M.fn .nat (tag% "CutSolver.slack") D.slack

variable [Nonempty L] [Nonempty G] [Named L] [Named G]

def iBad (M : ManySortedModel C) (l : M.ty (.quote L)) (g : M.ty (.quote G)) : Prop :=
  M.fn (.quote L ⟶ₛ .quote G ⟶ₛ .prop) (tag% "CutSolver.Bad") D.Bad l g

variable [Primcodable L] [Primcodable G] [∀ c, Field (F c)]

/-- A sufficient condition to guarantee termination. -/
def Promise (W : ManySortedModel C → Prop) (i : Instance L G) : Prop :=
  ∃ q l, (q, l) ∈ i.1.2 ∧
  ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (X : Scheme.{0}) (_ : IrreducibleSpace X)
    (π : X ⟶ Sp K) (_ : LocallyOfFiniteType π)
    (P : Patch π) (α : K),
    i.1.1.Represents α ∧ q.Encodes α P ∧ (P.U : Set X).Nonempty ∧
    ∀ (M : ManySortedModel C) [M.Basic] [M.FieldLaws F], W M →
    ∀ [Algebra K (M.ty F)] (x : X.pt (M.ty F)),
      π.pt x = Sp.pt (algebraMap K (M.ty F)) →
      x.support = genericPoint X → x.support ∈ P.U →
      algebraMap K (M.ty F) α = D.iBeta M →
      M.list (P.coord x) = D.iXs M →
      (∀ n : ℕ, (n : M.N) ≤ D.iSlack M) →
      ¬ D.iBad M (M.quote l) (M.quote i.2)

/-- Target for request preparation, given an event for `W` (and suitable sorts). -/
abbrev Ready (W : ManySortedModel C → Prop) :=
  ManySortedModel.Request (D.Promise W) D.Reject

end Ctx

end OAI.NumberTheory.EffectiveVojta.CutSolver
