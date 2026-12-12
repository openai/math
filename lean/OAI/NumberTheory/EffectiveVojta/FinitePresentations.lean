module

public import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.PresentationSymbols
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuotationTransfer

/-!
# Interpreting finite presentations

Evaluation of a quoted polynomial agrees with evaluation in the interpreted field.
For recipes, the fixed arities force the internal lists of witnesses and outputs
to have standard length. These compatibility results are uniform in the codes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open ManySortedModel
universe u

variable {C : Type u} (F : Fam C) [∀ c, Field (F c)]

def Coeff.shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (q : Coeff) (β : M.ty F),
        M.evalCoeff (M.quote q) β = q.eval β := by
  at_generic M =>
  intro _ _ q β
  induction q with
  | nil =>
    rw [here% (quote_nil RatCode), eval_nil]
    transfer
    intros; exact eval_nil ..
  | cons r q ih =>
    obtain ⟨i, n⟩ := r
    rw [here% (quote_cons RatCode), here% (quote_prod ℤ ℕ),
      here% quote_int, here% quote_nat, eval_cons, ← ih]
    change _ = (i : M.ty F) / (n : M.ty F) + _
    rw [← M.ofInt_intCast (A := F), ← M.ofNat_natCast (A := F)]
    generalize M.quote q = Q
    transfer
    intros; exact eval_cons ..

namespace Poly

def varsEval {K : Type} [Field K] (l : List ℕ) (xs : List K) : K :=
  (l.map fun i => xs[i]?.getD 0).prod

def vars_shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (l : List ℕ) (xs : List (M.ty F)),
        M.fn (Fam.quote (List ℕ) ⟶ₛ F.list ⟶ₛ F) (tag% "geo.varsEval")
          (fun c => varsEval (K := F c)) (M.quote l) (M.list xs) = varsEval l xs := by
  at_generic M =>
  intro _ _ l xs
  induction l with
  | nil =>
    have : varsEval [] xs = 1 := by simp [varsEval]
    rw [here% (quote_nil ℕ), this]
    transfer
    simp [varsEval]
  | cons i l ih =>
    have : varsEval (i :: l) xs = xs.getD i 0 * varsEval l xs := by
      simp [varsEval, List.getD]
    rw [here% (quote_cons ℕ), here% quote_nat, this, ← ih, ← here% (getD_list F)]
    transfer
    simp [varsEval, List.getD]

def shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (p : Poly) (β : M.ty F) (xs : List (M.ty F)),
        M.evalPoly (M.quote p) β (M.list xs) = p.eval β xs := by
  at_generic M =>
  intro _ _ p β xs
  induction p with
  | nil =>
    rw [here% (quote_nil (List ℕ × Coeff)), eval_nil]
    transfer
    intros; exact eval_nil ..
  | cons z p ih =>
    obtain ⟨l, q⟩ := z
    rw [here% (quote_cons (List ℕ × Coeff)), here% (quote_prod (List ℕ) Coeff),
      eval_cons, ← ih]
    change _ = q.eval β * varsEval l xs + _
    rw [← here% (Coeff.shadow F), ← here% (vars_shadow F)]
    generalize M.quote p = P
    transfer
    intros; exact eval_cons ..

def vals {K : Type} [Field K] (ps : List Poly) (β : K) (xs : List K) : List K :=
  ps.map (Poly.eval · β xs)

end Poly

variable {F} in
def ManySortedModel.evals (M : ManySortedModel C) (ps : M.ty (Fam.quote (List Poly))) (β : M.ty F)
    (xs : M.ty F.list) : M.ty F.list :=
  M.fn (Fam.quote (List Poly) ⟶ₛ F ⟶ₛ F.list ⟶ₛ F.list) (tag% "geo.evals")
    (fun _ => Poly.vals) ps β xs

namespace Poly

def vals_shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (ps : List Poly) (β : M.ty F) (xs : List (M.ty F)),
        M.evals (M.quote ps) β (M.list xs) =
          M.list (vals ps β xs) := by
  at_generic M =>
  intro _ _ ps β xs
  induction ps with
  | nil =>
    change _ = M.list []
    rw [here% (quote_nil Poly), list_nil]
    transfer
    intros; rfl
  | cons p ps ih =>
    change _ = M.list (p.eval β xs :: vals ps β xs)
    rw [here% (quote_cons Poly), list_cons, ← ih, ← here% (Poly.shadow F)]
    transfer
    intros; rfl

/-- Test arbitrary external predicates on polynomials in a quoted list. -/
def forall_mem_quote :
    Event fun M : ManySortedModel C =>
      ∀ ps : List Poly, ∀ T : M.ty (Fam.quote Poly) → Prop,
        (∀ p, M.lmem p (M.quote ps) → T p) ↔
        ∀ p ∈ ps, T (M.quote p) := by
  at_generic M =>
  have h := here% (mem_quote Poly)
  intro ps T
  constructor
  · intro g p hp
    exact g _ ((h _ ps).mpr ⟨p, hp, rfl⟩)
  · intro g p hp
    obtain ⟨q, hq, rfl⟩ := (h _ _).mp hp
    exact g q hq

def shadow_eqs :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (ps : List Poly) (β : M.ty F) (xs : List (M.ty F)),
        M.eqs (M.quote ps) β (M.list xs) ↔
        ∀ p ∈ ps, p.eval β xs = 0 := by
  at_generic M =>
  intro _ _ ps β xs
  trans ∀ p,
      M.lmem (A := Fam.quote Poly) p (M.quote ps) →
      M.evalPoly p β (M.list xs) = 0
  · transfer
    intros; rfl
  · rw [here% forall_mem_quote]
    have e := here% (Poly.shadow F)
    simp only [e]

end Poly

variable {F} in
def ManySortedModel.evalClause (M : ManySortedModel C) (d : M.ty (Fam.quote Clause)) (β : M.ty F)
    (xs zs : M.ty F.list) : Prop :=
  M.fn (Fam.quote Clause ⟶ₛ F ⟶ₛ F.list ⟶ₛ F.list ⟶ₛ Fam.prop) (tag% "geo.evalClause")
    (fun _ d β xs zs => zs ∈ Clause.eval d β xs) d β xs zs

namespace Clause

/-- Existential quantifier over the auxiliary tuple. -/
def exists_iff :
    Event fun M : ManySortedModel C =>
      ∀ (n : ℕ) (P : M.ty F.list → Prop),
        (∃ Y, M.llength (A := F) Y = (n : M.N) ∧ P Y) ↔
          ∃ ys, ys.length = n ∧ P (M.list ys) := by
  at_generic M =>
  intro n P
  constructor
  · rintro ⟨Y, h, hY⟩
    obtain ⟨ys, len, rfl⟩ := here% (exists_list F) n Y h
    exact ⟨ys, len, hY⟩
  · rintro ⟨ys, rfl, h⟩
    exact ⟨M.list ys, here% (length_list F) ys, h⟩

set_option synthInstance.maxSize 2048 in -- ValidCode instance tree
def shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (d : Clause) (β : M.ty F)
          (xs : List (M.ty F)) (Z : M.ty F.list),
        M.evalClause (M.quote d) β (M.list xs) Z ↔
        ∃ zs ∈ d.eval β xs, Z = M.list zs := by
  at_generic M =>
  rintro _ _ ⟨n, es, ne, out⟩ β xs Z
  let app := M.lappend (M.list xs)
  trans ∃ Y,
      M.llength (A := F) Y = (n : M.N) ∧
      M.eqs (M.quote es) β (app Y) ∧
      (∀ p,
        M.lmem (A := Fam.quote Poly) p (M.quote ne) →
        M.evalPoly p β (app Y) ≠ 0) ∧
      Z = M.evals (M.quote out) β (app Y)
  · rw [here% (quote_prod ℕ (List Poly × List Poly × List Poly)),
      here% (quote_prod (List Poly) (List Poly × List Poly)),
      here% (quote_prod (List Poly) (List Poly)), here% quote_nat]
    unfold app
    transfer
    intros; rfl
  · rw [here% (exists_iff F)]
    have a := here% (append_list F)
    have e := here% (Poly.shadow_eqs F)
    have m := here% Poly.forall_mem_quote
    have p := here% (Poly.shadow F)
    have o := here% (Poly.vals_shadow F)
    simp only [app, a, e, m, p, o]
    -- unpack RHS
    constructor
    · rintro ⟨ys, len, eqs, neqs, hz⟩
      exact ⟨_, ⟨ys, len, eqs, neqs, rfl⟩, hz⟩
    · rintro ⟨_, ⟨ys, len, eqs, neqs, rfl⟩, hz⟩
      exact ⟨ys, len, eqs, neqs, hz⟩

end Clause

set_option synthInstance.maxSize 2048 in -- ValidCode instance tree
def Recipe.shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (r : Recipe) (β : M.ty F)
          (xs : List (M.ty F)) (Z : M.ty F.list),
        M.evalRecipe (M.quote r) β (M.list xs) Z ↔
        ∃ zs ∈ r.eval β xs, Z = M.list zs := by
  at_generic M =>
  intro _ _ r β xs Z
  trans ∃ d,
      M.lmem (A := Fam.quote Clause) d (M.quote r) ∧
      M.evalClause d β (M.list xs) Z
  · transfer
    intros; rfl
  · have m := here% (mem_quote Clause)
    have h := here% (Clause.shadow F)
    constructor
    · rintro ⟨D, hd, hz⟩
      obtain ⟨d, hd₀, rfl⟩ := (m D r).mp hd
      obtain ⟨zs, hd', rfl⟩ := (h d _ _ _).mp hz
      exact ⟨zs, ⟨d, hd₀, hd'⟩, rfl⟩
    · rintro ⟨zs, ⟨d, hd, hd'⟩, rfl⟩
      exact ⟨M.quote d, (m _ _).mpr ⟨d, hd, rfl⟩,
        (h d _ _ _).mpr ⟨zs, hd', rfl⟩⟩

end OAI.NumberTheory.EffectiveVojta
