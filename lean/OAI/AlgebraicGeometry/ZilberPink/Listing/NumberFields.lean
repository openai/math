module

public import OAI.AlgebraicGeometry.ZilberPink.Codes
import OAI.AlgebraicGeometry.ZilberPink.Listing.Formula
import OAI.NumberTheory.Transcendence.Eff.StandardCode
import OAI.NumberTheory.Transcendence.Eff.PolyDiv

/-!
# Equations over number fields

A power basis of a number field and a distinguished complex embedding
specify algebraic coefficients. The computable translation proved here
takes equations in this representation to the formula codes of
`OptimalListing`. Composing it with the listing algorithm gives the
input convention of Theorem 1.2.

See also the conventions in
`OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers`.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing.NumberInput

open OAI.NumberTheory.Transcendence Effective Analytic
open _root_.AlgebraicGeometry.PSpace

/-! ## Statement -/

@[expose] public section

/-- As elsewhere: a rational is coded by a pair (integer numerator,
natural denominator); denominator zero decodes to zero.

Polynomials in one variable over ℚ are given low degree first. -/
abbrev Power := List RatCode

/-- Dense polynomial (e.g., minimal polynomial); open rectangle
(left edge, right edge, bottom, top). -/
abbrev Primitive := Power × RatCode × RatCode × RatCode × RatCode

def inRectangle (p : Primitive) (z : ℂ) : Prop :=
  (decodeRat p.2.1 : ℝ) < z.re ∧ z.re < decodeRat p.2.2.1 ∧
    (decodeRat p.2.2.2.1 : ℝ) < z.im ∧ z.im < decodeRat p.2.2.2.2

/-- Specifies θ by nonzero polynomial and isolating rectangle.
(So also works without minimality.) -/
def Valid (p : Primitive) (θ : qbar) : Prop :=
  decodeCoeff p.1 ≠ 0 ∧
  ∀ z : ℂ, Polynomial.aeval z (decodeCoeff p.1) = 0 ∧ inRectangle p z ↔ z = θ

/-- A formula as in `FormulaCode` (disjunctive normal form,
list of (monomial,coefficient) pairs, etc.), with each
coefficient given as a polynomial to evaluate at θ (i.e.,
power-basis coordinates; even no restriction on length). -/
abbrev Formula := List (List (PolyCode Power × Bool))

def value (θ : qbar) (a : Power) : qbar := Polynomial.aeval θ (decodeCoeff a)

def projective (n : ℕ) (θ : qbar) (φ : Formula) : Set (CP (Fin n)) :=
  {p | ∃ x : Fin n → ℂ,
    (∃ c ∈ φ, ∀ t ∈ c, MvPolynomial.aeval x (decodePoly (value θ) n t.1) = 0 ↔ t.2 = true) ∧
    FormulaCode.Normalized x ∧ Rep p x}

def Adapter : Prop :=
  ∀ n, ∃ f : (Primitive × Formula) → FormulaCode, Computable f ∧
    ∀ x θ, Valid x.1 θ → (f x).projective n = projective n θ x.2

end

/-! ## Proof -/

open Classical Polynomial

private def roots (p : Primitive) : Finset qbar :=
  ((decodeCoeff p.1).aroots qbar).toFinset.filter fun x => inRectangle p x

private def read (p : Primitive) : qbar := (roots p).sum id

@[local effect]
private lemma eff_box : Eff (fun p (x : qbar) => inRectangle p x) := by
  eff_intro p x
  unfold inRectangle
  eff_apply esa.decide
  esa_eff

@[local effect]
private lemma eff_read : Eff read := by
  eff_intro p
  unfold read roots
  eff

private lemma read_eq {p : Primitive} {θ : qbar} (h : Valid p θ) : read p = θ := by
  have : roots p = {θ} := by
    ext x
    simp only [roots, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots,
      and_iff_right h.1, Finset.mem_singleton]
    have e := h.2 (qbar.val x)
    rw [aeval_algHom_apply, map_eq_zero] at e
    exact e.trans Subtype.val_injective.eq_iff
  rw [read, this, Finset.sum_singleton]
  rfl

private def target (n) (x : Primitive × Formula) : Form (Fin n) :=
  x.2.map (List.map (fun t => (decodePoly (value (read x.1)) n t.1, t.2)))

private lemma target_eq {n} {x : Primitive × Formula} {o} (e : parse n o = target n x)
    {θ} (h : Valid x.1 θ) : o.projective n = projective n θ x.2 := by
  rw [FormulaCode.projective, affine_parse, e, target, read_eq h]
  ext
  simp only [projective, variety, Set.mem_ofPred_eq]
  refine exists_congr fun z => and_congr_left' ?_
  constructor
  · rintro ⟨_,m,t⟩
    obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
    exact ⟨c,u,List.forall_mem_map.mp t⟩
  · rintro ⟨c,m,t⟩
    exact ⟨_, List.mem_map_of_mem m, List.forall_mem_map.mpr t⟩

public theorem adapter : Adapter := by
  intro n
  obtain ⟨f,c,e⟩ : ∃ f : (Primitive × Formula) → FormulaCode,
      Computable f ∧ ∀ x, parse n (f x) = target n x := by
    apply (can_iff_computable (Spec := fun x o => parse n o = target n x)).mp
    eff_intro x
    eff_search
    · exact parse_surj n _
    · eff
    · unfold parse target value
      eff
  exact ⟨f,c,fun x _ => target_eq (e x)⟩

end OAI.AlgebraicGeometry.ZilberPink.Listing.NumberInput
