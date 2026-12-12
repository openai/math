module

public import OAI.NumberTheory.EffectiveVojta.PolynomialCodes
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.PrimitiveElement
import OAI.NumberTheory.Transcendence.Eff.External

/-!
# Coverage and correctness of polynomial codes

Every number field admits a coded presentation using a primitive element.
For any such presentation, taking a root of the defining polynomial is
precisely choosing a structural map; the multivariate codes cover all
polynomials; and computing on codes agrees with the usual evaluation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

variable {K F : Type} [Field K] [Field F]

namespace Coeff

open IntermediateField Polynomial

theorem val_surjective : Function.Surjective Coeff.val :=
  OAI.NumberTheory.Transcendence.Effective.surjective_decodeCoeff

theorem val_nil : Coeff.val [] = 0 := rfl

theorem val_cons (r : RatCode) (q : Coeff) :
    Coeff.val (r :: q) = C r.val + X * q.val := rfl

theorem eval_nil (β : F) : Coeff.eval [] β = 0 := rfl

theorem eval_cons (r : RatCode) (q : Coeff) (β : F) :
    Coeff.eval (r :: q) β = r.1 / (r.2 : F) + β * q.eval β := rfl

theorem eval_eq [CharZero F] (q : Coeff) (β : F) :
    q.eval β = Polynomial.aeval β q.val := by
  induction q with
  | nil => rw [eval_nil, val_nil, map_zero]
  | cons r q ih =>
    rw [eval_cons, val_cons, map_add, aeval_C, map_mul, aeval_X, ih]
    simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat, map_div₀,
      map_intCast, map_natCast]

theorem map_eval (q : Coeff) (f : K →+* F) (α : K) :
    f (q.eval α) = q.eval (f α) := by
  induction q with
  | nil => rw [eval_nil, eval_nil, map_zero]
  | cons r q ih =>
    rw [eval_cons, eval_cons, map_add, map_mul, map_div₀, map_intCast, map_natCast, ih]

theorem natDegree_le (q : Coeff) : q.val.natDegree ≤ q.length := by
  induction q with
  | nil => simp [val_nil]
  | cons r q ih =>
    rw [val_cons, List.length_cons, add_comm _ 1]
    exact natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (add_le_add (by simp) ih))

theorem exists_represents (K : Type) [Field K] [NumberField K] :
    ∃ α : K, ∃ q : Coeff, q.Represents α := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨q, hq⟩ := Coeff.val_surjective (minpoly ℚ α)
  exact ⟨α, q, hq, hα⟩

variable {q : Coeff} {α : K}

namespace Represents

theorem eval_map [CharZero K] (h : q.Represents α) (f : K →+* F) :
    q.eval (f α) = 0 := by
  rw [← Coeff.map_eval, Coeff.eval_eq, h.1, minpoly.aeval, map_zero]

variable [NumberField K]

theorem eval_surjective (h : q.Represents α) :
    Function.Surjective (Coeff.eval · α) := by
  intro x
  have hx : x ∈ (Polynomial.aeval α : ℚ[X] →ₐ[ℚ] K).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, ← adjoin_toSubalgebra, h.2]
    trivial
  obtain ⟨p, hp⟩ := hx
  obtain ⟨p', rfl⟩ := Coeff.val_surjective p
  exact ⟨p', (Coeff.eval_eq ..).trans hp⟩

theorem finrank_le (h : q.Represents α) : Module.finrank ℚ K ≤ q.length := by
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ α).mp h.2, ← h.1]
  exact q.natDegree_le

theorem lift [CharZero F] (h : q.Represents α) (β : F) (hβ : q.eval β = 0) :
    ∃ f : K →+* F, f α = β := by
  have hα : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral _
  let i : K →ₐ[ℚ] ℚ⟮α⟯ :=
    (AlgHom.id ℚ K).codRestrict ℚ⟮α⟯.toSubalgebra (by rw [h.2]; intro; trivial)
  rw [Coeff.eval_eq, h.1] at hβ
  let b : {x // x ∈ (minpoly ℚ α).aroots F} :=
    ⟨β, mem_aroots.mpr ⟨minpoly.ne_zero hα, hβ⟩⟩
  exact ⟨(((algHomAdjoinIntegralEquiv ℚ hα).symm b).comp i).toRingHom,
    algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hα b⟩

end Represents
end Coeff

namespace Poly

open MvPolynomial

theorem val_surjective [NumberField K] {q : Coeff} {α : K}
    (h : q.Represents α) (n : ℕ) :
    Function.Surjective (Poly.val · α n) :=
  OAI.NumberTheory.Transcendence.Effective.surjective_decodePoly _ _ h.eval_surjective

theorem eval_ofFn' {n : ℕ} (p : Poly) (α : K) (f : K →+* F) (x : Fin n → F) :
    p.eval (f α) (List.ofFn x) = MvPolynomial.eval₂ f x (p.val α n) := by
  change _ = eval₂Hom _ _ _
  rw [Poly.eval, Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly, map_list_sum, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun z _ => ?_
  rw [Function.comp_apply, map_mul, eval₂Hom_C, Coeff.map_eval,
    map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  rw [List.getElem?_ofFn, Function.comp_apply]
  split <;> simp

theorem eval_ofFn [Algebra K F] {n : ℕ} (p : Poly) (α : K) (x : Fin n → F) :
    p.eval (algebraMap K F α) (List.ofFn x) = MvPolynomial.aeval x (p.val α n) :=
  p.eval_ofFn' ..

theorem eval_nil (β : F) (xs : List F) : Poly.eval [] β xs = 0 := by
  simp [Poly.eval]

theorem eval_cons (z : List ℕ × Coeff) (p : Poly) (β : F) (xs : List F) :
    Poly.eval (z :: p) β xs =
     z.2.eval β * (z.1.map (fun i => xs[i]?.getD 0)).prod + p.eval β xs := by
  simp [Poly.eval]

def X (i : ℕ) : Poly := [([i], [(1, 1)])]

theorem eval_X (i : ℕ) (β : F) (xs : List F) :
    (X i).eval β xs = xs[i]?.getD 0 := by
  simp [X, Poly.eval, Coeff.eval]

def X_minus_one (i : ℕ) : Poly := X i ++ [([], [(-1, 1)])]

theorem eval_X_minus_one (i : ℕ) (β : F) (xs : List F) :
    (X_minus_one i).eval β xs = xs[i]?.getD 0 - 1 := by
  simp [X_minus_one, X, Poly.eval, Coeff.eval, sub_eq_add_neg]

/-- Move variables to the final block of inputs. -/
def offset (p : Poly) (n : ℕ) : Poly :=
  p.map fun z => (z.1.map (n + ·), z.2)

theorem eval_offset (p : Poly) (β : F) (xs ys : List F) :
    (p.offset xs.length).eval β (xs ++ ys) = p.eval β ys := by
  simp [offset, Poly.eval, Function.comp_def, List.getElem?_append]

def projs (n : ℕ) : List Poly := (List.range n).map X

theorem eval_projs (xs : List F) (β : F) :
    (projs xs.length).map (Poly.eval · β xs) = xs := by
  refine List.ext_getElem (by simp [projs]) ?_
  intro i _ hi
  simp [projs, eval_X, hi]

end Poly

end OAI.NumberTheory.EffectiveVojta
