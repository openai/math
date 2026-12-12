module

public import OAI.NumberTheory.EffectiveVojta.Poly.PrimitiveRecursion
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogenization of polynomial codes

Pad every monomial by the chosen variable to make its degree uniform.
One more factor of that variable includes the affine patch complement
in the zero locus.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Poly

open Primrec

/-- Maximum syntactic degree. -/
def maxLength (p : Poly) : ℕ :=
  p.foldr (fun z d => max z.1.length d) 0

def pad (p : Poly) (i : ℕ) : Poly :=
  p.map fun z => (z.1 ++ List.replicate (p.maxLength - z.1.length) i, z.2)

/-- Equation on chart i plus the complement. -/
def homogenizeAndExtend (p : Poly) (i : ℕ) : Poly :=
  (p.pad i).mulX i

private lemma primrec_replicate : Primrec₂ (@List.replicate ℕ) := by
  have : Primrec fun q : ℕ × ℕ => (List.range q.1).map (fun _ => q.2) :=
    (list_range.comp fst).list_map (.mk (snd.comp fst))
  exact .mk (this.of_eq fun _ => by simp only [List.map_const', List.length_range])

lemma primrec_maxLength : Primrec maxLength :=
  list_foldr (h := fun (_ : Poly) (t : (List ℕ × Coeff) × ℕ) => max t.1.1.length t.2) .id
    (const 0) (.mk (nat_max.comp (list_length.comp (fst.comp (fst.comp snd))) (snd.comp snd)))

lemma primrec_pad : Primrec₂ pad :=
  .mk (fst.list_map (.mk (pair (list_append.comp (fst.comp snd)
    (primrec_replicate.comp (nat_sub.comp (primrec_maxLength.comp (fst.comp fst))
      (list_length.comp (fst.comp snd))) (snd.comp fst))) (snd.comp snd))))

theorem primrec_homogenizeAndExtend : Primrec₂ homogenizeAndExtend :=
  primrec_mulX.comp₂ primrec_pad .right

lemma le_maxLength {p : Poly} {z : List ℕ × Coeff} (h : z ∈ p) :
    z.1.length ≤ p.maxLength := by
  induction p with
  | nil => cases h
  | cons z' p ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

open MvPolynomial

variable {F : Type} [Field F]

private lemma homogeneous_prod (n : ℕ) (l : List ℕ) :
    (l.map fun i => if h : i < n then (MvPolynomial.X ⟨i, h⟩ : MvPolynomial (Fin n) F)
      else 0).prod.IsHomogeneous l.length := by
  induction l with
  | nil => exact isHomogeneous_one _ _
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    apply IsHomogeneous.mul _ ih
    split
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _

lemma homogeneous_of_lengths (p : Poly) (α : F) (n d : ℕ)
    (h : ∀ z ∈ p, z.1.length = d) : (p.val α n).IsHomogeneous d := by
  induction p with
  | nil => exact isHomogeneous_zero _ _ _
  | cons z p ih =>
    rw [List.forall_mem_cons] at h
    rw [val, OAI.NumberTheory.Transcendence.Effective.decodePoly, List.map_cons, List.sum_cons]
    apply IsHomogeneous.add _ (ih h.2)
    rw [← h.1]
    exact (homogeneous_prod _ _).C_mul _

theorem homogeneous_homogenizeAndExtend (p : Poly) (i : ℕ) (α : F) (n : ℕ) :
    ((p.homogenizeAndExtend i).val α n).IsHomogeneous (p.maxLength + 1) := by
  apply homogeneous_of_lengths
  rw [homogenizeAndExtend, mulX, pad, List.forall_mem_map, List.forall_mem_map]
  intro z hz
  simp [← add_assoc, Nat.add_sub_of_le (le_maxLength hz)]

variable {n : ℕ} {u : Fin n → F} {i : Fin n}

theorem eval_homogenizeAndExtend_of_zero (p : Poly) (β : F) (hi : u i = 0) :
    (p.homogenizeAndExtend i).eval β (List.ofFn u) = 0 := by
  simp [homogenizeAndExtend, eval_mulX, hi]

theorem eval_homogenizeAndExtend_of_one (p : Poly) (β : F) (hi : u i = 1) :
    (p.homogenizeAndExtend i).eval β (List.ofFn u) = p.eval β (List.ofFn u) := by
  rw [homogenizeAndExtend, eval_mulX]
  simp [pad, Poly.eval, hi, Function.comp_def]

end OAI.NumberTheory.EffectiveVojta.Poly
