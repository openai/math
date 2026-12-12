module

public import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
public import Mathlib.Computability.Primrec.List

/-!
# Primitive recursive operations on polynomial codes

These are used to compile finite presentation data. In particular,
`offset` and `trunc` allow applying formulas that take blocks of arguments.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Poly

open Primrec

theorem primrec_X : Primrec X :=
  list_cons.comp (pair (list_cons.comp .id (const [])) (const _)) (const [])

theorem primrec_X_minus_one : Primrec X_minus_one :=
  list_append.comp primrec_X (const _)

theorem primrec_projs : Primrec projs :=
  list_range.list_map (primrec_X.comp₂ .right)

theorem primrec_offset : Primrec₂ offset :=
  .mk (fst.list_map (.mk (pair
    ((fst.comp snd).list_map (.mk (nat_add.comp (snd.comp (fst.comp fst)) snd)))
    (snd.comp snd))))

variable {F : Type} [Field F]

def add (p q : Poly) : Poly := p ++ q

theorem primrec_add : Primrec₂ add := list_append

theorem eval_add (p q : Poly) (β : F) (xs : List F) :
    (p.add q).eval β xs = p.eval β xs + q.eval β xs := by
  simp [add, Poly.eval]

def Xneg (i : ℕ) : Poly := [([i], [(-1, 1)])]

theorem primrec_Xneg : Primrec Xneg :=
  list_cons.comp (pair (list_cons.comp .id (const [])) (const _)) (const [])

theorem eval_Xneg (i : ℕ) (β : F) (xs : List F) :
    (Xneg i).eval β xs = -(xs[i]?.getD 0) := by
  simp [Xneg, Poly.eval, Coeff.eval]

def mulX (p : Poly) (i : ℕ) : Poly :=
  p.map fun z => (z.1 ++ [i], z.2)

theorem primrec_mulX : Primrec₂ mulX :=
  .mk (fst.list_map (.mk (pair
    (list_concat.comp (fst.comp snd) (snd.comp fst))
    (snd.comp snd))))

theorem eval_mulX (p : Poly) (i : ℕ) (β : F) (xs : List F) :
    (p.mulX i).eval β xs = p.eval β xs * xs[i]?.getD 0 := by
  unfold mulX
  induction p with
  | nil => simp [eval_nil]
  | cons z p ih => simp [eval_cons, ih, add_mul, mul_assoc]

/-- Remove terms with a variable outside the first block. -/
def trunc (p : Poly) (n : ℕ) : Poly :=
  p.filter fun z => decide (∀ i ∈ z.1, i < n)

theorem primrec_trunc : Primrec₂ trunc :=
  (nat_lt.forall_mem_list.comp₂ (fst.comp₂ .left) .right).listFilter

theorem eval_trunc (p : Poly) (β : F) (xs ys : List F) :
    (p.trunc xs.length).eval β (xs ++ ys) = p.eval β xs := by
  unfold trunc
  induction p with
  | nil => simp [eval_nil]
  | cons z p ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split
    · rename_i h
      rw [eval_cons, eval_cons, ih]
      congr 3
      refine List.map_congr_left fun i hi => ?_
      rw [List.getElem?_append_left (h i hi)]
    · rename_i h
      push Not at h
      obtain ⟨i, hi, hle⟩ := h
      have hp : 0 ∈ z.1.map (fun j => xs[j]?.getD 0) :=
        List.mem_map.mpr ⟨i, hi, by simp [List.getElem?_eq_none hle]⟩
      rw [eval_cons, ih, List.prod_eq_zero hp, mul_zero, zero_add]

end OAI.NumberTheory.EffectiveVojta.Poly
