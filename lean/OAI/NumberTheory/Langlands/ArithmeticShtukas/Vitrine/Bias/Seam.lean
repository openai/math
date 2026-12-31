module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Bias
public import OAI.NumberTheory.Langlands.LatticeModifications.OrdinaryScript
public import OAI.NumberTheory.Langlands.LatticeModifications.Book.BookImage
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Packed
import OAI.NumberTheory.Langlands.LatticeModifications.Book.TensorBookValid

/-!
# Splitting a well-calibrated Book as the pure ribbon at its ranks
and a book of rank-one pads. Maps agree on every word and
multiplication. Thus *coherent* battery identification, not merely a
per-word existence of the right size.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open scoped Ac
open LatticeModifications

open ArithmeticIntersections Arith

variable {α : Type} [DecidableEq α]
variable {R : Arith} [NeutralTensor R]

namespace Bias

variable (i : Bias R) (r : Finset α → ℝ)

/-- Ribbon read exactly at prescribed log weights. -/
@[implicit_reducible]
def run : Book R.N α where
  v A := i.obj (r A)
  unit := i.unit.hom ≫ₐ i.change _ _
  mul A B _ := (i.mul (r A) (r B)).hom ≫ₐ i.change _ _

theorem run_strong (w : Finset α)
    (z : 0 = r ∅)
    (add : ∀ {A B C}, CatWords A B C → r A + r B = r C) :
    (i.run r).Strong w where
  unit_iso := i.unit.hom_isIso.seq (i.changeIso z).hom_isIso
  mul_iso c _ := (i.mul ..).hom_isIso.seq (i.changeIso (add c)).hom_isIso
  lunit _ := by
    simp only [run, wr_seq, Mor.seq_assoc]
    rw [raₐ% i.toRibbon.change_mul_right,
      i.toRibbon.change_seq_left (congrArg (· + _) z)]
    exact i.lunit _
  runit _ := by
    simp only [run, wl_seq, Mor.seq_assoc]
    rw [raₐ% i.toRibbon.change_mul_left,
      i.toRibbon.change_seq_left (congrArg (_ + ·) z)]
    exact i.runit _
  braid {A B C} _ _ := by
    simp only [run]
    rw [← i.toRibbon.change_seq_left (add_comm (r A) (r B))]
    rw [raₐ% i.toRibbon.braid]
  assoc {A B C _ _ _} h _ g _ _ := by
    simp only [run, wr_seq, wl_seq, Mor.seq_assoc]
    rw [raₐ% i.toRibbon.change_mul_right,
      i.toRibbon.change_seq_left (congrArg (· + _) (add h)),
      raₐ% i.toRibbon.change_mul_left,
      i.toRibbon.change_seq_left (congrArg (_ + ·) (add g))]
    rw [← i.toRibbon.change_seq_left (add_assoc (r A) (r B) (r C))]
    rw [raₐ% i.toRibbon.assoc]

structure Calibrant : Prop where
  pos (A) : 0 < r A
  unit : r ∅ = 1
  join {A B C} : CatWords A B C → r C = r A * r B

/-- Ribbon in section orientation at ranks r. -/
abbrev measured : Book R.N.op α :=
  (i.run (fun A => -Real.log (r A))).op

abbrev measureOut : Book R.N.op α :=
  (i.run (fun A => -(-Real.log (r A)))).op

private theorem logs (h : Calibrant r) {A B C} (c : CatWords A B C) :
    -Real.log (r A) + -Real.log (r B) = -Real.log (r C) := by
  rw [h.join c, Real.log_mul (h.pos A).ne' (h.pos B).ne', neg_add]

theorem measured_strong (h : Calibrant r) (w) : (i.measured r).Strong w :=
  (i.run_strong _ _ (by rw [h.unit, Real.log_one, neg_zero]) (logs r h)).op

theorem out_strong (h : Calibrant r) (w) : (i.measureOut r).Strong w :=
  (i.run_strong _ _ (by rw [h.unit, Real.log_one, neg_neg]) (fun c =>
    (neg_add ..).symm.trans (congrArg Neg.neg (logs r h c)))).op

structure Joint (P : Book R.N.op α) where
  book : Book R.N.op α
  strong (w) : book.Strong w
  rank (w) : len R.N (book.v w).unop = 1
  ISO (w) : IsoA (((i.measured r).tensor book).v w) (P.v w)
  respects (w) : Book.IsHom w ((i.measured r).tensor book) P (fun A => (ISO A).hom)

theorem joint
    (P : Book R.N.op α) (strong : ∀ w, P.Strong w) (h : Calibrant r)
    (rank : ∀ w, len R.N (P.v w).unop = r w) :
    Nonempty (Joint i r P) := by
  let Q := (i.measureOut r).tensor P
  have qstrong w : Q.Strong w := (i.out_strong r h w).tensor (strong w)
  have qrank w : len R.N (Q.v w).unop = 1 := by
    refine (len_tObj (i.unscale (r w)).unop (P.v w).unop).trans ?_
    rw [i.inverse_rank (h.pos w), rank, inv_mul_cancel₀ (h.pos w).ne']
  let A := (i.measured r).tensor Q
  have astrong w : A.Strong w := (i.measured_strong r h w).tensor (qstrong w)
  let k (w) : IsoA (A.v w) (P.v w) :=
    (tAssoc ..).symm.trans (((i.compensation (r w)).tensor (.refl _)).trans (tLUnit _))
  obtain ⟨ISO,respects⟩ := fold astrong strong (fun _ => k _)
  exact ⟨⟨Q,qstrong,qrank,ISO,respects⟩⟩

end Bias

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
