module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Reconstruct
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section

/-!
# Degree of a divisor on a regular curve
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X]

namespace AlgebraicGeometry.Scheme

omit [AlgebraicGeometry.IsNoetherian X] [IsIntegral X] in
lemma PrimeDiv.isMin (p : X.PrimeDiv) (hd : Order.krullDim X ≤ 1) : IsMin (p : X) := by
  intro x le
  by_contra h
  have hi := Order.coheight_add_one_le (lt_of_le_not_ge le h)
  rw [p.property] at hi
  have bad := ((WithBot.coe_le_coe.mpr hi).trans (Order.coheight_le_krullDim x)).trans hd
  norm_num at bad

namespace WeilDiv

def degree (f : X ⟶ Sp k) : X.WeilDiv →+ ℤ :=
  Finsupp.liftAddHom (fun p : X.PrimeDiv => AddMonoidHom.mulRight (f.pointDegree p : ℤ))

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
lemma degree_single (f : X ⟶ Sp k) (p : X.PrimeDiv) (n : ℤ) :
    degree f (Finsupp.single p n) = n * f.pointDegree p := by
  simp [degree]

variable (f : X ⟶ Sp k) [IsProper f] (hd : Order.krullDim X ≤ 1)
include hd

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.CutsPrime.degree
    {L : X.Line} {s : X.Raw} {p : X.PrimeDiv}
    (h : L.CutsPrime s p) : L.degree f = f.pointDegree p := by
  have nz : s ≠ 0 := fun e => h.nonzero (by rw [e, map_zero])
  rw [h.reg.degree_eq_ord f hd (h.reg.isRegular nz), finsum_eq_single _ (p : X)]
  · rw [← h.reg.divisor_apply nz p, h.divisor, Finsupp.single_eq_same, one_mul]
  · intro x ne
    rw [Ring.ord_of_isUnit (h.unit x ?_)]
    · simp
    · intro le
      exact ne (((show x ⤳ p from p.isMin hd le).antisymm le).eq)

variable (reg : ∀ x, IsRegularLocalRing (X.Os x))

lemma degree_toPic (D : X.WeilDiv) :
    (toPic reg D).degree f = degree f D := by
  rw [← Pic.degreeHom_apply f hd]
  induction D using inductionOn with
  | zero => simp
  | sub D E h g => rw [map_sub, map_sub, map_sub, h, g]
  | prime p =>
    obtain ⟨_,_,h⟩ := LineBundle.exists_cutsPrime reg p
    rw [toPic_of_cutsPrime reg h, degree_single, Pic.degreeHom_apply,
      Pic.degree_pic, h.degree f hd, one_mul]

include reg

theorem degree_divisor (L : X.Line) {m : X.functionField} (hm : m ≠ 0) :
    degree f (L.divisor m) = L.degree f := by
  rw [← degree_toPic f hd reg, toPic_divisor _ _ hm, Pic.degree_pic]

theorem _root_.OAI.NumberTheory.Transcendence.LineBundle.degree_eq_sum (L : X.Line)
    {m : X.functionField} (hm : m ≠ 0) :
    L.degree f = (L.divisor m).sum (fun p a => a * f.pointDegree p) :=
  (degree_divisor f hd reg L hm).symm

end WeilDiv

end AlgebraicGeometry.Scheme
