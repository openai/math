module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.LodgeLaw.Lodge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Lodge.Clasp
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing.Rack
import OAI.NumberTheory.Langlands.TriSum
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.Price.Tangent

/-!
# Paying on summands via tickets

* Align finite sums of generators in padded sleeves.
* For an arrow between such sums, exchange it with a zero arrow
  after adding a formal fraction (hence a test) on each side.
* Applied to identity arrows, this compares payments a unit apart;
  boundedness thus detects payments on the summands themselves.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
namespace Lodge

open DG _root_.CategoryTheory Limits CategoryTheory.Langlands.Form Glazing Sleeve
open scoped ZeroObject

set_option backward.isDefEq.lazyProjDelta false

variable {C : TriCat.{0}} {G H : Graph} {X Y Z : C} {P : Price C}
variable {M : H.Rep C} {N : G.Rep C} {W V : C → ℂ}
variable (w : IsCharge W)
    (free : ∀ X, Script M X → Clean P W X)

lemma nullcone (s : C.susp X Z) : IsCone (0 : X ⟶ Y) (Y ⊞ Z) := by
  obtain ⟨f,g⟩ := (C.biprod_tri Y Z).rot' s
  rw [g.zero_iff.1.mpr ⟨biprod.fst,by simp⟩] at g
  exact ⟨_,g⟩

include w
lemma sum_pay (X Y : C) (p : ℝ) :
    W (P.lower p (X ⊞ Y)) = W (P.lower p X) + W (P.lower p Y) := by
  rw [w.iso (P.lower_biprod p X Y).some]
  exact w (C.biprod_tri _ _).ext

include free

/-- Imported arrows have no excess payment over the zero arrow. -/
lemma excise {a : Sleeve M X} {b : Sleeve M Y} {f : X ⟶ Y}
    (h : a.Whole) (k : b.Whole) (leg : a.Legible b f)
    (cone : IsCone f Z) (p : ℝ) :
    W (P.lower p Z) = W (P.lower p Y) - W (P.lower (p-1) X) := by
  obtain ⟨L,s⟩ := C.exists_susp X
  obtain ⟨_,_,m,n,⟨e⟩⟩ := h.excise k leg cone (nullcone s)
  have bill := w.iso (P.lower_iso p e).some
  rw [sum_pay w, sum_pay w, free _ m p, free _ n p, add_zero, add_zero, sum_pay w] at bill
  have neg := w.susp (P.lower_susp s (p-1))
  rw [sub_add_cancel] at neg
  rw [bill,neg,← sub_eq_add_neg]

lemma detects {a : Sleeve M X} (h : a.Whole) (leg : a.Legible a (𝟙 X)) :
    Clean P W X := by
  obtain ⟨b,_,_,bound,_⟩ := P.bounded_lt X
  intro p
  obtain ⟨n,le⟩ := exists_nat_gt (p-b)
  induction n generalizing p with
  | zero =>
    exact w.isZero (P.lower_zero (P.high_mono bound (by simpa using le.le)))
  | succ n ih =>
    push_cast at le
    have bill := excise w free h h leg ⟨_,C.id₁ X⟩ p
    have nil := P.lower_zero (P.high_zero p (isZero_zero _))
    rw [w.isZero nil, ih (p-1) (by linarith only [le]), sub_zero] at bill
    exact bill.symm

lemma transfer (s : Suit N M) (a : Ticket G) : Clean P W (a.eval N) := by
  intro p
  rw [excise w free (s.cover _) (s.cover _) (s.read a.proof) (a.cone N) p,
    detects w free (s.cover _) (s.identity _) p,
    detects w free (s.cover _) (s.identity _) (p-1), sub_self]

omit w free

lemma soap (w : P.BddCharge W) (v : P.BddCharge V)
    (h : Clean P (fun Y => W Y - V Y) X) (a b) :
    P.bandHigh W a b X = P.bandHigh V a b X := by
  have eq p : W (P.upper p X) = V (P.upper p X) := by
    have e := sub_eq_zero.mp (h.whole (w.sub v).charge)
    rw [w.charge (P.cut p X).ext,v.charge (P.cut p X).ext, sub_eq_zero.mp (h p)] at e
    exact add_right_cancel e
  simp only [Price.bandHigh_eq,eq]

lemma pass (s : Suit N M) (r : P.Regular) (d : Decisive P N) : Decisive P M := by
  intro W V w v h
  have c := (w.sub v).charge
  exact d _ _ w v fun a => soap w v (transfer c (by
    rintro _ ⟨b,⟨e⟩⟩
    exact (wash r w v (h b)).iso c e) s a)

end Lodge

public theorem lodgeLaw : LodgeLaw where
  trim r p := Lodge.pass (Lodge.padded p).some r

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
