module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Till
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SharpBudget
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Budget.BudgetDegree

/-! Damped arrows locally, and cost on their quotients. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Audit
open scoped Ac

variable {B : Base} [Venue B] {A D : B.R.Bundle}


omit [Venue B] in
lemma charge_twist {x} (r : A.Rational x) (d) :
    charge (A.twist d) x = charge A x - d.deg*rk x := by
  rw [charge,charge,A.d_twist,r.d_eq,←EReal.coe_add,EReal.toReal_coe,EReal.toReal_coe]
  change -(_ + d.deg*rk x) = _
  ring

variable {f : Mor A.obj D.obj} {p : Nat.Primes} {lo hi : ℝ}


lemma Damped.growth (k : Damped A D (A.map D f) p lo hi) (b : Debit D)
    {x y} (r : A.Rational x) (s : A.Rational y) (h : y ≤ x) :
    charge A x - charge A y ≤ charge D ((A.map D f).push x) + hi*(rk x - rk y) := by
  let d := (B.prime p).twist hi
  obtain ⟨g,i,_,u⟩ := k.up
  have a := exchange u (r.push D f) ((A.rational_twist d y).mpr s)
  rw [←Mor.seq_push,i,Mor.aid_push,sup_eq_left.mpr h,charge_twist r,charge_twist s] at a
  have c : d.deg = hi := by simp [d,Venue.weight]
  erw [c] at a
  linarith only [a,b.nn ((A.map D f).push x ⊓ g.pull y)]

omit [Venue B] in
lemma shutoff (s : Span B) (k : A.Budget D (A.map D f) ((B.prime s.r).twist (-lo)))
    (l : 0 ≤ lo) (o : s.a ≤ s.b) (d : s.b-s.a ≤ lo) :
    s.red.map f = 0 :=
  ((B.prime s.r).vanishesTo_iff_budget A D f l).mpr k o d

lemma Damped.side (k : Damped A D (A.map D f) p lo hi) (h : 0 ≤ hi)
    (s : Span B) (r : p ≠ s.r) : (s.red.map f).IsIso := by
  have a : B.R.η.map f = A.iso.hom ≫ₐ A.map D f ≫ₐ D.iso.inv := by
    rw [←Mor.seq_assoc,Bundle.iso_seq_map,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid]
  have b : (B.R.η.map f).IsIso := by
    rw [a]
    exact A.iso.hom_isIso.seq (k.iso.seq D.iso.inv_isIso)
  have cap : (B.prime p).CapturesLoss f hi := by
    rw [(B.prime p).capturesLoss_iff_budget A D f k.iso h]
    obtain ⟨g,_,j,u⟩ := k.up
    rw [show k.iso.iso.inv = g from k.iso.monic.cancel.mp (k.iso.iso.inv_hom.trans j.symm)]
    exact u
  exact (cap.sharp b h).away (Venue.cop r) _ _

lemma Span.sends_eq (s : Span B) {x} (i : (A.map D f).Monic) (j : (s.red.map f).Monic) :
    (s.red.map f).push (s.sp A x) = s.sp D ((A.map D f).push x) := by
  apply eq_of_le_of_rk_ge (s.move le_rfl)
  rw [s.size]
  have e : rk ((s.red.map f).push (s.sp A x)) = rk (s.sp A x) :=
    B.R.deg_push_of_monic j _
  have u : rk ((A.map D f).push x) = rk x := (len _).sb_push_monic i _
  rw [e,s.size,u]

omit [Venue B] in
lemma Span.paste (s : Span B) {E : B.R.Bundle}
    {f : Mor A.obj D.obj} {g : Mor D.obj E.obj} {h : Mor A.obj E.obj}
    (k : A.map D f ≫ₐ D.map E g = A.map E h) :
    s.red.map f ≫ₐ s.red.map g = s.red.map h := by
  rw [←Bundle.map_seq] at k
  rw [←AF.map_seq,A.map_injective E k]

omit [Venue B] in
lemma Span.fill (s : Span B) {E X : B.R.Bundle}
    {f : Mor A.obj D.obj} {g : Mor D.obj E.obj} {h : Mor A.obj X.obj} {j : Mor X.obj E.obj}
    (k : A.map D f ≫ₐ D.map E g = A.map X h ≫ₐ X.map E j) :
    s.red.map f ≫ₐ s.red.map g = s.red.map h ≫ₐ s.red.map j := by
  rw [←AF.map_seq _ h j]
  exact s.paste (k.trans (Bundle.map_seq ..).symm)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
