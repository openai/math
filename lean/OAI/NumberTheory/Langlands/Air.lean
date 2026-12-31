module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dais
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Edifice.Fork
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Brief
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Roof

/-!
# Air rings and optimal rates

Extend signal coefficients by inverting all that act as units. This
gives the air ring. Many units for product framing; wide for pencil
legs. We formulate `RateLaw` on such rings here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open ED FundamentalCurve _root_.CategoryTheory

namespace FundamentalCurve.Reading

variable {k B L : Type} [Field k] [CommRing B] [Algebra k B] [Ring L] [Algebra k L]
  {r : Reading k L B} {m : Meter k L} [m.Regular]

lemma OK.pair_primitive (hr : r.OK m) {a b : B} (h : IsCoprime a b) :
    {c : k | a + c • b ∉ r.denom}.Countable := by
  let f : Fin 2 → B := fun i => if i = 0 then a else b
  have he : Ideal.span (Set.range f) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    obtain ⟨x,y,e⟩ := h
    rw [← e]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0,rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1,rfl⟩))
  simpa [Fin.sum_univ_two, f] using hr.primitive 2 f he

lemma OK.wide (hr : r.OK m) : Edifice.Wide k r.Local := by
  let := Meter.Regular.uncountable m
  intro a b hab
  let S := ⋃ i, {c : k | a i + c • b i ∉ r.localize.denom}
  have hs : S.Countable := Set.countable_iUnion (fun i => hr.localize.pair_primitive (hab i))
  have ok (c : k) (hc : c ∉ S) (i) : IsUnit (a i + c • b i) :=
    localize_denom.mp (by by_contra hn; exact hc (Set.mem_iUnion.mpr ⟨i,hn⟩))
  have ex {T : Set k} (ht : T.Countable) : ∃ c, c ∉ T := by
    by_contra! hn
    exact Set.not_countable_univ (ht.mono (fun c _ => hn c))
  obtain ⟨l,hl⟩ := ex hs
  obtain ⟨u,hu⟩ := ex (hs.insert l)
  simp only [Set.mem_insert_iff, not_or] at hu
  exact ⟨l,u,Ne.symm hu.1,ok l hl,ok u hu.2⟩

end FundamentalCurve.Reading

namespace ArithmeticIntersections.Arith

open Forms Division
open scoped Ac

variable {R : Arith} {k : Type} [Field k] {s : k →+* R.k}

namespace Signal

variable {A : CommAlgCat.{0} k} (x : Signal s A)

abbrev air := CommAlgCat.of k (Reading.fixed x.act).Local

abbrev inc : A ⟶ x.air := CommAlgCat.ofHom (Reading.fixed x.act).inc

@[implicit_reducible] def openAir : Signal s x.air where
  carrier := x.carrier
  act := (Reading.fixed x.act).localize.eval 0

lemma act_inc (a : A) : x.openAir.act (x.inc a) = x.act a := Reading.localize_inc ..

lemma hom_inc (a : A) : x.openAir.hom (x.inc a) = x.hom a := by
  rw [hom, act_inc]; rfl

lemma matches_inc : x.Matches x.openAir x.inc :=
  ⟨.refl _, x.carrier.integral_aid.rat, fun _ => by rw [hom_inc]; simp⟩

variable {x} [Prices s]

lemma Good.openAir (hx : x.Good) : x.openAir.Good :=
  ⟨hx.pos, hx.rat.ok.localize.rat 0⟩

lemma Good.air_many (hx : x.Good) : Trop.ManyUnits k x.air := hx.rat.ok.manyUnits

lemma Good.air_wide (hx : x.Good) : Edifice.Wide k x.air := hx.rat.ok.wide

variable [Points k] [Points.HeightAPI k]

lemma Good.q_inc (hx : x.Good) (p : Phi A) :
    x.openAir.q (Phi.map x.inc p) = x.q p :=
  x.matches_inc.q hx hx.openAir _

end Signal

end ArithmeticIntersections.Arith

namespace ED.Framed

open Division

variable {k : Type} [Field k] [Division] [Algebra K0 k]
  {d A : Type} [Fintype d] [CommRing A] [Algebra k A]

/-- Evaluated pencil pair. -/
def nib (p : Framed k d A) (W : Width d) (a : d → GaussRat) : Bool → A
  | false => p.eval (sqS W a)
  | true => p.eval (sqT W a)

lemma nib_coprime (p : Framed k d A) (W : Width d) (a : d → GaussRat) :
    IsCoprime (p.nib W a false) (p.nib W a true) := p.coprime W a

end ED.Framed

namespace ArithmeticIntersections.Arith

open Forms Division

variable {R : Arith} {k : Type} [Field k] {s : k →+* R.k}
  [Division] [Algebra K0 k] [Points k] [Points.FramesAPI k]

/-- Optimal degree gain for pencil pairs. -/
class RateLaw (s : k →+* R.k) : Prop where
  nib {A : CommAlgCat.{0} k} {x : Signal s A} (hx : x.Good)
      (many : Trop.ManyUnits k A) {d : Type} [Fintype d] (p : Framed k d A)
      (W : Width d) (a : d → GaussRat) :
    hx.dais.Pair (p.nib W a) (2 * x.q (p.phi a))

namespace Signal

variable [Prices s] [RateLaw s]

lemma Good.rate {A : CommAlgCat.{0} k} {x : Signal s A} (hx : x.Good)
    {d : Type} [Fintype d] (p : Framed k d x.air) (W : Width d) (a : d → GaussRat) :
    hx.openAir.dais.Pair (p.nib W a) (2 * x.openAir.q (p.phi a)) :=
  RateLaw.nib hx.openAir hx.air_many p W a

end Signal

end ArithmeticIntersections.Arith
