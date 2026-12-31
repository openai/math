module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TensorSignal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain

/-!
# Vectors of signals

An Echo records vectors with inner products computed by signal cross.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open FundamentalCurve Forms CategoryTheory
open scoped Ac InnerProductSpace

variable {k : Type} [Field k] {R S : Arith} {s : k →+* R.k} {t : k →+* S.k}
  {A B : CommAlgCat.{0} k} {x : Signal s A} {y : Signal s B}

lemma Bundle.map_genericScalar (s : k →+* R.k) (X : R.Bundle) (a : k) :
    X.map X (tScalar (R.kEnd (s a)) X.obj) = R.genericScalar s a X.gen := by
  rw [Bundle.map_eq_iff, genericScalar]
  erw [R.ηT.map_tScalar]
  exact tScalar_nat ..

lemma between_of_map {m : AddMap R S}
    (h : ∀ (a) (X : R.Bundle), m.c.map (tScalar (R.kEnd (s a)) X.obj) =
       tScalar (S.kEnd (t a)) (m.c X.obj)) :
    Between s t m := by
  intro a X
  rw [← Bundle.map_genericScalar, ← AddMap.bundle_map, h]
  exact Bundle.map_genericScalar ..

lemma Signal.Matches.map_spect {Z f} (h : (x.left Z).Matches y f)
    (m : TMap R S) (hm : Between s t m.toAddMap) :
    ((x.map m.toAddMap hm).left (m.bundle Z)).Matches (y.map m.toAddMap hm) f := by
  obtain ⟨e,he,h⟩ := h
  refine ⟨(m.tg.mul _ _).trans (m.g.iso e),
    Bundle.Rat.seq (B := m.bundle (x.left Z).carrier) ?_ (m.rat he), ?_⟩
  · erw [← m.mul_hom x.carrier Z]
    exact Bundle.rat_map ..
  · intro a
    have nat := m.tg.mul_nat (x.hom a) (aid Z.gen)
    rw [AF.map_aid] at nat
    change m.g.map (x.hom a) ▷ₐ m.g.obj Z.gen ≫ₐ
       (m.tg.mul _ _).hom ≫ₐ m.g.map e.hom = _ ≫ₐ m.g.map (y.hom (f a))
    rw [← Mor.seq_assoc, nat, Mor.seq_assoc, ← AF.map_seq]
    erw [h a, AF.map_seq, ← Mor.seq_assoc]
    rfl

lemma Signal.replace_matches (x : Signal s A) (X : R.Bundle) (e : IsoA x.carrier.gen X.gen)
    (he : x.carrier.Rat X e.hom) :
    x.Matches (x.replace X e) (𝟙 A) :=
  ⟨e, he, fun a => by rw [hom_replace, IsoA.hom_inv_seq]; rfl⟩

namespace Signal

variable [Points k] [Points.HeightAPI k] [Prices s]

lemma Good.cross_map (hx : x.Good) (hy : y.Good) [Prices t] (m : TMap R S)
    {r c b} (h : Beam s t m.toAddMap r c b) (p q) :
    (x.map m.toAddMap h.between).cross (y.map m.toAddMap h.between) p q =
      c * x.cross y p q := by
  rw [← (hx.map h).joint (hy.map h) ((hx.tensor hy).map h) (Meter.left _ _) (Meter.right _ _)
    (m.tg.mul _ _) ?_ ?_ ?_ p q]
  · exact (h.through _).bil (hx.tensor hy).rat (fun _ => rfl) _ _
  · erw [← m.mul_hom x.carrier y.carrier]
    exact Bundle.rat_map ..
  · intro a
    rw [hom_map, hom_map, hom_tensor_left]
    simpa only [AF.map_aid] using! m.tg.mul_nat (x.hom a) (aid y.carrier.gen)
  · intro b'
    rw [hom_map, hom_map, hom_tensor_right]
    simpa only [AF.map_aid] using! m.tg.mul_nat (aid x.carrier.gen) (y.hom b')

end Signal

variable [Points k]

abbrev EchoFn (s : k →+* R.k) (E : Type) [AddCommGroup E] :=
  ∀ {A : CommAlgCat.{0} k}, Signal s A → Phi A →+ E

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

attribute [local instance] InnerProductSpace.complexToReal

structure Echo (f : EchoFn s E) : Prop where
  inner {A B : CommAlgCat.{0} k} {x : Signal s A} {y : Signal s B} (hx : x.Good) (hy : y.Good) (p q) :
    ⟪f x p, f y q⟫_ℝ = x.cross y p q
  bound {A : CommAlgCat.{0} k} {x : Signal s A} (hx : x.Good) (p) :
    ‖f x p‖ ^ 2 ≤ x.q p
  turn {A : CommAlgCat.{0} k} {x : Signal s A} (hx : x.Good) (p) :
    f x (Phi.i p) = Complex.I • f x p

namespace Echo

variable {f : EchoFn s E} (hf : Echo f)
include hf

lemma norm_sub_sq (hx : x.Good) (hy : y.Good) (p q) :
    ‖f x p - f y q‖ ^ 2 = x.cross x p p - 2 * x.cross y p q + y.cross y q q := by
  rw [norm_sub_sq_real, hf.inner hx hy, ← real_inner_self_eq_norm_sq,
    hf.inner hx hx, ← real_inner_self_eq_norm_sq, hf.inner hy hy]

lemma eq_of_cross (hx : x.Good) (hy : y.Good) {p q}
    (h : ∀ {C} {z : Signal s C}, z.Good → ∀ r, x.cross z p r = y.cross z q r) :
    f x p = f y q := by
  have e : ⟪f x p - f y q, f x p - f y q⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_sub_left, inner_sub_left,
      hf.inner hx hx, hf.inner hy hx, hf.inner hx hy, hf.inner hy hy,
      h hx, h hy, sub_self, sub_self, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp e)

variable [Points.HeightAPI k] [Signal.Prices s]

lemma matches_eq (hx : x.Good) (hy : y.Good) {g} (h : x.Matches y g) (p) :
    f x p = f y (Phi.map g p) :=
  hf.eq_of_cross hx hy (fun hz _ => (hx.cross_matches hz hy h ..).symm)

lemma change_eq (hx : x.Good) (X) (e) (he : x.carrier.Rat X e.hom) (p) :
    f (x.replace X e) p = f x p := by
  rw [hf.matches_eq hx (hx.replace X e he) (x.replace_matches X e he) p, Phi.map_id]

lemma spect (hx : x.Good) {Z : R.Bundle} (h : 0 < Z.rank) (p) :
    f (x.left Z) p = f x p :=
  hf.eq_of_cross (hx.left h) hx (fun hz _ => hx.cross_spect₁ hz h ..)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {g : EchoFn t F}

/-- Echo equalities persist through tensorial beams. -/
lemma beam_eq [Signal.Prices t] (hg : Echo g) (hx : x.Good) (hy : y.Good) {p q}
    (e : f x p = f y q) (m : TMap R S) {r c b} (h : Beam s t m.toAddMap r c b) :
    g (x.map m.toAddMap h.between) p = g (y.map m.toAddMap h.between) q := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [hg.norm_sub_sq (hx.map h) (hy.map h), hx.cross_map hx m h, hx.cross_map hy m h,
    hy.cross_map hy m h]
  have k := hf.norm_sub_sq hx hy p q
  rw [e, sub_self, norm_zero] at k
  linear_combination -c * k
