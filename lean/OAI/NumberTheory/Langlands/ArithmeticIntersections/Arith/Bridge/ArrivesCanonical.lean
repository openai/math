module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-! # Bridge arrows: coherence and sums -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
variable {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}
variable (a : Bridge p A X) (b : Bridge p B Y) (c : Bridge p C Z) (d : Bridge p D W)

theorem arrives_fst :
    (a.bip b).Arrives a
      (fun _ => bip.fst) bip.fst :=
  a.mor_fst b

theorem arrives_snd :
    (a.bip b).Arrives b
      (fun _ => bip.snd) bip.snd :=
  a.mor_snd b

theorem arrives_inl :
    a.Arrives (a.bip b)
      (fun _ => bip.inl) bip.inl :=
  a.mor_inl b

theorem arrives_inr :
    b.Arrives (a.bip b)
      (fun _ => bip.inr) bip.inr :=
  a.mor_inr b

theorem arrives_tLUnit :
    (p.unit.tensor a).Arrives a
      (fun _ => (tLUnit _).hom) (tLUnit _).hom :=
  a.mor_tLUnit

theorem arrives_tLUnit_inv :
    a.Arrives (p.unit.tensor a)
      (fun _ => (tLUnit _).inv) (tLUnit _).inv :=
  Arrives.inv (a.arrives_tLUnit)

theorem arrives_tRUnit :
    (a.tensor p.unit).Arrives a
      (fun _ => (tRUnit _).hom) (tRUnit _).hom :=
  a.mor_tRUnit

theorem arrives_tRUnit_inv :
    a.Arrives (a.tensor p.unit)
      (fun _ => (tRUnit _).inv) (tRUnit _).inv :=
  Arrives.inv (a.arrives_tRUnit)

theorem arrives_tAssoc :
    ((a.tensor b).tensor c).Arrives (a.tensor (b.tensor c))
      (fun _ => (tAssoc _ _ _).hom) (tAssoc _ _ _).hom :=
  a.mor_tAssoc b c

theorem arrives_tAssoc_inv :
    (a.tensor (b.tensor c)).Arrives ((a.tensor b).tensor c)
      (fun _ => (tAssoc _ _ _).inv) (tAssoc _ _ _).inv :=
  Arrives.inv (a.arrives_tAssoc b c)

theorem arrives_tBraid :
    (a.tensor b).Arrives (b.tensor a)
      (fun _ => (tBraid _ _).hom) (tBraid _ _).hom :=
  a.mor_tBraid b

theorem arrives_tBraid_inv :
    (b.tensor a).Arrives (a.tensor b)
      (fun _ => (tBraid _ _).inv) (tBraid _ _).inv :=
  Arrives.inv (a.arrives_tBraid b)

variable {a b c d}

theorem Arrives.bip_map {f g f' g'} (h : a.Arrives b f g) (h' : c.Arrives d f' g') :
    (a.bip c).Arrives (b.bip d) (fun i => bip.map (f i) (f' i)) (bip.map g g') := by
  rw [← h.eq, ← h'.eq]
  exact a.mor_bip_map c b d f f'

theorem Arrives.sub {f g f' g'} (h : a.Arrives b f g) (h' : a.Arrives b f' g') :
    a.Arrives b (fun i => f i - f' i) (g - g') := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

theorem Arrives.sum {J : Type*}
    {f : J → ∀ i, Mor (A i).inB (B i).inB} {g : J → Mor X.inB Y.inB}
    (s : Finset J) (h : ∀ j ∈ s, a.Arrives b (f j) (g j)) :
    a.Arrives b (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using a.arrives_zero b
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
