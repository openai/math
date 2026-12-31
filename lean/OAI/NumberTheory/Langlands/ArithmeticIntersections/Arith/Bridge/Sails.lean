module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-! # Transporting bundle morphisms -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}
  (a : Bridge p A X) (b : Bridge p B Y) (c : Bridge p C Z) (d : Bridge p D W)

/-- A family of bundle morphisms transported to a bundle morphism along bridges. -/
def Sails (f : ∀ i, Mor (A i).inB (B i).inB) (x : Mor X.inB Y.inB) : Prop :=
  a.mor b f = x

theorem sails_aid : a.Sails a (fun _ => aid _) (aid _) :=
  mor_aid a

theorem sails_assoc : ((a.tensor b).tensor c).Sails (a.tensor (b.tensor c))
    (fun _ => (tAssoc ..).hom) (tAssoc ..).hom :=
  mor_tAssoc a b c

theorem sails_braid : (a.tensor b).Sails (b.tensor a)
    (fun _ => (tBraid ..).hom) (tBraid ..).hom :=
  mor_tBraid a b

theorem sails_right : (a.tensor p.unit).Sails a
    (fun _ => (tRUnit ..).hom) (tRUnit ..).hom :=
  mor_tRUnit a

theorem sails_mor (f : ∀ i, Mor (A i).inB (B i).inB) :
    a.Sails b f (a.mor b f) := rfl

variable {a b c d}
  {f f' : ∀ i, Mor (A i).inB (B i).inB} {x x' : Mor X.inB Y.inB}

theorem Sails.congr (h : a.Sails b f x) (e : ∀ᶠ i in U.f, f i = f' i) : a.Sails b f' x :=
  (a.mor_congr b e).symm.trans h

theorem Sails.unique (h : a.Sails b f x) (h' : a.Sails b f' x')
    (e : ∀ᶠ i in U.f, f i = f' i) : x = x' :=
  Eq.trans (Eq.symm (h.congr e)) h'

theorem Sails.seq {g : ∀ i, Mor (B i).inB (C i).inB} {y : Mor Y.inB Z.inB}
    (h : a.Sails b f x) (h' : b.Sails c g y) :
    a.Sails c (fun i => f i ≫ₐ g i) (x ≫ₐ y) := by
  obtain rfl := h
  obtain rfl := h'
  exact mor_seq a b c f g

theorem Sails.tensor {g : ∀ i, Mor (C i).inB (D i).inB} {y : Mor Z.inB W.inB}
    (h : a.Sails b f x) (h' : c.Sails d g y) :
    (a.tensor c).Sails (b.tensor d) (fun i => f i ⊗ₐ g i) (x ⊗ₐ y) := by
  obtain rfl := h
  obtain rfl := h'
  exact mor_tMap a c b d f g

theorem Sails.inverse {i : IsoA X.inB Y.inB}
    {g : ∀ i, Mor (B i).inB (A i).inB}
    (h : a.Sails b f i.hom)
    (e : ∀ᶠ i in U.f, f i ≫ₐ g i = aid _) :
    b.Sails a g i.inv := by
  have t := (h.seq (b.sails_mor a g)).unique a.sails_aid e
  change b.mor a g = i.inv
  calc
    _ = i.inv ≫ₐ i.hom ≫ₐ b.mor a g := by erw [← Mor.seq_assoc, i.inv_hom, Mor.aid_seq]
    _ = i.inv := (congrArg (i.inv ≫ₐ ·) t).trans (Mor.seq_aid _)

theorem all_ae {J : I → Type} [∀ i, Nonempty (J i)] {P : ∀ i, J i → Prop}
    (h : ∀ᶠ i in U.f, ∃ x, P i x) : ∃ f : ∀ i, J i, ∀ᶠ i in U.f, P i (f i) := by
  classical
  refine ⟨fun i => if t : ∃ x, P i x then t.choose else Classical.ofNonempty, ?_⟩
  filter_upwards [h] with i hi
  simpa only [dite_eq_left hi] using hi.choose_spec

variable (a b)

theorem sails_iso (P : ∀ i, IsoA (A i).inB (B i).inB → Prop)
    (h : ∀ᶠ i in U.f, ∃ e, P i e) :
    ∃ (e : IsoA X.inB Y.inB) (f : ∀ i, Mor (A i).inB (B i).inB),
      a.Sails b f e.hom ∧ ∀ᶠ i in U.f, ∃ j, P i j ∧ j.hom = f i := by
  obtain ⟨f, hf⟩ : ∃ f : ∀ i, Mor (A i).inB (B i).inB,
      ∀ᶠ i in U.f, ∃ j, P i j ∧ j.hom = f i :=
    all_ae (P := fun i f => ∃ j, P i j ∧ j.hom = f)
      (h.mono (by rintro i ⟨e, he⟩; exact ⟨_,e,he,rfl⟩))
  obtain ⟨g, hg⟩ : ∃ g : ∀ i, Mor (B i).inB (A i).inB,
      ∀ᶠ i in U.f, f i ≫ₐ g i = aid _ ∧ g i ≫ₐ f i = aid _ :=
    all_ae (P := fun i g => f i ≫ₐ g = aid _ ∧ g ≫ₐ f i = aid _)
      (hf.mono (by rintro i ⟨j, -, eq⟩; exact ⟨j.inv, by rw [← eq]; simp⟩))
  have hf' := a.sails_mor b f
  have hg' := b.sails_mor a g
  exact ⟨⟨_,_, (hf'.seq hg').unique a.sails_aid (hg.mono fun _ => And.left),
    (hg'.seq hf').unique b.sails_aid (hg.mono fun _ => And.right)⟩,
    f, hf', hf⟩

theorem sails_of_iso (e : ∀ i, IsoA (A i).inB (B i).inB) :
    ∃ u : IsoA X.inB Y.inB, a.Sails b (fun i => (e i).hom) u.hom := by
  obtain ⟨u,f,t,h⟩ := sails_iso a b (fun i j => j = e i)
    (Eventually.of_forall fun i => ⟨_,rfl⟩)
  exact ⟨u, t.congr (h.mono (by rintro i ⟨_,rfl,q⟩; exact q.symm))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
