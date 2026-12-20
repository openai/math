module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassDirect
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.PushOps

/-!
# Direct image: functoriality, base change, projection formula and charge
-/

public section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

open TC

variable {X Y Z X' Y' : Scheme.{0}} {f : X ⟶ Y}
    {A : X.TC} {B : Y.TC}

lemma TB.IsPush.direct {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {E : X.TB ι} {V : Y.TB κ} {F} (h : V.IsPush f E F) :
    Direct f E.cls V.cls := by
  obtain ⟨_,s⟩ := TB.isomorphic_of_cls_eq (cls_rep E.cls).symm
  obtain ⟨_,t⟩ := TB.isomorphic_of_cls_eq (cls_rep V.cls)
  exact ⟨_, (h.post s).pre t⟩

lemma TC.Direct.eq [EtIntegralBC.{1}] [IsFinite f] [Nonempty Y] (h : Direct f A B) :
    f.tcPush A = B := by
  have q : Direct f A (f.tcPush A) := Classical.epsilon_spec ⟨_,h⟩
  obtain ⟨_,v⟩ := h
  obtain ⟨_,w⟩ := q
  exact (cls_rep _).symm.trans ((w.isomorphic v).cls_eq.trans (cls_rep _))

lemma TC.id_tcPush [EtIntegralBC.{1}] [Nonempty X] (A : X.TC) :
    Hom.tcPush (𝟙 X) A = A :=
  Direct.eq ⟨_,A.rep.tb.isPush_id⟩

namespace Hom.TCFinite

variable {p : X' ⟶ X} {q : Y' ⟶ Y} {f' : X' ⟶ Y'}

lemma pull (hf : f.TCFinite) [Nonempty Y'] (sq : IsPullback p f' f q) :
    f'.TCFinite := by
  have := hf.finite
  have := hf.flat
  obtain ⟨r,hr⟩ := hf.const
  exact ⟨MorphismProperty.of_isPullback sq hf.finite,
    MorphismProperty.of_isPullback sq hf.flat,
    ⟨r,fun y => (finrank_of_isPullback _ _ _ _ sq y).trans (hr _)⟩, inferInstance⟩

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}]

lemma direct (hf : f.TCFinite) (A : X.TC) : Direct f A (f.tcPush A) := by
  have := hf.finite
  have := hf.flat
  obtain ⟨r,hr⟩ := hf.const
  obtain ⟨V,F,h⟩ := A.rep.tb.exists_isPush hr
  have d := h.direct
  rw [cls_rep] at d
  exact Classical.epsilon_spec ⟨_,d⟩

lemma comp (hf : f.TCFinite) {g : Y ⟶ Z} (hg : g.TCFinite) (A : X.TC) :
    (f ≫ g).tcPush A = g.tcPush (f.tcPush A) := by
  have := hf.finite
  have := hg.finite
  have := hg.nonempty
  obtain ⟨_,h⟩ := hf.direct A
  obtain ⟨_,k⟩ := hg.direct (f.tcPush A)
  exact Direct.eq ⟨_,h.comp k⟩

lemma bc (hf : f.TCFinite) [Nonempty Y'] (sq : IsPullback p f' f q) (A : X.TC) :
    q.tcMap (f.tcPush A) = f'.tcPush (p.tcMap A) := by
  have := hf.finite
  have := (hf.pull sq).finite
  obtain ⟨_,h⟩ := hf.direct A
  simpa using (h.pull sq).direct.eq.symm

lemma proj (hf : f.TCFinite) (A : X.TC) (B : Y.TC) :
    f.tcPush (A * f.tcMap B) = f.tcPush A * B := by
  have := hf.finite
  have := hf.nonempty
  obtain ⟨_,h⟩ := hf.direct A
  simpa using (h.tensor_right B.rep.tb).direct.eq

lemma proj' (hf : f.TCFinite) (A : X.TC) (B : Y.TC) :
    f.tcPush (f.tcMap B * A) = B * f.tcPush A := by
  rw [mul_comm, hf.proj, mul_comm]

lemma charge (hf : f.TCFinite) (A : X.TC) (g : Y.Gerb) :
    (f.tcPush A).Charge g ↔ A.Charge (f.gerbMap g) := by
  have := hf.finite
  obtain ⟨_,h⟩ := hf.direct A
  have e := h.charge_iff (g := g)
  rw [← charge_cls, ← charge_cls, cls_rep, cls_rep] at e
  exact e

lemma rank (hf : f.TCFinite) {r : ℕ} (hr : ∀ y, f.finrank y = r) (A : X.TC) :
    (f.tcPush A).rank = r * A.rank := by
  induction A using TC.induction with | _ a =>
  have := hf.finite
  have := hf.flat
  have := hf.nonempty
  obtain ⟨_,_,h⟩ := a.exists_isPush hr
  rw [h.direct.eq]
  simp

end Hom.TCFinite

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}]

lemma TC.Charge.push {g : Y.Gerb} (h : A.Charge (f.gerbMap g)) (hf : f.TCFinite) :
    (f.tcPush A).Charge g :=
  (hf.charge ..).mpr h

lemma TC.Neutral.push (h : A.Neutral) (hf : f.TCFinite) : (f.tcPush A).Neutral :=
  (hf.charge ..).mpr (by rw [map_one]; exact h)

end AlgebraicGeometry.Scheme
