module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Coated.Insignia

/-!
# From linear tests to ordinary tameness

A moderate-parameter test over a polynomial larger size is also
an exponential-parameter test over a size linear-larger than original
and polynomially bounded in the test size: just boost by the log-volumes
of the finitely many parameters involved.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Coated

open Log Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ} {D : I → Dart}

variable {X : I → TreeWire C} (h : Coated u X)
include h


omit h in
lemma promote {w : I → ℝ} (e : Poly w u) :
    ∃ v, Poly w v ∧ Lin v u := ⟨_,e,.refl _⟩

omit h in
lemma unboost {w f : I → ℝ} (e : Lin w (bulk u f)) :
    Lin w u ∧ ExpLin w f := ⟨e.unbulk,e.unbulk_right⟩

lemma tame (mc : Moderate u (fun i => (X i).ceil))
    (mf : Moderate u (fun i => (X i).floor)) :
    Wide.Tame C.tame Place.sizeR u (fun i => (X i).wide) := by
  intro J v r l
  refine ⟨(mc.comp r).mono l,(mf.comp r).mono l,?_,?_,?_,?_⟩
  · intro a ma ha
    obtain ⟨_,p,e⟩ := promote (l.bulk ma)
    exact ((h.reindex r e.unbulk).good_E e.unbulk_right ha).mono p
  · intro v mv
    constructor
    · intro k l' mk ml
      obtain ⟨_,p,e⟩ := promote (((l.bulk mv).bulk mk).bulk ml)
      obtain ⟨e,ml⟩ := unboost e
      obtain ⟨e,mk⟩ := unboost e
      exact ((h.reindex r e.unbulk).good_B e.unbulk_right mk ml).mono p
    · intro _ _ _ _ mk ml mk' ml' hk hl
      obtain ⟨_,p,e⟩ := promote (((((l.bulk mv).bulk mk).bulk ml).bulk mk').bulk ml')
      obtain ⟨e,ml'⟩ := unboost e
      obtain ⟨e,mk'⟩ := unboost e
      obtain ⟨e,ml⟩ := unboost e
      obtain ⟨e,mk⟩ := unboost e
      exact ((h.reindex r e.unbulk).tr e.unbulk_right mk ml mk' ml' hk hl).basic_map.mono p
  · intro a b ma mb ha ab
    obtain ⟨_,p,e⟩ := promote ((l.bulk ma).bulk mb)
    obtain ⟨e,mb⟩ := unboost e
    exact ((h.reindex r e.unbulk).inc e.unbulk_right mb ha ab).basic_map.mono p
  · intro _ _ _ _ mv ma mk ml ha hk
    obtain ⟨_,p,e⟩ := promote ((((l.bulk mv).bulk ma).bulk mk).bulk ml)
    obtain ⟨e,ml⟩ := unboost e
    obtain ⟨e,mk⟩ := unboost e
    obtain ⟨e,ma⟩ := unboost e
    exact ((h.reindex r e.unbulk).read e.unbulk_right ma mk ml ha hk).basic_map.mono p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Coated
