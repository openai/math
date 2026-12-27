module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Coated.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Valid.Over

/-!
# Frames with support and estimates

For each shape of splitting, index by i plus the universally varying
endpoint parameters (subject to the conditions for that splitting).
Choose splittings at that index set, cheaply for the basic budget with
size enlarged by log-volume of parameters. When testing tameness
at size v, pull from this choice by reindexing of polynomial cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Coated

open Log Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ} {D : I → Dart}

variable {X : I → TreeWire C} (h : Coated u X)
include h


structure Trio (I : Type) where
  index : I
  v : Place ℚ
  k : ℝ
  l : ℝ
  m : ℝ
  hk : k ≤ l
  hl : l ≤ m

structure StepUp (X : I → TreeWire C) where
  index : I
  v : Place ℚ
  a : Pole (Place ℚ)
  b : Pole (Place ℚ)
  ha : (X index).wide.High a
  hab : Bump v a b

structure SpanTest (X : I → TreeWire C) where
  index : I
  v : Place ℚ
  a : Pole (Place ℚ)
  b : Pole (Place ℚ)
  ha : (X index).Low a
  hb : (X index).High b
  hab : Bump v a b

/-- Existence of frame. -/
lemma exists_frame (mc : Moderate u (fun i => (X i).ceil))
    (mf : Moderate u (fun i => (X i).floor)) :
    ∃ F : ∀ i, (X i).wide.Frame,
      Frame.Tame C.tame Place.sizeR u F ∧
      ∀ i, (F i).Over (C.inBlock (X i).support) := by
  let H := height Place.sizeR
  -- Splittings on band concatenation.
  let s₁ : Trio I → ℝ :=
    bulk (bulk (bulk (bulk (u ∘ Trio.index) (Place.sizeR ∘ Trio.v)) Trio.k) Trio.l) Trio.m
  obtain ⟨e,mm⟩ := unboost (Lin.refl s₁)
  obtain ⟨e,ml⟩ := unboost e
  obtain ⟨e,mk⟩ := unboost e
  obtain ⟨f,p⟩ :=
    (h.reindex _ e.unbulk).split e.unbulk_right mk ml mm Trio.hk Trio.hl

  -- Splittings on bump sequence.
  let s₂ : StepUp X → ℝ :=
    bulk (bulk (bulk (u ∘ StepUp.index) (Place.sizeR ∘ StepUp.v)) (H ∘ StepUp.a)) (H ∘ StepUp.b)
  obtain ⟨e,mb⟩ := unboost (Lin.refl s₂)
  obtain ⟨e,ma⟩ := unboost e
  obtain ⟨g,q⟩ :=
    (h.reindex _ e.unbulk).bump e.unbulk_right ma mb StepUp.ha StepUp.hab

  -- Retractions on detection.
  let s₃ : SpanTest X → ℝ :=
    bulk (bulk (bulk (u ∘ SpanTest.index) (Place.sizeR ∘ SpanTest.v))
      (H ∘ SpanTest.a)) (H ∘ SpanTest.b)
  obtain ⟨e,mb⟩ := unboost (Lin.refl s₃)
  obtain ⟨e,ma⟩ := unboost e
  obtain ⟨d,z⟩ :=
    (h.reindex _ e.unbulk).detect e.unbulk_right ma mb SpanTest.ha SpanTest.hb SpanTest.hab

  let F (i) : (X i).wide.Frame :=
    ⟨fun v => ⟨fun hk hl => f ⟨i,v,_,_,_,hk,hl⟩⟩,
      fun ha ham => g ⟨i,_,_,_,ha,ham⟩,fun ha hb ham => d ⟨i,_,_,_,ha,hb,ham⟩⟩
  refine ⟨F,?_,?_⟩
  · intro J w r poly
    have test := h.tame mc mf r poly
    refine ⟨test,fun mv => ⟨test.band mv,?_⟩,?_,?_⟩
    · rename_i v
      intro k l m mk ml mm hk hl
      exact p.tame_test (fun j => ⟨r j,v j,k j,l j,m j,hk j,hl j⟩)
        ((((poly.bulk mv).bulk mk).bulk ml).bulk mm)
    · intro v a b mv ma mb ha hab
      exact q.tame_test (fun j => ⟨r j,v j,a j,b j,ha j,hab j⟩)
        (((poly.bulk mv).bulk ma).bulk mb)
    · intro v a b mv ma mb ha hb hab
      exact z.tame_test (fun j => ⟨r j,v j,a j,b j,ha j,hb j,hab j⟩)
        (((poly.bulk mv).bulk ma).bulk mb)
  · intro i
    have over := (h.valid i).over
    exact ⟨over,
      fun v => ⟨over.band v,fun hk hl => p.over ⟨i,v,_,_,_,hk,hl⟩⟩,
      fun ha hab => q.over ⟨i,_,_,_,ha,hab⟩,
      fun ha hb hab => z.over ⟨i,_,_,_,ha,hb,hab⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Coated
