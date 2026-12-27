module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bimod.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Barr
public import Mathlib.CategoryTheory.Pi.Basic



namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.P4.Motion

variable {M C : Type*} [Category* M] [Category* C]
variable (F : M ⥤ C) {X Y Z : M}

def Infl (f : X ⟶ Y) := IsSplitMono (F.map f)
def Defl (f : X ⟶ Y) := IsSplitEpi (F.map f)

variable {F} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Infl.split (h : Infl F f) : IsSplitMono (F.map f) := h
lemma Defl.split (h : Defl F f) : IsSplitEpi (F.map f) := h

lemma Infl.comp (hf : Infl F f) (hg : Infl F g) : Infl F (f ≫ g) := by
  have := hf.split
  have := hg.split
  unfold Infl
  rw [F.map_comp]
  infer_instance

lemma Defl.comp (hf : Defl F f) (hg : Defl F g) : Defl F (f ≫ g) := by
  have := hf.split
  have := hg.split
  unfold Defl
  rw [F.map_comp]
  infer_instance

lemma Infl.of_comp (h : Infl F (f ≫ g)) : Infl F f := by
  obtain ⟨⟨⟨r, hr⟩⟩⟩ := h
  exact ⟨⟨⟨F.map g ≫ r, by rw [← Category.assoc, ← F.map_comp, hr]⟩⟩⟩

lemma Defl.of_comp (h : Defl F (f ≫ g)) : Defl F g := by
  obtain ⟨⟨⟨r, hr⟩⟩⟩ := h
  exact ⟨⟨⟨r ≫ F.map f, by rw [Category.assoc, ← F.map_comp, hr]⟩⟩⟩

variable (F) in
lemma infl (f : X ⟶ Y) [IsSplitMono f] : Infl F f := by
  unfold Infl; infer_instance

variable (F) in
lemma defl (f : X ⟶ Y) [IsSplitEpi f] : Defl F f := by
  unfold Defl; infer_instance

lemma Infl.mono [F.Faithful] (h : Infl F f) : Mono f := by
  have := h.split
  exact F.mono_of_mono_map (by infer_instance)

lemma Defl.epi [F.Faithful] (h : Defl F f) : Epi f := by
  have := h.split
  exact F.epi_of_epi_map (by infer_instance)

variable (F) [Preadditive M] [Preadditive C]

/-- A short sequence which splits after applying `F`. -/
structure Confl (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  zero : f ≫ g = 0
  infl : Infl F f
  defl : Defl F g
  contracts : ∃ s t, s ≫ F.map f + F.map g ≫ t = 𝟙 _

namespace Confl

attribute [reassoc] zero

lemma of_splitting [F.Additive] {S : ShortComplex M} (s : (S.map F).Splitting) :
    Confl F S.f S.g where
  zero := S.zero
  infl := ⟨⟨⟨s.r, s.f_r⟩⟩⟩
  defl := ⟨⟨⟨s.s, s.s_g⟩⟩⟩
  contracts := ⟨s.r, s.s, s.id⟩

variable {F}

lemma contract [F.Additive] {S : ShortComplex M} (h : Confl F S.f S.g) :
    ContractsMiddle (S.map F) :=
  h.contracts

lemma splits [F.Additive] {S : ShortComplex M} (h : Confl F S.f S.g) :
    Nonempty (S.map F).Splitting := by
  have : IsSplitMono (S.map F).f := h.infl.split
  have : IsSplitEpi (S.map F).g := h.defl.split
  exact h.contract.splits

lemma splits' [F.Additive] (h : Confl F f g) :
    Nonempty ((ShortComplex.mk f g h.zero).map F).Splitting :=
  splits h

end Confl

/-- A useful package for underlying-split exact categories. -/
structure Scene : Prop where
  faithful : F.Faithful
  add : F.Additive
  lift {X Y W : M} {i : X ⟶ Y} (hi : Infl F i) (f : W ⟶ Y) (k : F.obj W ⟶ F.obj X)
    (hk : k ≫ F.map i = F.map f) : ∃ g, g ≫ i = f
  desc {X Y W : M} {p : X ⟶ Y} (hp : Defl F p) (f : X ⟶ W) (k : F.obj Y ⟶ F.obj W)
    (hk : F.map p ≫ k = F.map f) : ∃ g, p ≫ g = f
  ker {X Y : M} {p : X ⟶ Y} (hp : Defl F p) : ∃ (K : M) (k : K ⟶ X), Confl F k p
  coker {X Y : M} {i : X ⟶ Y} (hi : Infl F i) : ∃ (Q : M) (q : Y ⟶ Q), Confl F i q
  factor {X Y : M} {f : X ⟶ Y} (h : HasPartialInverse (F.map f)) :
    ∃ (I : M) (p : X ⟶ I) (i : I ⟶ Y), p ≫ i = f ∧ Defl F p ∧ Infl F i

namespace Scene

variable {F} (sc : Scene F)

include sc

lemma lift_ker (h : Confl F f g) {W} (a : W ⟶ Y) (ha : a ≫ g = 0) :
    ∃ k, k ≫ f = a := by
  have := sc.add
  let S := ShortComplex.mk f g h.zero
  have c : ContractsMiddle (S.map F) := h.contracts
  obtain ⟨k, hk⟩ := c.lift (F.map a)
    (by change F.map a ≫ F.map g = 0; rw [← F.map_comp, ha, Functor.map_zero])
  exact sc.lift h.infl _ k hk

lemma desc_coker (h : Confl F f g) {W} (a : Y ⟶ W) (ha : f ≫ a = 0) :
    ∃ k, g ≫ k = a := by
  have := sc.add
  let S := ShortComplex.mk f g h.zero
  have c : ContractsMiddle (S.map F) := h.contracts
  obtain ⟨k, hk⟩ := c.desc (F.map a) (by
    change F.map f ≫ F.map a = 0
    rw [← F.map_comp, ha, Functor.map_zero])
  exact sc.desc h.defl _ k hk

lemma isIso (h : IsIso (F.map f)) : IsIso f := by
  have := sc.faithful
  have hi : Infl F f := by unfold Infl; infer_instance
  obtain ⟨g, hg⟩ := sc.lift hi (𝟙 _) (inv (F.map f)) (by simp)
  have := hi.mono
  exact ⟨⟨g, (cancel_mono f).mp (by rw [Category.assoc, hg, Category.comp_id, Category.id_comp]),
    hg⟩⟩

end Scene

open Preadditive

section

variable {F} [F.Additive] [HasBinaryBiproducts M] {X' Y' : M} {f' : X' ⟶ Y'}

lemma Infl.map (hf : Infl F f) (hf' : Infl F f') : Infl F (biprod.map f f') := by
  have := hf.split
  have := hf'.split
  refine ⟨⟨⟨F.map biprod.fst ≫ retraction (F.map f) ≫ F.map biprod.inl +
    F.map biprod.snd ≫ retraction (F.map f') ≫ F.map biprod.inr, ?_⟩⟩⟩
  rw [comp_add, ← Category.assoc, ← F.map_comp, biprod.map_fst, F.map_comp, Category.assoc,
    IsSplitMono.id_assoc, ← Category.assoc (F.map (biprod.map _ _)), ← F.map_comp _ biprod.snd,
    biprod.map_snd, F.map_comp, Category.assoc, IsSplitMono.id_assoc,
    ← F.map_comp, ← F.map_comp, ← Functor.map_add, biprod.total, F.map_id]

lemma Defl.map (hf : Defl F f) (hf' : Defl F f') : Defl F (biprod.map f f') := by
  have := hf.split
  have := hf'.split
  refine ⟨⟨⟨F.map biprod.fst ≫ section_ (F.map f) ≫ F.map biprod.inl +
    F.map biprod.snd ≫ section_ (F.map f') ≫ F.map biprod.inr, ?_⟩⟩⟩
  simp only [add_comp, Category.assoc, ← F.map_comp, biprod.inl_map, biprod.inr_map]
  rw [F.map_comp, IsSplitEpi.id_assoc, F.map_comp, IsSplitEpi.id_assoc,
    ← F.map_comp, ← F.map_comp, ← Functor.map_add, biprod.total, F.map_id]

end

variable {F}
lemma Confl.lift [F.Additive] (h : Confl F f g)
    {W : C} (k : W ⟶ F.obj Y) (w : k ≫ F.map g = 0) :
    ∃ a, a ≫ F.map f = k :=
  (show ContractsMiddle ((ShortComplex.mk f g h.zero).map F) from h.contracts).lift k w

lemma Confl.desc [F.Additive] (h : Confl F f g)
    {W : C} (k : F.obj Y ⟶ W) (w : F.map f ≫ k = 0) :
    ∃ a, F.map g ≫ a = k :=
  (show ContractsMiddle ((ShortComplex.mk f g h.zero).map F) from h.contracts).desc k w

namespace Scene

variable (sc : Scene F)

include sc

lemma preimage (h : Confl F f g) {W : M} {p : W ⟶ Y} (hp : Defl F p) :
    ∃ (K : M) (k : K ⟶ W), Confl F k (p ≫ g) ∧ ∃ q, Defl F q ∧ k ≫ p = q ≫ f := by
  have := sc.add
  have := hp.split
  have := h.infl.split
  obtain ⟨K, k, hk⟩ := sc.ker (hp.comp h.defl)
  obtain ⟨q, hq⟩ := sc.lift_ker h (k ≫ p) (by rw [Category.assoc, hk.zero])
  refine ⟨K, k, hk, q, ?_, hq.symm⟩
  obtain ⟨a, ha⟩ := hk.lift (F.map f ≫ section_ (F.map p)) (by
    rw [Category.assoc, F.map_comp, IsSplitEpi.id_assoc, ← F.map_comp, h.zero, Functor.map_zero])
  refine ⟨⟨⟨a, ?_⟩⟩⟩
  rw [← cancel_mono (F.map f), Category.assoc, ← F.map_comp, hq, F.map_comp,
    ← Category.assoc, ha, Category.assoc, IsSplitEpi.id, Category.comp_id, Category.id_comp]

lemma push [HasBinaryBiproducts M] (hf : Infl F f) {Z : M} (g : X ⟶ Z) :
    ∃ (W : M) (j : Z ⟶ W) (i : Y ⟶ W), Infl F j ∧ g ≫ j = f ≫ i := by
  have := sc.add
  have := hf.split
  let k := biprod.lift f (-g)
  have h₀ : k ≫ biprod.fst = f := biprod.lift_fst _ _
  have h₁ : k ≫ biprod.snd = -g := biprod.lift_snd _ _
  obtain ⟨W, q, hq⟩ := sc.coker ((show Infl F (k ≫ biprod.fst) from h₀.symm ▸ hf).of_comp)
  refine ⟨W, biprod.inr ≫ q, biprod.inl ≫ q, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hq.desc (F.map biprod.fst ≫ retraction (F.map f) ≫ F.map g + F.map biprod.snd)
      (by
        rw [comp_add, ← Category.assoc, ← F.map_comp, h₀, IsSplitMono.id_assoc, ← F.map_comp, h₁,
          Functor.map_neg, add_neg_cancel])
    refine ⟨⟨⟨a, ?_⟩⟩⟩
    rw [F.map_comp, Category.assoc, ha, comp_add, ← Category.assoc, ← F.map_comp, ← F.map_comp,
      biprod.inr_fst, biprod.inr_snd, Functor.map_zero, zero_comp, zero_add, F.map_id]
  · have e := k ≫= (biprod.total =≫ q)
    rw [add_comp, comp_add, Category.assoc, ← Category.assoc k, h₀, Category.assoc biprod.snd,
      ← Category.assoc k, h₁, neg_comp, ← sub_eq_add_neg, Category.id_comp, hq.zero] at e
    exact (sub_eq_zero.mp e).symm

/-- Middle exactness in all additive ground realizations (Barr) factors as
deflation, conflation, inflation. -/
lemma factor_contraction [F.Additive] {S : ShortComplex M} (h : ContractsMiddle (S.map F)) :
    ∃ (I J : M) (p : S.X₁ ⟶ I) (i : I ⟶ S.X₂) (q : S.X₂ ⟶ J) (j : J ⟶ S.X₃),
      Defl F p ∧ Infl F j ∧ p ≫ i = S.f ∧ q ≫ j = S.g ∧ Confl F i q := by
  have := sc.faithful
  obtain ⟨I, p, i, h₁, hp, hi⟩ := sc.factor (f := S.f) h.f
  obtain ⟨J, q, j, h₂, hq, hj⟩ := sc.factor (f := S.g) h.g
  have := hp.epi
  have := hj.mono
  obtain ⟨a, b, h⟩ := h
  change F.obj S.X₂ ⟶ F.obj S.X₁ at a
  change F.obj S.X₃ ⟶ F.obj S.X₂ at b
  refine ⟨I, J, p, i, q, j, hp, hj, h₁, h₂, ?_, hi, hq, a ≫ F.map p, F.map j ≫ b, ?_⟩
  · rw [← cancel_mono j, Category.assoc, h₂, zero_comp, ← cancel_epi p,
      ← Category.assoc, h₁, S.zero, comp_zero]
  · rw [Category.assoc, ← Category.assoc (F.map q), ← F.map_comp, ← F.map_comp, h₁, h₂]
    exact h

end Scene

variable (F)

/-- Closed under kernels, cokernels and images of ground-regular maps. -/
structure Thick (E : ObjectProperty M) : Prop where
  ker {X Y Z : M} {i : X ⟶ Y} {p : Y ⟶ Z} (h : Confl F i p) : E Y → E Z → E X
  coker {X Y Z : M} {i : X ⟶ Y} {p : Y ⟶ Z} (h : Confl F i p) : E X → E Y → E Z
  image {X Y I : M} {p : X ⟶ I} {i : I ⟶ Y} (hp : Defl F p) (hi : Infl F i) :
    E X → E Y → E I

abbrev subscene (E : ObjectProperty M) : E.FullSubcategory ⥤ C := E.ι ⋙ F

variable {F}

lemma confl_subscene {E : ObjectProperty M} {X Y Z : E.FullSubcategory}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : Confl F f.hom g.hom) :
    Confl (subscene F E) f g where
  zero := E.ι.map_injective h.zero
  infl := h.infl
  defl := h.defl
  contracts := h.contracts

lemma Scene.thick (sc : Scene F) {E : ObjectProperty M} (e : Thick F E) :
    Scene (subscene F E) where
  faithful := by have := sc.faithful; unfold subscene; infer_instance
  add := by have := sc.add; unfold subscene; infer_instance
  lift {X Y W i} hi f k hk := by
    obtain ⟨g, hg⟩ := sc.lift (i := i.hom) hi f.hom k hk
    exact ⟨⟨g⟩, E.ι.map_injective hg⟩
  desc {X Y W p} hp f k hk := by
    obtain ⟨g, hg⟩ := sc.desc (p := p.hom) hp f.hom k hk
    exact ⟨⟨g⟩, E.ι.map_injective hg⟩
  ker {X Y p} hp := by
    obtain ⟨K, k, hk⟩ := sc.ker (p := p.hom) hp
    exact ⟨⟨K, e.ker hk X.2 Y.2⟩, ⟨k⟩, confl_subscene hk⟩
  coker {X Y i} hi := by
    obtain ⟨Q, q, hq⟩ := sc.coker (i := i.hom) hi
    exact ⟨⟨Q, e.coker hq X.2 Y.2⟩, ⟨q⟩, confl_subscene hq⟩
  factor {X Y f} h := by
    obtain ⟨I, p, i, hpi, hp, hi⟩ := sc.factor (f := f.hom) h
    exact ⟨⟨I, e.image hp hi X.2 Y.2⟩, ⟨p⟩, ⟨i⟩, E.ι.map_injective hpi, hp, hi⟩

end BSD.P4.Motion

namespace BSD.P4.Motion.Entries

/-! Ground a product of additive categories. -/

/- We use the module `OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Pi`. The Pi-limit constructions used here and in
Families draw on those of
Mathlib.CategoryTheory.Limits.Pi. Credit notice for the source only
(not authors of this file); license copy `LICENSE` at the repository root:

Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

variable {I : Type*} {C : I → Type*} [∀ i, Category* (C i)]

scoped instance [∀ i, HasFiniteProducts (C i)] : HasFiniteProducts (∀ i, C i) := by
  constructor
  intros
  infer_instance

scoped instance [∀ i, Preadditive (C i)] [∀ i, HasFiniteProducts (C i)] :
    HasFiniteBiproducts (∀ i, C i) := .of_hasFiniteProducts

scoped instance [∀ i, Preadditive (C i)] [∀ i, HasFiniteProducts (C i)] :
    HasBinaryBiproducts (∀ i, C i) := .of_hasBinaryProducts

scoped instance [∀ i, IsIdempotentComplete (C i)] : IsIdempotentComplete (∀ i, C i) where
  idempotents_split X p hp := by
    choose Y j e hje hej using fun i =>
      IsIdempotentComplete.idempotents_split (X i) (p i) (congr_fun hp i)
    exact ⟨Y, j, e, funext hje, funext hej⟩

lemma split_mono {X Y : ∀ i, C i} (f : X ⟶ Y) (h : ∀ i, IsSplitMono (f i)) :
    IsSplitMono f :=
  ⟨⟨⟨fun i => retraction (f i), funext fun i => IsSplitMono.id (f i)⟩⟩⟩

lemma split_epi {X Y : ∀ i, C i} (f : X ⟶ Y) (h : ∀ i, IsSplitEpi (f i)) :
    IsSplitEpi f :=
  ⟨⟨⟨fun i => section_ (f i), funext fun i => IsSplitEpi.id (f i)⟩⟩⟩

lemma contracts [∀ i, Preadditive (C i)] (S : ShortComplex (∀ i, C i))
    (h : ∀ i, ContractsMiddle (S.map (Pi.eval C i))) : ContractsMiddle S := by
  choose j k e using h
  exact ⟨j, k, funext e⟩

end BSD.P4.Motion.Entries

end


@[expose] public section

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.Bimod

open P4.Motion

variable {C : Type*} [Category* C] [Preadditive C] (T : Bimod C)
  {X Y Z : C}

namespace Square

variable {T} {f : X ⟶ Y} {g : Y ⟶ Z}
  {x : T.Hom X X} {y : T.Hom Y Y} {z : T.Hom Z Z}

lemma factor [IsSplitEpi f] [IsSplitMono g] (h : T.Equivar (f ≫ g) x z) :
    ∃ y, T.Equivar f x y ∧ T.Equivar g y z := by
  let y := T.post (T.pre g z) (retraction g)
  have hf : T.Equivar f x y := by
    unfold Equivar Square y
    rw [← T.pre_post, ← T.comp_pre, ← h, T.post_post,
      Category.assoc, IsSplitMono.id, Category.comp_id]
  exact ⟨y, hf, hf.cancel_left.mp h⟩

lemma ker {w : f ≫ g = 0} (c : ContractsMiddle (.mk f g w)) (hg : T.Equivar g y z) :
    ∃ x, T.Equivar f x y := by
  obtain ⟨a, b, c⟩ : ∃ a b, a ≫ f + g ≫ b = 𝟙 _ := c
  refine ⟨T.post (T.pre f y) a, ?_⟩
  have h : T.post (T.pre f y) (a ≫ f + g ≫ b) = T.pre f y := by rw [c, T.post_id]
  rwa [T.post_add, ← T.post_post, ← T.post_post, T.pre_post f _ g, hg,
    ← T.comp_pre, w, T.zero_pre, T.zero_post, add_zero] at h

lemma coker {w : f ≫ g = 0} (c : ContractsMiddle (.mk f g w)) (hf : T.Equivar f x y) :
    ∃ z, T.Equivar g y z := by
  obtain ⟨a, b, c⟩ : ∃ a b, a ≫ f + g ≫ b = 𝟙 _ := c
  refine ⟨T.pre b (T.post y g), ?_⟩

  have h : T.post y g = T.pre (a ≫ f + g ≫ b) (T.post y g) := by rw [c, T.id_pre]
  rwa [T.add_pre, T.comp_pre, T.comp_pre, ← T.pre_post f _ g, ← hf,
    T.post_post, w, T.post_zero, T.pre_zero, zero_add] at h

end Square

lemma Mobile.comm {T : Bimod C} {X Y : T.Mobile} (f : X ⟶ Y) : T.Equivar f.1 X.act Y.act := f.2

theorem scene [IsIdempotentComplete C] : Scene T.forget where
  faithful := inferInstance
  add := inferInstance
  lift {X Y W i} hi f k hk := by
    have : IsSplitMono i.1 := hi
    change W.obj ⟶ X.obj at k
    have h : T.Equivar (k ≫ i.1) W.act Y.act :=
      (show f.1 = k ≫ i.1 from hk.symm) ▸ Mobile.comm f
    exact ⟨⟨k, (Mobile.comm i).cancel_right.mp h⟩, Subtype.ext hk⟩
  desc {X Y W p} hp f k hk := by
    have : IsSplitEpi p.1 := hp
    change Y.obj ⟶ W.obj at k
    have h : T.Equivar (p.1 ≫ k) X.act W.act :=
      (show f.1 = p.1 ≫ k from hk.symm) ▸ Mobile.comm f
    exact ⟨⟨k, (Mobile.comm p).cancel_left.mp h⟩, Subtype.ext hk⟩
  ker {X Y p} hp := by
    have : IsSplitEpi p.1 := hp
    obtain ⟨K, i, w, hi, c⟩ := (HasPartialInverse.epi p.1).kernel
    obtain ⟨x, h⟩ := (Mobile.comm p).ker c
    exact ⟨⟨K, x⟩, ⟨i, h⟩, Subtype.ext w, hi, hp, c⟩
  coker {X Y i} hi := by
    have : IsSplitMono i.1 := hi
    obtain ⟨Q, p, w, hp, c⟩ := (HasPartialInverse.mono i.1).cokernel
    obtain ⟨x, h⟩ := (Mobile.comm i).coker c
    exact ⟨⟨Q, x⟩, ⟨p, h⟩, Subtype.ext w, hi, hp, c⟩

  factor {X Y f} h := by
    obtain ⟨I, p, i, hpi, hp, hi⟩ := HasPartialInverse.factor (f := f.1) h
    obtain ⟨x, h₁, h₂⟩ := (show T.Equivar (p ≫ i) X.act Y.act from hpi.symm ▸ Mobile.comm f).factor
    exact ⟨⟨I, x⟩, ⟨p, h₁⟩, ⟨i, h₂⟩, Subtype.ext hpi, hp, hi⟩

instance [HasFiniteBiproducts C] : HasBinaryBiproducts T.Mobile := .of_hasBinaryProducts

end BSD.Bimod

end
end OAI.NumberTheory.BirchSwinnertonDyer
