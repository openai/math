module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Descent
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Spec

/-!
# Weil descent of representability

For i : K/k finite, represent the pulled family functors
T ↦ Pic^0(T × S) for S = K, K × K by restrictions of scalars.
An equalizer represents the neutral functor by fpqc descent.
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
variable {A D : AGp (Sp k)} {D' : AGp (Sp K)} {P : Lines X (over D.alg)}

variable {S S' : Over (Sp k)} {R R' : SchFT k}

/-- Represents the pulled functor. -/
private structure ResRep (X : SchFT k) (x : star k ⟶ X) (S : Over (Sp k))
    (R : SchFT k) where
  e (T : Over (Sp k)) : (T ⟶ over R) ≃ picZero X x (T ⨯ S)
  nat {T U : Over (Sp k)} (f : T ⟶ U) (a : U ⟶ over R) :
    specializeZero X x (prod.map f (𝟙 S)) (e U a) = e T (f ≫ a)

private lemma sz (f : T ⟶ U) (g : U ⟶ V) (L : picZero X x V) :
    specializeZero X x f (specializeZero X x g L) = specializeZero X x (f ≫ g) L :=
  Subtype.ext (specializeLine_specializeLine ..)

variable {x' : star K ⟶ X'} {P' : Lines X' (over D'.alg)}

private def readQ {u : T.left ⟶ Sp K} (Q : picZero X x (down i (over D'.alg)))
    (hu : u ≫ i = T.hom) (a : Sec D' u) : picZero X x T :=
  specializeZero X x (Over.homMk a.hom (show _ ≫ D'.alg.π ≫ i = _ by rw [← Category.assoc, a.over, hu])) Q

private lemma readQ_nat {t : T.left ⟶ Sp K} {u : U.left ⟶ Sp K}
    (Q : picZero X x (down i (over D'.alg))) (f : T ⟶ U) (hf : f.left ≫ u = t)
    (ht : t ≫ i = T.hom) (hu : u ≫ i = U.hom) (a : Sec D' u) :
    specializeZero X x f (readQ Q hu a) = readQ Q ht (Sec.pull f.left hf a) :=
  sz ..

private lemma exists_Q (c : SFT.Cart i X' X)
    (hx : x'.hom ≫ c.hom = i ≫ x.hom)
    (r : RepresentsZero X' x' D' P') :
    ∃ Q : picZero X x (down i (over D'.alg)),
      ∀ (T : Over (Sp k)) (u : T.left ⟶ Sp K) (hu : u ≫ i = T.hom),
        Function.Bijective (readQ Q hu) := by
  obtain ⟨Q,e⟩ := (promoteZero c hx _).surjective ⟨P',r.neutral,r.based⟩
  refine ⟨Q,?_⟩
  suffices ∀ T' : Over (Sp K), Function.Bijective
      (readQ (T := down i T') Q (u := T'.hom) rfl) by
    rintro ⟨Z,_,t⟩ u hu
    change Z ⟶ Sp K at u
    change u ≫ i = t at hu
    subst t
    exact this (Over.mk u)
  intro T'
  apply ((promoteZero c hx T').bijective.of_comp_iff' _).mp
  convert (r.equiv T').bijective using 1
  ext a : 2
  change promote c T' (specializeLine X (downMap i (secOver D' T' a)) Q.val) =
    specializeLine X' (secOver D' T' a) P'
  rw [← specialize_promote]
  exact congrArg (specializeLine X' _) (congrArg Subtype.val e)

private lemma exists_res [WeilTheory] (c : SFT.Cart i X' X)
    (hx : x'.hom ≫ c.hom = i ≫ x.hom)
    [IsProjective D'.alg.π] (r : RepresentsZero X' x' D' P')
    [IsFinite S.hom] [Flat S.hom] (s : S ⟶ Over.mk i) :
    ∃ R, Nonempty (ResRep X x S R) := by
  obtain ⟨Q,hQ⟩ := exists_Q c hx r
  let G := D'.baseChange s.left
  let b := D'.cart s.left
  have : IsProjective G.alg.π :=
    MorphismProperty.of_isPullback b.alg.pb inferInstance
  obtain ⟨A,⟨w⟩⟩ := WeilTheory.exists_res S.hom G (IsProjective.isQuasiProjective _)
  let u (T : Over (Sp k)) := (prod.snd : T ⨯ S ⟶ S).left ≫ s.left
  have hu (T) : u T ≫ i = _ := Over.w (prod.snd ≫ s)
  refine ⟨A.alg, ⟨⟨fun T =>
    (secOver A T).symm.trans <|
    (w.equiv (prod_pb T S)).toEquiv.trans <|
    (Sec.cart b rfl).toEquiv.trans <|
    Equiv.ofBijective _ (hQ _ _ (hu T)), ?_⟩⟩⟩
  intro T U f a
  have hs := congrArg Over.Hom.left ((prod.map_snd f (𝟙 S)).trans (Category.comp_id _))
  rw [Over.comp_left] at hs
  have hu' : (prod.map f (𝟙 S)).left ≫ u U = u T :=
    (Category.assoc ..).symm.trans (hs =≫ s.left)
  refine (readQ_nat Q (prod.map f (𝟙 S)) hu' (hu T) (hu U)
    (Sec.cart b rfl (w.proj _ (prod_pb U S).w ((secOver A U).symm a)))).trans ?_
  rw [Sec.pull_cart _ hs, ← w.natural (prod_pb U S).w (prod_pb T S).w (Over.w f) hs
    (congrArg Over.Hom.left (prod.map_fst f (𝟙 S)).symm)]
  rfl

private lemma along (r : ResRep X x S R) (r' : ResRep X x S' R') (p : S' ⟶ S) :
    ∃ g : over R ⟶ over R',
      ∀ (T) (a : T ⟶ over R),
        specializeZero X x (prod.map (𝟙 T) p) (r.e T a) = r'.e T (a ≫ g) := by
  obtain ⟨g,hg⟩ := (r'.e _).surjective
    (specializeZero X x (prod.map (𝟙 _) p) (r.e _ (𝟙 _)))
  refine ⟨g,fun T a => ?_⟩
  have he := r.nat a (𝟙 _)
  rw [Category.comp_id] at he
  rw [← r'.nat, hg, ← he, sz, sz, prod.map_map, prod.map_map, Category.id_comp,
    Category.id_comp, Category.comp_id, Category.comp_id]

private lemma eq_sft (f g : over R ⟶ over R') :
    IsSFT (equalizer f g).hom := by
  have : IsSeparated (over R').hom := inferInstanceAs (IsSeparated R'.π)
  have : IsSFT (over R).hom := inferInstanceAs (IsSFT R.π)
  rw [← Over.w (equalizer.ι f g)]
  exact {}

private lemma pb_double (T S : Over (Sp k)) :
    IsPullback (prod.map (𝟙 T) (prod.fst : S ⨯ S ⟶ S)) (prod.map (𝟙 T) prod.snd)
      prod.fst prod.fst := by
  refine IsPullback.mk' (by rw [prod.map_fst, prod.map_fst]) ?_ ?_
  · intro Z a b e f
    refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_)
    · simpa using e =≫ prod.fst
    · simpa using e =≫ prod.snd
    · simpa using f =≫ prod.snd
  · intro Z a b e
    refine ⟨prod.lift (a ≫ prod.fst) (prod.lift (a ≫ prod.snd) (b ≫ prod.snd)),
      prod.hom_ext ?_ ?_, prod.hom_ext ?_ ?_⟩ <;> simp [e]

variable [IsProjective X.π] [Smooth X.π] [ConnectedSpace X.X]
  [FPQC]

private lemma via_equalizer [IsIntegralHom i] (r : ResRep X x (Over.mk i) R)
    (r' : ResRep X x (Over.mk i ⨯ Over.mk i) R') :
    ∃ (Y : SchFT k) (Q : Lines X (over Y)), Presents X x Y Q := by
  obtain ⟨f,hf⟩ := along r r' prod.fst
  obtain ⟨g,hg⟩ := along r r' prod.snd
  let E := equalizer f g
  let e := equalizer.ι f g
  obtain ⟨Q,hQ⟩ := descends_zero i (pb_double E _) (r.e E e) (by
    rw [hf, hg, show e ≫ f = e ≫ g from equalizer.condition f g])
  have key (T) (b : T ⟶ E) (L : picZero X x T) :
      specializeLine X b Q.val = L.val ↔
        r.e T (b ≫ e) = specializeZero X x prod.fst L := by
    rw [← r.nat, ← hQ, sz, prod.map_fst, ← sz, (injective_zero i).eq_iff]
    rw [Subtype.ext_iff]
    rfl
  let Y : SchFT k := { X := E.left, π := E.hom, sft := eq_sft f g }
  refine ⟨Y,Q.val,Q.prop,?_⟩
  intro T L hL
  let Q' : picZero X x T := ⟨L,hL⟩
  obtain ⟨a,ha⟩ := (r.e T).surjective (specializeZero X x prod.fst Q')
  have condition : a ≫ f = a ≫ g := by
    apply (r'.e T).injective
    rw [← hf, ← hg, ha, sz, sz, prod.map_fst, prod.map_fst]
  let b : T ⟶ E := equalizer.lift a condition
  have be : b ≫ e = a := equalizer.lift_ι ..
  refine ⟨b,(key T b Q').mpr (by rw [be, ha]),fun b' hb' => ?_⟩
  exact (cancel_mono e).mp (((r.e T).injective (((key T b' Q').mp hb').trans ha.symm)).trans be.symm)

lemma exists_of_finite [WeilTheory] [IsFinite i] (c : SFT.Cart i X' X)
    (hx : x'.hom ≫ c.hom = i ≫ x.hom)
    [IsProjective D'.alg.π] (r : RepresentsZero X' x' D' P') :
    ∃ D : AGp (Sp k), ∃ Q, RepresentsZero X x D Q := by
  let S := Over.mk i
  have : IsFinite S.hom := inferInstanceAs (IsFinite i)
  have : IsFinite (prod.fst : S ⨯ S ⟶ S).left :=
    MorphismProperty.of_isPullback (prod_pb S S).flip inferInstance
  have : IsFinite (S ⨯ S).hom := by
    rw [← Over.w (prod.fst : S ⨯ S ⟶ S)]
    infer_instance
  obtain ⟨_,⟨r₀⟩⟩ := exists_res c hx r (𝟙 S)
  obtain ⟨_,⟨r₁⟩⟩ := exists_res c hx r (prod.fst : S ⨯ S ⟶ S)
  obtain ⟨_,Q,t⟩ := via_equalizer r₀ r₁
  exact ⟨t.agp,Q,t.represents⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
