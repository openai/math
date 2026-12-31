module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-! # Morphism property basics; representable -/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable (k) in
/-- Morphism property (like `MorphismProperty`, with implicit arguments
rather than strict implicit so one can pass e.g. `Representable`). -/
abbrev MorProp := ∀ {X Y : Space k}, (X ⟶ Y) → Prop

class BaseStable (P : MorProp k) : Prop where
  base {X Y Z W : Space k} {f : X ⟶ Z} {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (h : P f) (sq : IsPullback a b f g) : P b

class CompStable (P : MorProp k) : Prop where
  id (X : Space k) : P (𝟙 X)
  comp {X Y Z : Space k} {f : X ⟶ Y} {g : Y ⟶ Z} : P f → P g → P (f ≫ g)

/-- Locality on the target for the Zariski topology. -/
class TargetLocal (P : MorProp k) : Prop where
  mk_local {X Y : Space k} {f : X ⟶ Y} (hz : RelZariski f)
    (h : ∀ ⦃A⦄ (y : Y A),
      ZLocal A fun φ => P (pb.snd f (ofPoint (Y.map φ y)))) : P f

instance : BaseStable (k := k) RelZariski where
  base h sq := Relative.base h sq


namespace BaseStable

variable (P : MorProp k) [BaseStable P] {f : X ⟶ Z}

lemma pb_snd (h : P f) (g : Y ⟶ Z) : P (pb.snd f g) :=
  base (P := P) h (pb.isPullback f g)

lemma pb_fst (h : P f) (g : Y ⟶ Z) : P (pb.fst g f) :=
  base (P := P) h (pb.isPullback g f).flip

/-- Testing a property on a base change grants it on all base changes
factoring through that one. -/
lemma factor {T U : Space k} {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) (h : P b)
    {g' : T ⟶ Z} {a' : U ⟶ X} {b' : U ⟶ T}
    (sq' : IsPullback a' b' f g')
    (i : T ⟶ Y) (e : i ≫ g = g') :
    P b' := by
  subst g'
  exact base (P := P) h (sq'.of_right' sq)

lemma pb_factor {g : Y ⟶ Z} (h : P (pb.snd f g))
    {g' : W ⟶ Z} (i : W ⟶ Y) (e : i ≫ g = g') :
    P (pb.snd f g') :=
  factor P (pb.isPullback _ _) h (pb.isPullback _ _) i e

lemma of_iso [CompStable P] (f : X ⟶ Y) [IsIso f] : P f :=
  base (P := P) (CompStable.id _) (show IsPullback _ f (𝟙 Y) (𝟙 Y) from
    IsPullback.of_vert_isIso (show CommSq f f _ _ from ⟨rfl⟩))

end BaseStable

lemma RelZariski.dom {f : X ⟶ Y} (h : RelZariski f) [Zariski Y] :
    Zariski X := by
  refine Zariski.mk_glue fun {A S} hS =>
    Gluable.of_base f (Zariski.gluable _ hS) (fun y => ?_)
  have : Zariski (pb f (ofPoint y)) := h (pb.isPullback _ _)
  exact Zariski.gluable _ hS

lemma relZariski [Zariski X] [ZariskiSep Y] (f : X ⟶ Y) :
    RelZariski f :=
  fun _ _ _ _ _ sq => Zariski.of_isPullback sq

lemma RelZariski.base {f : X ⟶ Z} (h : RelZariski f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y} (sq : IsPullback a b f g) :
    RelZariski b :=
  BaseStable.base (P := RelZariski) h sq

lemma RelZariski.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : RelZariski f) (k : RelZariski g) :
    RelZariski (f ≫ g) := by
  intro A T a b j sq
  have : Zariski (pb g j) := k (pb.isPullback g j)
  exact (h.base (sq.of_bot' (pb.isPullback g j))).dom

lemma OpenImm.relZariski {f : X ⟶ Y} (h : OpenImm f) : RelZariski f :=
  fun _ _ _ _ _ sq => Zariski.of_openImm (h.base sq)

instance : CompStable (k := k) RelZariski where
  id _ := (OpenImm.of_isIso _).relZariski
  comp := RelZariski.comp


/-- The property holds locally on the target of any test-pullback. -/
def HoldsLocally (P : MorProp k) (f : X ⟶ Y) : Prop :=
  ∀ ⦃A⦄ (y : Y A), ZLocal A fun φ => P (pb.snd f (ofPoint (Y.map φ y)))

lemma HoldsLocally.test {P : MorProp k} [BaseStable P] {f : X ⟶ Y}
    (h : HoldsLocally P f) {A : CommAlgCat.{0} k}
    {i : W ⟶ X} {g : W ⟶ Spec A} {j : Spec A ⟶ Y}
    (sq : IsPullback i g f j) :
    ZLocal A fun φ => P (pb.snd g (Spec.map φ)) := by
  refine (h (j.app (𝟙 _))).mono fun φ hφ => ?_
  rw [ofPoint_map, ofPoint_app_id] at hφ
  exact BaseStable.factor P (pb.isPullback _ _) hφ
    ((pb.isPullback _ _).paste_horiz sq) (𝟙 _) (Category.id_comp _)

lemma TargetLocal.of_relative
    (Q : RelProperty k)
    (h : ∀ {A} {T : Space k} [Zariski T] (g : T ⟶ Spec A),
      (ZLocal A fun φ => Relative Q (pb.snd g (Spec.map φ))) → Q g) :
    TargetLocal (Relative Q) := by
  let : BaseStable (Relative Q) := ⟨fun hf sq => hf.base sq⟩
  constructor
  intro X Y f hz hf A T i g j sq
  have : Zariski T := hz sq
  exact h g (HoldsLocally.test (P := Relative Q) hf sq)

namespace TargetLocal

variable (P : MorProp k) [TargetLocal P] [BaseStable P] {f : X ⟶ Y}

lemma of_joint {ι : Type*} {Z : ι → Space k} {a : ∀ i, Z i ⟶ Y}
    (hz : RelZariski f) (ha : ZarJoint a) (h : ∀ i, P (pb.snd f (a i))) :
    P f := by
  refine mk_local (P := P) hz fun _ y => (ha y).mono ?_
  rintro _ φ ⟨i, z, e⟩
  exact BaseStable.pb_factor P (h i) (ofPoint z) (by rw [ofPoint_comp, e])

lemma of_surj {a : Z ⟶ Y} (hz : RelZariski f) (ha : ZarSurj a)
    (h : P (pb.snd f a)) : P f :=
  of_joint P hz ha.joint (fun _ => h)

lemma of_chart [IsScheme Y] (hz : RelZariski f)
    (h : ∀ ⦃A⦄ (y : Y A), IsChart y → P (pb.snd f (ofPoint y))) : P f :=
  of_joint P hz Chart.joint (fun c => h c.x c.isChart)

omit [BaseStable P] in
lemma of_zLocal {A : CommAlgCat.{0} k} {g : X ⟶ Spec A}
    (hz : RelZariski g)
    (h : ZLocal A fun φ => P (pb.snd g (Spec.map φ))) :
    P g :=
  mk_local (P := P) hz fun _ y => h.base y

end TargetLocal
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}
variable {A B C : CommAlgCat.{0} k}

instance : BaseStable (k := k) Representable where
  base h sq := Relative.base h sq

lemma Representable.base {f : X ⟶ Z} (h : Representable f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) : Representable b :=
  BaseStable.base (P := Representable) h sq

lemma Representable.pb_snd {f : X ⟶ Z} (h : Representable f) (g : Y ⟶ Z) :
    Representable (pb.snd f g) :=
  h.base (pb.isPullback f g)

lemma Representable.pb_fst {f : X ⟶ Z} (h : Representable f) (g : Y ⟶ Z) :
    Representable (pb.fst g f) :=
  h.base (pb.isPullback g f).flip

lemma Representable.relZariski {f : X ⟶ Y} (h : Representable f) : RelZariski f :=
  fun _ _ _ _ _ sq => (h sq).toZariski

lemma OpenImm.representable {f : X ⟶ Y} (h : OpenImm f) : Representable f :=
  fun _ _ _ _ _ sq => (h.base sq).scheme

lemma Representable.scheme {f : X ⟶ Y} (h : Representable f) [IsScheme Y] :
    IsScheme X := by
  have := h.relZariski.dom
  exact IsScheme.of_base_chart f fun _ _ _ => h (pb.isPullback _ _)

lemma Representable.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Representable f) (hg : Representable g) :
    Representable (f ≫ g) := by
  intro A T a b j sq
  have : IsScheme (pb g j) := hg (pb.isPullback g j)
  exact (hf.base (sq.of_bot' (pb.isPullback g j))).scheme

instance : CompStable (k := k) Representable where
  id _ := (OpenImm.of_isIso _).representable
  comp := Representable.comp

lemma IsScheme.of_base_local [Zariski X] (f : X ⟶ Spec A)
    (h : ZLocal A fun φ => IsScheme (pb f (Spec.map φ))) :
    IsScheme X := by
  choose s hs using fun p => (h p).exists_away
  refine of_base_cover f (fun p => openImm_toAway (s p)) ?_ (fun p => (hs p).2)
  intro t
  refine ⟨ptSpec A t, ?_⟩
  rw [range_ptMap_Spec_map, range_primeMap_toAway]
  exact (hs _).1

instance : TargetLocal (k := k) Representable := by
  unfold Representable
  refine TargetLocal.of_relative _ ?_
  intro A T _ f h
  exact IsScheme.of_base_local f (h.mono fun _ hf => hf.here)


lemma Spec.map_surjective (f : Spec A ⟶ Spec B) :
    ∃ φ, Spec.map φ = f :=
  ⟨_, ofPoint_app_id f⟩

lemma IsAffine.of_pullback_spec
    {a : W ⟶ Spec A} {b : W ⟶ Spec B}
    {f : Spec A ⟶ Spec C} {g : Spec B ⟶ Spec C}
    (sq : IsPullback a b f g) : IsAffine W := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
  exact ⟨_, ⟨(IsPushout.of_hasPushout φ ψ).spec.isoIsPullback _ _ sq⟩⟩

lemma IsAffine.of_pullback {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g)
    (hX : IsAffine X) (hY : IsAffine Y) (hZ : IsAffine Z) :
    IsAffine W := by
  obtain ⟨A, ⟨x⟩⟩ := hX
  obtain ⟨B, ⟨y⟩⟩ := hY
  obtain ⟨C, ⟨z⟩⟩ := hZ
  have sq' : IsPullback (a ≫ x.inv) (b ≫ y.inv)
      (x.hom ≫ f ≫ z.inv) (y.hom ≫ g ≫ z.inv) := by
    apply sq.of_iso (.refl _) x.symm y.symm z.symm <;> simp
  exact of_pullback_spec sq'

lemma representable_spec [IsScheme X] (f : X ⟶ Spec A) :
    Representable f := by
  intro B T i g j sq
  have : Zariski T := Zariski.of_isPullback sq
  refine IsScheme.of_base_chart i ?_
  intro C x hx
  exact (IsAffine.of_pullback_spec
    ((pb.isPullback i (ofPoint x)).paste_horiz sq.flip)).scheme

lemma representable [IsScheme X] [IsScheme Y] (f : X ⟶ Y) :
    Representable f := by
  refine TargetLocal.of_chart Representable (relZariski f) ?_
  intro A y hy
  have := (hy.pb_fst f).scheme
  exact representable_spec _

lemma IsScheme.of_pullback {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) [IsScheme X] [IsScheme Y] [IsScheme Z] :
    IsScheme W :=
  ((representable f).base sq).scheme

instance (f : X ⟶ Z) (g : Y ⟶ Z) [IsScheme X] [IsScheme Y] [IsScheme Z] :
    IsScheme (pb f g) :=
  .of_pullback (pb.isPullback _ _)

instance [IsScheme X] [IsScheme Y] : IsScheme (X ×ₛ Y) :=
  .of_pullback (prod.isPullback _ _)

end OAI.NumberTheory.Langlands.AG
