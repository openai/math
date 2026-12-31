module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Sonic.Chime
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesView

/-!
Test presentation aligned with a structure ring (voice).
Read the base map on arrows across voices from functions; cartesian lifting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

namespace Sonic

open Function Opposite Limits

variable {k l : Type} [Field k] [Field l]
variable {D : Display k} {E : Display l}
variable {C : Type 2} [Category.{1} C]

/-- Test presentation with structure-ring comparison. -/
structure Voice (q : C ⥤ E.Sh) where
  k : Type
  [field : Field k]
  D : Display k
  [prest : IsPrest D]
  p : C ⥤ D.Sh
  c : Chime p
  w : Across p q
  e : Retag k l
  line (A) (x : k) : w.ring A (algebraMap k _ x) = algebraMap l _ (e.equiv x)

attribute [instance] Voice.field Voice.prest

variable {q : C ⥤ E.Sh}

/-- An object identifying common functions with an affine algebra. -/
structure Pulse (q : C ⥤ E.Sh) (S : Aff l) where
  obj : C
  hear : notes (q.obj obj) →ₐ[l] S.unop
  bij : Bijective hear

namespace Pulse

variable {S T U : Aff l} {x : Pulse q S} {y : Pulse q T} {z : Pulse q U}

/-- Read the underlying affine arrow. -/
def raw (f : x.obj ⟶ y.obj) : S ⟶ T :=
  (CommAlgCat.ofHom ((x.hear.comp (sub (q.map f))).comp
    (AlgEquiv.ofBijective y.hear y.bij).symm.toAlgHom)).op

lemma raw_acts (f : x.obj ⟶ y.obj) b :
    x.hear (sub (q.map f) b) = coeff (raw f) (y.hear b) :=
  congrArg (x.hear.comp (sub (q.map f))) ((AlgEquiv.ofBijective y.hear y.bij).symm_apply_apply b).symm

lemma raw_eq (f : x.obj ⟶ y.obj) {p : S ⟶ T}
    (h : ∀ b, x.hear (sub (q.map f) b) = coeff p (y.hear b)) :
    raw f = p := by

  apply Quiver.Hom.unop_inj
  ext t
  obtain ⟨b,rfl⟩ := y.bij.2 t
  exact (raw_acts f b).symm.trans (h b)

lemma raw_id (x : Pulse q S) : raw (𝟙 x.obj) = 𝟙 S :=
  raw_eq _ (fun _ => by rw [q.map_id]; rfl)

lemma raw_comp (f : x.obj ⟶ y.obj) (g : y.obj ⟶ z.obj) :
    raw (f ≫ g) = raw f ≫ raw g :=
  raw_eq _ (fun _ => by rw [q.map_comp,sub_comp,raw_acts,raw_acts]; rfl)

end Pulse

namespace Voice

variable (v : Voice q)
variable {X Y : v.D.Test} {A B : C}

abbrev base (X : v.D.Test) := v.e.obj X.base

/-- Evaluate common functions in this voice. -/
def ring (a : v.c.obj X ⟶ A) : notes (q.obj A) →ₐ[l] (v.base X).unop where
  __ := (val (v.c.point a)).toRingHom.comp (v.w.ring A).symm.toRingHom
  commutes' z := by
    obtain ⟨t,rfl⟩ := v.e.equiv.surjective z
    change val _ ((v.w.ring A).symm (algebraMap l _ _)) = _
    rw [← v.line,(v.w.ring A).symm_apply_apply,AlgHom.commutes]
    exact (v.e.algebraMap_eq X.base t).symm

lemma ring_note (a : v.c.obj X ⟶ A) x :
    v.ring a (v.w.ring A x) = val (v.c.point a) x :=
  congrArg (val (v.c.point a)) ((v.w.ring A).symm_apply_apply x)

lemma ring_post (a : v.c.obj X ⟶ A) (b : A ⟶ B) y :
    v.ring (a ≫ b) y = v.ring a (sub (q.map b) y) := by
  obtain ⟨y,rfl⟩ := (v.w.ring B).surjective y
  rw [← v.w.natural,v.ring_note,v.ring_note,v.c.point_post,val_sub]

lemma ring_pre (f : X ⟶ Y) (a : v.c.obj Y ⟶ A) y :
    v.ring (v.c.map f ≫ a) y = coeff (v.e.map (baseMap f)) (v.ring a y) := by
  obtain ⟨y,rfl⟩ := (v.w.ring A).surjective y
  rw [v.ring_note,v.ring_note,v.c.point_pre,val_res]
  rfl

lemma ring_ext {x y : notes (q.obj A)}
    (h : ∀ {X} (a : v.c.obj X ⟶ A), v.ring a x = v.ring a y) : x = y := by
  apply (v.w.ring A).symm.injective
  apply val_ext
  intro X z
  obtain ⟨a,rfl⟩ := v.c.point_bij.2 z
  exact h a

abbrev pulse (X : v.D.Test) : Pulse q (v.base X) where
  obj := v.c.obj X
  hear := v.ring (𝟙 _)
  bij := (v.c.val_bij X).comp (v.w.ring _).symm.bijective

variable {S : Aff l} (z : Pulse q S)

abbrev beat (a : v.c.obj X ⟶ z.obj) : v.base X ⟶ S :=
  Pulse.raw (x := v.pulse X) a

lemma ring_beat (a : v.c.obj X ⟶ z.obj) b :
    v.ring a b = coeff (v.beat z a) (z.hear b) := by
  conv_lhs => rw [← Category.id_comp a,v.ring_post]
  exact Pulse.raw_acts (x := v.pulse X) a b

lemma beat_post {T} (y : Pulse q T) (a : v.c.obj X ⟶ y.obj) (b : y.obj ⟶ z.obj) :
    v.beat z (a ≫ b) = v.beat y a ≫ Pulse.raw b :=
  Pulse.raw_comp (x := v.pulse X) a b

lemma beat_map (f : X ⟶ Y) :
    v.beat (v.pulse Y) (v.c.map f) = v.e.map (baseMap f) := by
  apply Pulse.raw_eq
  intro b
  simpa [pulse,← v.ring_post] using v.ring_pre f (𝟙 _) b

lemma beat_pre (f : X ⟶ Y) (a : v.c.obj Y ⟶ z.obj) :
    v.beat z (v.c.map f ≫ a) = v.e.map (baseMap f) ≫ v.beat z a := by
  rw [v.beat_post z (v.pulse Y), v.beat_map]

lemma beat_ext {T} (p r : S ⟶ T)
    (h : ∀ {X} (a : v.c.obj X ⟶ z.obj),
      Locally X fun _ f => v.beat z (v.c.map f ≫ a) ≫ p = v.beat z (v.c.map f ≫ a) ≫ r) :
    p = r := by
  apply Quiver.Hom.unop_inj
  ext t
  change coeff p t = coeff r t
  obtain ⟨x,hx⟩ := z.bij.2 (coeff p t)
  obtain ⟨y,hy⟩ := z.bij.2 (coeff r t)
  suffices x = y by rw [← hx,← hy,this]
  apply v.ring_ext
  intro X a
  apply Locally.eq (X := X) v.D.isSheaf_functions
  refine (h a).mono ?_
  intro _ f e
  change coeff (v.e.map (baseMap f)) (v.ring a x) = coeff (v.e.map (baseMap f)) (v.ring a y)
  rw [← v.ring_pre,← v.ring_pre,v.ring_beat z,v.ring_beat z,hx,hy]
  exact congrArg (fun u => coeff u t) e

lemma cart_un {W} {f : X ⟶ Y} (hf : Cartesian f)
    (a b : v.c.obj W ⟶ v.c.obj X)
    (over : v.beat (v.pulse X) a = v.beat (v.pulse X) b)
    (equal : a ≫ v.c.map f = b ≫ v.c.map f) :
    a = b := by
  apply v.c.sep
  refine ((v.c.full a).and (v.c.full b)).bind ?_
  rintro Z i ⟨⟨u,hu⟩,w,hw⟩
  have e : v.c.map (u ≫ f) = v.c.map (w ≫ f) := by simp [hu,hw,equal]
  have t : baseMap u = baseMap w := v.e.map_bijective.1 (by
    rw [← v.beat_map,← v.beat_map,hu,hw,v.beat_pre,v.beat_pre,over])
  refine (v.c.faithful e).mono ?_
  intro Z' j ej
  have h : j ≫ u = j ≫ w := hf.ext (by simp [t]) (by simpa using ej)
  simpa [hu,hw] using congrArg v.c.map h

/-- Lift preserving the specified base. -/
lemma cart {f : X ⟶ Y} (hf : Cartesian f)
    (g : z.obj ⟶ (v.pulse Y).obj) (p : S ⟶ v.base X)
    (h : Pulse.raw g = p ≫ v.e.map (baseMap f)) :
    ∃! k : z.obj ⟶ (v.pulse X).obj, k ≫ v.c.map f = g ∧ Pulse.raw k = p := by
  let R {W} (a : v.c.obj W ⟶ z.obj) (b : v.c.obj W ⟶ v.c.obj X) :=
    b ≫ v.c.map f = a ≫ g ∧ v.beat (v.pulse X) b = v.beat z a ≫ p

  have ex {W} (a : v.c.obj W ⟶ z.obj) :
      Locally W (fun _ i => ∃ b, R (v.c.map i ≫ a) b) := by
    refine (v.c.full (a ≫ g)).mono ?_
    rintro W' i ⟨u,hu⟩
    obtain ⟨s,hs⟩ := v.e.map_bijective.2 (v.beat z (v.c.map i ≫ a) ≫ p)
    have e : baseMap u = s ≫ baseMap f := v.e.map_bijective.1 (by
      rw [← v.beat_map,hu,← Category.assoc,v.beat_post _ z,h,v.e.map_comp,hs,Category.assoc])
    obtain ⟨w,hw,t⟩ := hf.exists_lift _ _ e
    exact ⟨v.c.map w,by rw [← v.c.map_comp,hw,hu,Category.assoc],
      by rw [v.beat_map,t,hs]⟩
  obtain ⟨k,hk⟩ := v.c.build R ex
    (by rintro _ _ i a b ⟨ha,hb⟩; constructor <;> simp [ha,hb,v.beat_pre])
    (fun _ b c rb rc => v.cart_un hf b c (rb.2.trans rc.2.symm) (rb.1.trans rc.1.symm))
  refine ⟨k,⟨v.c.ext (fun a => v.c.sep ((ex a).mono ?_)),v.beat_ext z _ _ ?_⟩,?_⟩
  · rintro _ i ⟨b,r⟩
    simpa [← hk _ _ r] using r.1
  · intro _ a
    refine (ex a).mono ?_
    rintro _ i ⟨b,r⟩
    rw [← v.beat_post,hk _ _ r,r.2]
  · rintro b ⟨e,hb⟩
    exact v.c.ext fun a => (hk _ _ ⟨by simp [e], by rw [v.beat_post _ z,hb]⟩).symm
