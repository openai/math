module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalGroup
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import OAI.NumberTheory.Transcendence.Groups.Group.Rational

/-!
# Rational groups: basic API, subgroups, images

Using `OAI.NumberTheory.Transcendence.Groups`. As in the release we use subgroups in GL
(possibly with `.subgroupOf` for the variant inside the group).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

variable {G H L : QGrp}

lemma mem_pts_iff {R : Type} [Field R] [Algebra R ℂ] {g : G} :
    g ∈ G.pts R ↔ ∀ σ, Fixes σ R → G.gal σ g = g :=
  mem_subpoints.trans (forall_congr' fun _ => forall_congr' fun _ =>
    ⟨fun h => Subtype.ext h, fun h => congrArg (fun x : G => x.val) h⟩)

lemma affine (G : QGrp) : Affine G := G.closed.affine

attribute [scoped instance] affine

namespace Hom

variable (f : G.Hom H)

lemma ext_fun {f g : G.Hom H} (h : ∀ x, f x = g x) : f = g :=
  Hom.ext (MonoidHom.ext h)

lemma comp_apply (g : H.Hom L) (x) : g.comp f x = g (f x) := rfl

lemma regular_rep : Regular f.rep := f.regular.subtype_val

lemma rationalOn_rep : RationalOn ℚ f.rep :=
  fun σ _ x hx _ => congrArg Subtype.val (f.gal σ ⟨x,hx⟩).symm

lemma mem_pts {R : Type} [Field R] [Algebra R ℂ] {g : G} (hg : g ∈ G.pts R) :
    f g ∈ H.pts R := by
  rw [mem_pts_iff] at *
  intro σ hσ
  rw [← f.gal, hg _ hσ]

def pts (R : Type) [Field R] [Algebra R ℂ] : G.pts R →* H.pts R :=
  (f.hom.comp (G.pts R).subtype).codRestrict _ (fun g => f.mem_pts g.property)

lemma pts_val {R : Type} [Field R] [Algebra R ℂ] (g : G.pts R) :
    (f.pts R g).val = f g.val := rfl

lemma continuous : Continuous f := f.regular.continuous_euclidean

lemma zClosed_range : ZClosed (range f) :=
  f.regular.zClosed_monoidHom_range

lemma inducing (hf : Function.Injective f) : ZInducing f :=
  f.regular.zInducing_of_injective hf

lemma factor (hf : Function.Surjective f) (g : G.Hom L) (h : ∀ x, f x = 1 → g x = 1) :
    ∃ k : H.Hom L, ∀ x, k (f x) = g x := by
  obtain ⟨k,hk,e⟩ := f.regular.exists_factor hf g.regular (fun x => h x)
  have he : ∀ x, k (f x) = g x := fun x => DFunLike.congr_fun e x
  refine ⟨⟨k,hk,?_⟩,he⟩
  intro σ y
  obtain ⟨x,rfl⟩ := hf y
  rw [← f.gal, he, he, g.gal]

lemma inverse (hf : Function.Bijective f) :
    ∃ k : H.Hom G, (∀ x, k (f x) = x) ∧ ∀ y, f (k y) = y := by
  obtain ⟨k,hk⟩ := f.factor hf.2 G.id fun x hx => hf.1 (hx.trans (map_one f.hom).symm)
  change ∀ x, k (f x) = x at hk
  exact ⟨k,hk,hf.2.forall.mpr fun x => congrArg f.hom (hk x)⟩

end Hom

/-- Rational subgroup. -/
@[ext] structure QSub (G : QGrp) where
  sub : Subgroup (GL G.n ℂ)
  closed : ZClosed (sub : Set (GL G.n ℂ))
  rational : DefinedOver ℚ (sub : Set (GL G.n ℂ))
  le : sub ≤ G.sub

namespace QSub

variable (S : G.QSub)

abbrev group : QGrp := ⟨G.n, S.sub, S.closed, S.rational⟩

abbrev inside := S.sub.subgroupOf G.sub

def inc : S.group.Hom G where
  hom := Subgroup.inclusion S.le
  regular := regular_subtype_val.subtype_mk _
  gal _ _ := rfl

lemma injective : Function.Injective S.inc := Subgroup.inclusion_injective S.le

lemma range : Set.range S.inc = S.inside :=
  Set.ext fun g => ⟨by rintro ⟨h,rfl⟩; exact h.property, fun hg => ⟨⟨_,hg⟩,rfl⟩⟩

end QSub

namespace Hom

variable (f : G.Hom H)

def into (S : H.QSub) (h : ∀ g, (f g).val ∈ S.sub) : G.Hom S.group where
  hom := f.rep.codRestrict _ h
  regular := f.regular_rep.subtype_mk _
  gal σ g := Subtype.ext (congrArg (fun x : H => x.val) (f.gal σ g))

/-- Image. -/
abbrev im : H.QSub where
  sub := f.rep.range
  closed := f.regular_rep.zClosed_monoidHom_range
  rational := f.rationalOn_rep.definedOver_range G.rational
  le := by rintro _ ⟨x,rfl⟩; exact (f x).property

/-- Surjection onto image. -/
abbrev toIm : G.Hom f.im.group := f.into f.im fun g => ⟨g,rfl⟩

lemma inc_toIm (g) : f.im.inc (f.toIm g) = f g := rfl

lemma comp_toIm : f.im.inc.comp f.toIm = f := ext_fun fun _ => rfl

lemma surj_toIm : Function.Surjective f.toIm := by
  rintro ⟨_,g,rfl⟩
  exact ⟨g,rfl⟩

lemma lift (hf : Function.Injective f) (g : L.Hom H) (h : ∀ x, g x ∈ range f) :
    ∃ k : L.Hom G, ∀ x, f (k x) = g x := by
  obtain ⟨r,-,hr⟩ := f.toIm.inverse
    ⟨fun _ _ e => hf (congrArg f.im.inc.hom e), f.surj_toIm⟩
  let l := g.into f.im (fun x => (h x).imp fun _ => congrArg Subtype.val)
  exact ⟨r.comp l, fun x => congrArg f.im.inc.hom (hr (l x))⟩
