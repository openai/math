module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sub

/-! # Supported sheaves and extensions by zero -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site Function

variable {S : Site} {X Y Z W : Spc}

namespace Site.Pt

/-- Point factors through a given morphism. -/
def Hit (p : S.Pt Y) (f : X ⟶ Y) : Prop := ∃ q : S.Pt X, Pt.map q f = p

lemma hit (q : S.Pt X) (f : X ⟶ Y) : (q.map f).Hit f :=
  ⟨q,rfl⟩

lemma hit_iff (p : S.Pt Y) (f : X ⟶ Y) :
    p.Hit f ↔ ∃ q, q ≫ f = p.x := by
  constructor
  · rintro ⟨q,rfl⟩; exact ⟨q.x,rfl⟩
  · rintro ⟨x,e⟩; exact ⟨⟨_,x⟩, congrArg (Pt.mk p.probe) e⟩

lemma map_inj_mono (S : Site) (f : X ⟶ Y) [Mono f] :
    Injective (fun p : S.Pt X => p.map f) := by
  rintro ⟨_,x⟩ ⟨_,y⟩ e
  obtain ⟨rfl,e⟩ := Pt.mk.inj e
  cases (cancel_mono f).mp (eq_of_heq e)
  rfl

lemma hit_base {v : Z ⟶ X} {g : Z ⟶ W} {f : X ⟶ Y} {u : W ⟶ Y}
    (sq : IsPullback v g f u) (q : S.Pt W) :
    q.Hit g ↔ (q.map u).Hit f := by
  rw [hit_iff, hit_iff]
  change _ ↔ ∃ x, x ≫ f = q.x ≫ u
  constructor
  · rintro ⟨x,e⟩; exact ⟨x ≫ v, by rw [Category.assoc,sq.w,← Category.assoc,e]⟩
  · rintro ⟨x,e⟩
    exact ⟨sq.lift x q.x e, sq.lift_snd ..⟩

end Site.Pt

variable {f : X ⟶ Y} {A : Sh S X} {B C D : Sh S Y}

namespace Sh

/-- Stalks zero off the image. -/
def Supported (B : Sh S Y) (f : X ⟶ Y) : Prop :=
  ∀ p : S.Pt Y, ¬p.Hit f → Subsingleton (B.pt p)

/-- `B.Extension f A`: B is extension by zero of A. -/
structure Extension (B : Sh S Y) (f : X ⟶ Y) (A : Sh S X) : Prop where
  support : B.Supported f
  iso : (B.pull f).Iso A

namespace Supported

variable (b : B.Supported f)
include b

lemma mono {g : Z ⟶ Y} (h : ∀ q : S.Pt X, (q.map f).Hit g) : B.Supported g :=
  fun p hp => b p (by rintro ⟨q,rfl⟩; exact hp (h q))

lemma sub {u : C.Hom B} (hu : u.Injective) : C.Supported f := by
  intro p hp
  have := b p hp
  exact (hu p).subsingleton

lemma quotient {u : B.Hom C} (hu : u.Surjective) : C.Supported f := by
  intro p hp
  have := b p hp
  exact (hu p).subsingleton

lemma iso (e : B.Iso C) : C.Supported f := by
  obtain ⟨_,hu⟩ := e
  exact b.quotient hu.surjective

lemma base {v : Z ⟶ X} {g : Z ⟶ W} {u : W ⟶ Y}
    (sq : IsPullback v g f u) : (B.pull u).Supported g :=
  fun q h => b (q.map u) fun e => h ((q.hit_base sq).mpr e)

lemma ext {u v : B.Hom C} (e : u.pull f = v.pull f) : u = v := by
  ext p x
  by_cases hp : p.Hit f
  · obtain ⟨q,rfl⟩ := hp
    exact congrArg (fun w => w.pt q x) e
  · rw [(b p hp).allEq x 0, map_zero, map_zero]

lemma ext' {u v : C.Hom B} (e : u.pull f = v.pull f) : u = v := by
  ext p x
  by_cases hp : p.Hit f
  · obtain ⟨q,rfl⟩ := hp
    exact congrArg (fun w => w.pt q x) e
  · exact (b p hp).allEq ..

lemma injective {u : B.Hom C} (h : (u.pull f).Injective) : u.Injective := by
  intro p
  by_cases hp : p.Hit f
  · obtain ⟨q,rfl⟩ := hp; exact h q
  · exact fun _ _ _ => (b p hp).allEq ..

lemma surjective {u : C.Hom B} (h : (u.pull f).Surjective) : u.Surjective := by
  intro p
  by_cases hp : p.Hit f
  · obtain ⟨q,rfl⟩ := hp; exact h q
  · exact fun _ => ⟨0,(b p hp).allEq ..⟩

lemma bijective (c : C.Supported f) {u : B.Hom C} (h : (u.pull f).Bijective) :
    u.Bijective :=
  fun p => ⟨b.injective h.injective p, c.surjective h.surjective p⟩

lemma exact {u : D.Hom B} {v : B.Hom C} (h : Exact (u.pull f) (v.pull f)) :
    Exact u v := by
  intro p
  by_cases hp : p.Hit f
  · obtain ⟨q,rfl⟩ := hp; exact h q
  · intro x
    rw [(b p hp).allEq x 0]
    exact ⟨fun _ => ⟨0,map_zero _⟩, fun _ => map_zero _⟩

lemma ses (c : C.Supported f) (d : D.Supported f) {u : B.Hom C} {v : C.Hom D}
    (h : SES (u.pull f) (v.pull f)) : SES u v :=
  fun p => ⟨b.injective (fun q => (h q).inj) p, c.exact (fun q => (h q).exact) p,
    d.surjective (fun q => (h q).surj) p⟩

lemma comp {g : Z ⟶ X} (a : (B.pull f).Supported g) : B.Supported (g ≫ f) := by
  intro p hp
  by_cases h : p.Hit f
  · obtain ⟨q,rfl⟩ := h; apply a q; rintro ⟨r,rfl⟩; exact hp (r.hit _)
  · exact b p h

end Supported

lemma Extension.comp (h : B.Extension f A)
    {M : Sh S Z} {g : Z ⟶ X} (k : A.Extension g M) :
    B.Extension (g ≫ f) M :=
  ⟨h.support.comp (k.support.iso h.iso.symm), (h.iso.pull g).trans k.iso⟩

lemma Extension.base (h : B.Extension f A)
    {v : Z ⟶ X} {g : Z ⟶ W} {u : W ⟶ Y}
    (sq : IsPullback v g f u) : (B.pull u).Extension g (A.pull v) := by
  refine ⟨h.support.base sq, ?_⟩
  change (B.pull (g ≫ u)).Iso _
  rw [← sq.w]
  exact h.iso.pull v

end Sh

/-- An embedding: injective on points, and pullback gives equivalence from
supported sheaves. This will hold for immersions. -/
structure Site.Embedded (S : Site) (f : X ⟶ Y) : Prop where
  inj : Injective (fun p : S.Pt X => p.map f)
  full {B C : Sh S Y} : B.Supported f → C.Supported f →
    ∀ u : (B.pull f).Hom (C.pull f), ∃ v : B.Hom C, v.pull f = u
  ess (A : Sh S X) : ∃ B : Sh S Y, B.Extension f A

namespace Site.Embedded

variable (hf : S.Embedded f)

def lift (b : B.Supported f) (c : C.Supported f) (u : (B.pull f).Hom (C.pull f)) : B.Hom C :=
  (hf.full b c u).choose

lemma pull_lift (b : B.Supported f) (c : C.Supported f) (u : (B.pull f).Hom (C.pull f)) :
    (hf.lift b c u).pull f = u :=
  (hf.full b c u).choose_spec

include hf

lemma iso (b : B.Supported f) (c : C.Supported f) (e : (B.pull f).Iso (C.pull f)) :
    B.Iso C := by
  obtain ⟨u,hu⟩ := e
  obtain ⟨v,rfl⟩ := hf.full b c u
  exact ⟨_,b.bijective c hu⟩

lemma unique (b : B.Extension f A) (c : C.Extension f A) : B.Iso C :=
  hf.iso b.support c.support (b.iso.trans c.iso.symm)

lemma split {g : Z ⟶ X} (b : B.Supported (g ≫ f)) :
    B.Supported f ∧ (B.pull f).Supported g :=
  ⟨b.mono (fun r => (r.map g).hit f), fun q h =>
    b (q.map f) (by rintro ⟨r,e⟩; exact h ⟨r,hf.inj e⟩)⟩

lemma comp {g : Y ⟶ Z} (hg : S.Embedded g) : S.Embedded (f ≫ g) where
  inj := hg.inj.comp hf.inj
  full b c u := by
    obtain ⟨b,b'⟩ := hg.split b
    obtain ⟨c,c'⟩ := hg.split c
    obtain ⟨v,rfl⟩ := hf.full b' c' u
    obtain ⟨w,rfl⟩ := hg.full b c v
    exact ⟨w,rfl⟩
  ess M := by
    obtain ⟨_,k⟩ := hf.ess M
    obtain ⟨_,h⟩ := hg.ess _
    exact ⟨_, h.comp k⟩

end Site.Embedded

namespace Sh

variable (A) (hf : S.Embedded f)

/-- Extension by zero. -/
def extend : Sh S Y := (hf.ess A).choose

lemma extension : (A.extend hf).Extension f A := (hf.ess A).choose_spec

lemma supported_extend : (A.extend hf).Supported f := (A.extension hf).support

/-- Restriction isomorphism. -/
def unextend : ((A.extend hf).pull f).Hom A := (A.extension hf).iso.choose

lemma bijective_unextend : (A.unextend hf).Bijective := (A.extension hf).iso.choose_spec

variable {A} {A' A'' : Sh S X}

def Hom.extend (a : A.Hom A') : (A.extend hf).Hom (A'.extend hf) :=
  hf.lift (A.supported_extend hf) (A'.supported_extend hf)
    ((A'.bijective_unextend hf).symm.comp (a.comp (A.unextend hf)))

lemma Hom.unextend_pt (a : A.Hom A') (p : S.Pt X) (x) :
    (A'.unextend hf).pt p ((a.extend hf).pt (p.map f) x) = a.pt p ((A.unextend hf).pt p x) := by
  change (A'.unextend hf).pt p (((a.extend hf).pull f).pt p x) = _
  rw [extend, hf.pull_lift]
  exact (A'.bijective_unextend hf).apply_symm_apply ..

lemma Hom.unextend (a : A.Hom A') :
    (A'.unextend hf).comp ((a.extend hf).pull f) = a.comp (A.unextend hf) := by
  ext; exact a.unextend_pt ..

private lemma ext_unextend {a b : (A.extend hf).Hom (A'.extend hf)}
    (h : ∀ (p : S.Pt X) x, (A'.unextend hf).pt p (a.pt (p.map f) x) =
      (A'.unextend hf).pt p (b.pt (p.map f) x)) : a = b := by
  apply (A.supported_extend hf).ext
  ext p x
  exact (A'.bijective_unextend hf p).1 (h p x)

lemma id_extend : A.id.extend hf = (A.extend hf).id :=
  ext_unextend hf fun _ _ => A.id.unextend_pt ..

lemma Hom.comp_extend (b : A'.Hom A'') (a : A.Hom A') :
    (b.comp a).extend hf = (b.extend hf).comp (a.extend hf) := by
  apply ext_unextend
  intro p x
  simp only [unextend_pt, comp_pt, AddMonoidHom.comp_apply]

lemma Hom.add_extend (a b : A.Hom A') :
    (a+b).extend hf = a.extend hf + b.extend hf := by
  apply ext_unextend
  intro p x
  simp only [unextend_pt, add_pt, AddMonoidHom.add_apply, map_add]

lemma Hom.zero_extend : (0 : A.Hom A').extend hf = 0 := by
  apply ext_unextend
  intro p x
  simp only [unextend_pt, zero_pt, AddMonoidHom.zero_apply, map_zero]


lemma Hom.Injective.extend {a : A.Hom A'} (ha : a.Injective) : (a.extend hf).Injective := by
  apply (A.supported_extend hf).injective
  intro p x y e
  apply (A.bijective_unextend hf p).1
  apply ha p
  rw [← a.unextend_pt, ← a.unextend_pt]
  exact congrArg _ e

lemma Hom.Surjective.extend {a : A.Hom A'} (ha : a.Surjective) : (a.extend hf).Surjective := by
  apply (A'.supported_extend hf).surjective
  intro p y
  obtain ⟨x,h⟩ := ha p ((A'.unextend hf).pt p y)
  obtain ⟨x,rfl⟩ := (A.bijective_unextend hf p).2 x
  exact ⟨x,(A'.bijective_unextend hf p).1 ((a.unextend_pt ..).trans h)⟩

lemma Hom.Bijective.extend {a : A.Hom A'} (ha : a.Bijective) : (a.extend hf).Bijective :=
  fun p => ⟨ha.injective.extend hf p, ha.surjective.extend hf p⟩

lemma Exact.extend {a : A.Hom A'} {b : A'.Hom A''} (h : Exact a b) :
    Exact (a.extend hf) (b.extend hf) := by
  apply (A'.supported_extend hf).exact
  intro p y
  change (b.extend hf).pt (p.map f) y = 0 ↔ _
  rw [← (A''.bijective_unextend hf p).1.eq_iff, b.unextend_pt, map_zero, h p]
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨x,rfl⟩ := (A.bijective_unextend hf p).2 x
    exact ⟨x,(A'.bijective_unextend hf p).1 ((a.unextend_pt ..).trans e)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(a.unextend_pt ..).symm⟩

lemma SES.extend {a : A.Hom A'} {b : A'.Hom A''} (h : SES a b) :
    SES (a.extend hf) (b.extend hf) :=
  fun p => ⟨Hom.Injective.extend hf (fun q => (h q).inj) p,
    Exact.extend hf (fun q => (h q).exact) p, Hom.Surjective.extend hf (fun q => (h q).surj) p⟩

end Sh

namespace Sh
open NumberTheory.Langlands.AG.Space

/-! ## Cutting by a chart's image -/

variable (B) (hf : S.Chart f)

/-- Subsheaf on the image. -/
@[instance_reducible]
def cutSub : B.Subsheaf where
  pt p := {
    carrier := {x | ¬p.Hit f → x = 0}
    zero_mem' := fun _ => rfl
    add_mem' := fun h k e => by rw [h e,k e,add_zero]
    neg_mem' := fun h e => by rw [h e,neg_zero]
  }
  loc {U u s} hs p hp := by
    by_cases h : (p.map u).Hit f
    · obtain ⟨q,e⟩ := h
      obtain ⟨r,_,er⟩ := Pt.exists_pb e
      refine ⟨_,_,S.snd u hf, ?_, r,er⟩
      intro t ht
      exact False.elim (ht ⟨t.map (pb.fst f u),congrArg t.map (pb.condition f u)⟩)
    · exact (B.zero_local hs p (hp h)).mono fun _ h t _ => h t

@[instance_reducible]
def cut : Sh S Y := (B.cutSub hf).obj

lemma supported_cut : (B.cut hf).Supported f :=
  fun _ h => ⟨fun x y => Subtype.ext ((x.property h).trans (y.property h).symm)⟩

/-- Inclusion. -/
def uncut : (B.cut hf).Hom B := (B.cutSub hf).ι

lemma injective_uncut : (B.uncut hf).Injective := (B.cutSub hf).injective

lemma pull_uncut : ((B.uncut hf).pull f).Bijective :=
  fun q => ⟨B.injective_uncut hf _, fun x => ⟨⟨x,fun h => (h (q.hit f)).elim⟩,rfl⟩⟩

lemma cut_extension : (B.cut hf).Extension f (B.pull f) :=
  ⟨B.supported_cut hf, _, B.pull_uncut hf⟩

variable {B}

/-- Lift into cut if source supported. -/
def Supported.intoCut (b : B.Supported f) (a : B.Hom C) : B.Hom (C.cut hf) :=
  (C.cutSub hf).lift a (fun p x h => by rw [(b p h).allEq x 0, map_zero])

lemma Supported.uncut (b : B.Supported f) (a : B.Hom C) :
    (C.uncut hf).comp (b.intoCut hf a) = a := rfl

def Hom.cut (a : B.Hom C) : (B.cut hf).Hom (C.cut hf) :=
  (B.supported_cut hf).intoCut hf (a.comp (B.uncut hf))

lemma Hom.uncut (a : B.Hom C) :
    (C.uncut hf).comp (a.cut hf) = a.comp (B.uncut hf) := rfl

/-- Adjointness: morphisms out of supported objects to *any* sheaf lift. -/
lemma Supported.lift (b : B.Supported f) (hc : S.Chart f) (he : S.Embedded f)
    (a : (B.pull f).Hom (C.pull f)) : ∃ u : B.Hom C, u.pull f = a := by
  obtain ⟨u,e⟩ := he.full b (C.supported_cut hc) ((C.pull_uncut hc).symm.comp a)
  refine ⟨(C.uncut hc).comp u, ?_⟩
  change ((C.uncut hc).pull f).comp (u.pull f) = a
  rw [e]
  ext; exact (C.pull_uncut hc).apply_symm_apply ..

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
