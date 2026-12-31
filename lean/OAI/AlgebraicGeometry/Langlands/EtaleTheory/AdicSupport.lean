module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Iso
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomSupport

/-! # Adic extension by zero and adjunction -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {ℓ : ℕ} {S : Site} {X Y Z W : Spc}

variable {f : X ⟶ Y} {A A' A'' : Adic ℓ S X} {B C D : Adic ℓ S Y}

namespace Adic

/-! ## Adjunction -/

def review (A : Adic ℓ S X) (f : X ⟶ Y) :
    ((A.image f 0).pull f).Hom A where
  app n := (A.obj n).review f
  comm n := ((A.step n).review f).symm

def adjoint (B : Adic ℓ S Y) (f : X ⟶ Y) {A : Adic ℓ S X} (a : (B.pull f).Hom A) :
    B.Hom (A.image f 0) where
  app n := (B.obj n).adjoint f (a.app n)
  comm n := Sh.adjoint_natural f _ _ (A.step n) (B.step n) (a.comm n)

lemma review_adjoint (B : Adic ℓ S Y) (f : X ⟶ Y) {A : Adic ℓ S X} (a : (B.pull f).Hom A) :
    (A.review f).comp ((B.adjoint f a).pull f) = a :=
  Hom.ext (funext fun n => (B.obj n).review_adjoint f (a.app n))

lemma adjoint_of_review (B : Adic ℓ S Y) (f : X ⟶ Y) {A : Adic ℓ S X} (b : B.Hom (A.image f 0)) :
    B.adjoint f ((A.review f).comp (b.pull f)) = b :=
  Hom.ext (funext fun n => (B.obj n).adjoint_of_review f (b.app n))

lemma eq_adjoint (B : Adic ℓ S Y) (f : X ⟶ Y) {A : Adic ℓ S X}
    (b : B.Hom (A.image f 0)) (a : (B.pull f).Hom A) :
    b = B.adjoint f a ↔ (A.review f).comp (b.pull f) = a := by
  constructor
  · rintro rfl; rw [review_adjoint]
  · rintro rfl; rw [adjoint_of_review]

lemma Hom.review (a : A.Hom A') (f : X ⟶ Y) :
    (A'.review f).comp ((a.image f 0).pull f) = a.comp (A.review f) :=
  Hom.ext (funext fun n => (a.app n).review f)

lemma adjoint_natural (f : X ⟶ Y) (x : (B.pull f).Hom A) (y : (C.pull f).Hom A')
    (g : A.Hom A') (h : B.Hom C) (comm : g.comp x = y.comp (h.pull f)) :
    (g.image f 0).comp (B.adjoint f x) = (C.adjoint f y).comp h :=
  Hom.ext (funext fun n => Sh.adjoint_natural f (x.app n) (y.app n) (g.app n) (h.app n)
    (congrArg (fun k => k.app n) comm))

def sendTo (B : Adic ℓ S Y) (f : X ⟶ Y) : B.Hom ((B.pull f).image f 0) :=
  B.adjoint f (B.pull f).id

lemma Hom.sendTo (b : B.Hom C) (f : X ⟶ Y) :
    ((b.pull f).image f 0).comp (B.sendTo f) = (C.sendTo f).comp b :=
  adjoint_natural f _ _ _ b rfl

def composeImage (B : Adic ℓ S Y) (f : X ⟶ Y) {A : Adic ℓ S X} (a : (B.pull f).Hom A)
    (g : Y ⟶ Z) (i) : (B.image g i).Hom (A.image (f ≫ g) i) :=
  (a.image _ i).comp (B.base g (𝟙 Z) f (f ≫ g) rfl i)

def AcyclicAdjoint (B : Adic ℓ S Y) (f : X ⟶ Y) {A : Adic ℓ S X} (a : (B.pull f).Hom A) : Prop :=
  ∀ n, (B.obj n).AcyclicAdjoint f (a.app n)

namespace AcyclicAdjoint

variable {a : (B.pull f).Hom A} (h : B.AcyclicAdjoint f a)
include h

lemma iso : (B.adjoint f a).Bijective :=
  fun n => (h n).iso

lemma H (i) : ((a.H i).comp (B.pullH f i)).Bijective :=
  fun n => (h n).H i

lemma composeImage (g : Y ⟶ Z) (i) : (B.composeImage f a g i).Bijective :=
  fun n => (h n).composeImage g i

end AcyclicAdjoint

lemma acyclic_review (A : Adic ℓ S X) (f : X ⟶ Y)
    (h : ∀ n (i : ℕ) p, Subsingleton (((A.image f (i+1)).obj n).pt p)) :
    (A.image f 0).AcyclicAdjoint f (A.review f) :=
  fun n => (A.obj n).acyclic_review f (h n)

/-! ## Support -/

def Supported (B : Adic ℓ S Y) (f : X ⟶ Y) : Prop :=
  ∀ n, (B.obj n).Supported f

structure Extension (B : Adic ℓ S Y) (f : X ⟶ Y) (A : Adic ℓ S X) : Prop where
  support : B.Supported f
  iso : (B.pull f).Iso A

namespace Supported

variable (b : B.Supported f)
include b

lemma mono {g : Z ⟶ Y} (h : ∀ q : S.Pt X, (q.map f).Hit g) : B.Supported g :=
  fun n => (b n).mono h

lemma sub {u : C.Hom B} (hu : u.Injective) : C.Supported f :=
  fun n => (b n).sub (hu n)

lemma quotient {u : B.Hom C} (hu : u.Surjective) : C.Supported f :=
  fun n => (b n).quotient (hu n)

lemma iso (e : B.Iso C) : C.Supported f :=
  fun n => (b n).iso (e.obj n)

lemma base {v : Z ⟶ X} {g : Z ⟶ W} {u : W ⟶ Y}
    (sq : IsPullback v g f u) : (B.pull u).Supported g :=
  fun n => (b n).base sq

lemma ext {u v : B.Hom C} (e : u.pull f = v.pull f) : u = v :=
  Hom.ext (funext fun n => (b n).ext (congrArg (fun k => k.app n) e))

lemma ext' {u v : C.Hom B} (e : u.pull f = v.pull f) : u = v :=
  Hom.ext (funext fun n => (b n).ext' (congrArg (fun k => k.app n) e))

lemma injective {u : B.Hom C} (h : (u.pull f).Injective) : u.Injective :=
  fun n => (b n).injective (h n)

lemma surjective {u : C.Hom B} (h : (u.pull f).Surjective) : u.Surjective :=
  fun n => (b n).surjective (h n)

lemma bijective (c : C.Supported f) {u : B.Hom C} (h : (u.pull f).Bijective) :
    u.Bijective := fun n => (b n).bijective (c n) (h n)

lemma exact {u : D.Hom B} {v : B.Hom C} (h : Exact (u.pull f) (v.pull f)) :
    Exact u v := fun n => (b n).exact (h n)

lemma ses (c : C.Supported f) (d : D.Supported f) {u : B.Hom C} {v : C.Hom D}
    (h : SES (u.pull f) (v.pull f)) : SES u v :=
  fun n => (b n).ses (c n) (d n) (h n)

lemma comp {g : Z ⟶ X} (a : (B.pull f).Supported g) : B.Supported (g ≫ f) :=
  fun n => (b n).comp (a n)

lemma level_lift (a : (B.pull f).Hom (C.pull f))
    (h : ∀ n, ∃ v : (B.obj n).Hom (C.obj n), v.pull f = a.app n) :
    ∃ u : B.Hom C, u.pull f = a := by
  choose v e using h
  refine ⟨⟨v,?_⟩, Hom.ext (funext e)⟩
  intro n
  apply (b _).ext
  rw [Sh.Hom.pull_comp, Sh.Hom.pull_comp, e, e]
  exact a.comm n

lemma lift (hc : S.Chart f) (he : S.Embedded f)
    (a : (B.pull f).Hom (C.pull f)) : ∃ u : B.Hom C, u.pull f = a :=
  b.level_lift a (fun n => (b n).lift hc he _)

end Supported

lemma Extension.comp (h : B.Extension f A)
    {M : Adic ℓ S Z} {g : Z ⟶ X} (k : A.Extension g M) :
    B.Extension (g ≫ f) M :=
  ⟨h.support.comp (k.support.iso h.iso.symm), (h.iso.pull g).trans k.iso⟩

lemma Extension.base (h : B.Extension f A)
    {v : Z ⟶ X} {g : Z ⟶ W} {u : W ⟶ Y}
    (sq : IsPullback v g f u) : (B.pull u).Extension g (A.pull v) := by
  refine ⟨h.support.base sq, ?_⟩
  change (B.pull (g ≫ u)).Iso _
  rw [← sq.w]
  exact h.iso.pull v

end Adic

namespace Site.Embedded

variable (hf : S.Embedded f)
include hf

lemma full_adic (b : B.Supported f) (c : C.Supported f) (u : (B.pull f).Hom (C.pull f)) :
    ∃ v : B.Hom C, v.pull f = u :=
  b.level_lift u (fun n => hf.full (b n) (c n) _)

lemma iso_adic (b : B.Supported f) (c : C.Supported f) (e : (B.pull f).Iso (C.pull f)) :
    B.Iso C := by
  obtain ⟨u,hu⟩ := e
  obtain ⟨v,rfl⟩ := hf.full_adic b c u
  exact ⟨_,b.bijective c hu⟩

lemma unique_adic (b : B.Extension f A) (c : C.Extension f A) : B.Iso C :=
  hf.iso_adic b.support c.support (b.iso.trans c.iso.symm)

end Site.Embedded

namespace Adic

/-! ## Extension by zero -/

variable (A) (hf : S.Embedded f)

@[instance_reducible]
def extend : Adic ℓ S Y where
  obj n := (A.obj n).extend hf
  step n := (A.step n).extend hf
  killed n := (A.killed n).extend hf

def unextend : ((A.extend hf).pull f).Hom A where
  app n := (A.obj n).unextend hf
  comm n := ((A.step n).unextend hf).symm

lemma bijective_unextend : (A.unextend hf).Bijective :=
  fun n => (A.obj n).bijective_unextend hf

lemma supported_extend : (A.extend hf).Supported f :=
  fun n => (A.obj n).supported_extend hf

lemma extension : (A.extend hf).Extension f A :=
  ⟨A.supported_extend hf, _, A.bijective_unextend hf⟩

variable {A}

def Hom.extend (a : A.Hom A') : (A.extend hf).Hom (A'.extend hf) where
  app n := (a.app n).extend hf
  comm n := by
    change ((A'.step n).extend hf).comp _ = Sh.Hom.comp _ ((A.step n).extend hf)
    rw [← Sh.Hom.comp_extend, ← Sh.Hom.comp_extend, a.comm]

lemma Hom.unextend (a : A.Hom A') :
    (A'.unextend hf).comp ((a.extend hf).pull f) = a.comp (A.unextend hf) :=
  Hom.ext (funext fun n => (a.app n).unextend hf)

lemma id_extend : A.id.extend hf = (A.extend hf).id :=
  Hom.ext (funext fun _ => Sh.id_extend hf)

lemma Hom.comp_extend (b : A'.Hom A'') (a : A.Hom A') :
    (b.comp a).extend hf = (b.extend hf).comp (a.extend hf) :=
  Hom.ext (funext fun n => Sh.Hom.comp_extend hf (b.app n) (a.app n))

lemma Hom.add_extend (a b : A.Hom A') :
    (a+b).extend hf = a.extend hf + b.extend hf :=
  Hom.ext (funext fun n => Sh.Hom.add_extend hf (a.app n) (b.app n))

lemma Hom.zero_extend : (0 : A.Hom A').extend hf = 0 :=
  Hom.ext (funext fun _ => Sh.Hom.zero_extend hf)

lemma Hom.Injective.extend {a : A.Hom A'} (ha : a.Injective) : (a.extend hf).Injective :=
  fun n => (ha n).extend hf

lemma Hom.Surjective.extend {a : A.Hom A'} (ha : a.Surjective) : (a.extend hf).Surjective :=
  fun n => (ha n).extend hf

lemma Hom.Bijective.extend {a : A.Hom A'} (ha : a.Bijective) : (a.extend hf).Bijective :=
  fun n => (ha n).extend hf

lemma Exact.extend {a : A.Hom A'} {b : A'.Hom A''} (h : Exact a b) :
    Exact (a.extend hf) (b.extend hf) :=
  fun n => (h n).extend hf

lemma SES.extend {a : A.Hom A'} {b : A'.Hom A''} (h : SES a b) :
    SES (a.extend hf) (b.extend hf) :=
  fun n => (h n).extend hf

end Adic

/-! ## Localization -/

namespace Adic

variable (B) (hf : S.Chart f)

@[instance_reducible]
def cut : Adic ℓ S Y where
  obj n := (B.obj n).cut hf
  step n := (B.step n).cut hf
  killed n := (B.killed n).cut hf

def uncut : (B.cut hf).Hom B where
  app n := (B.obj n).uncut hf
  comm _ := rfl

lemma injective_uncut : (B.uncut hf).Injective :=
  fun n => (B.obj n).injective_uncut hf

lemma pull_uncut : ((B.uncut hf).pull f).Bijective :=
  fun n => (B.obj n).pull_uncut hf

lemma supported_cut : (B.cut hf).Supported f :=
  fun n => (B.obj n).supported_cut hf

lemma cut_extension : (B.cut hf).Extension f (B.pull f) :=
  ⟨B.supported_cut hf, _, B.pull_uncut hf⟩

variable {B}

def Hom.cut (a : B.Hom C) : (B.cut hf).Hom (C.cut hf) where
  app n := (a.app n).cut hf
  comm n := by
    ext p x; exact Subtype.ext (a.comm_pt n p x.1)

lemma Hom.uncut (a : B.Hom C) :
    (C.uncut hf).comp (a.cut hf) = a.comp (B.uncut hf) := rfl

end Adic

namespace Site.ClosedEmbed

variable (h : S.ClosedEmbed f)
include h

lemma extension_adic (A : Adic ℓ S X) : (A.image f 0).Extension f A :=
  ⟨fun n => h.support (A.obj n), A.review f, fun n => h.review (A.obj n)⟩

lemma acyclic_adic (b : B.Supported f)
    {a : (B.pull f).Hom A} (ha : a.Bijective) : B.AcyclicAdjoint f a :=
  fun n => h.acyclic (b n) (ha n)

lemma pullH_adic (b : B.Supported f) (i) : (B.pullH f i).Bijective :=
  fun n => h.pullH (b n) i

variable {j : Z ⟶ Y}

lemma localization_adic (B : Adic ℓ S Y) (hj : S.Chart j)
    (cover : ∀ p : S.Pt Y, p.Hit j ↔ ¬p.Hit f) :
    Adic.SES (B.uncut hj) (B.sendTo f) :=
  fun n => h.localization (B.obj n) hj cover

lemma cut_exact_adic (B : Adic ℓ S Y) (hj : S.Chart j)
    (cover : ∀ p : S.Pt Y, p.Hit j ↔ ¬p.Hit f) (i) :
    Tower.Exact ((B.uncut hj).H i) (B.pullH f i) :=
  fun n => h.cut_exact (B.obj n) hj cover i

end Site.ClosedEmbed
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
