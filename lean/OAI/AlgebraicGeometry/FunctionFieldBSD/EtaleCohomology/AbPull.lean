module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbArrow

/-!
# Cartesian (really cocartesian) arrows of abelian sheaves

`AbSh` analogue of `Geo.Topos.Pull`. Also arrow cancellation with
just surjectivity/injectivity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site} {R : Site}

namespace AbSh

namespace Hom

variable {A : AbSh S} {B : AbSh S} (u : A.Hom B) (hu : ∀ p, Bijective (u.app p))

def binv (hu : ∀ p, Bijective (u.app p)) : B.Hom A where
  app p := (AddEquiv.ofBijective _ (hu p)).symm.toAddMonoidHom
  map _ _ hs := u.map.reflect (fun p => (hu p).1)
    (hs.congr fun p _ => ((AddEquiv.ofBijective _ (hu p)).apply_symm_apply _).symm)

@[simp] lemma app_binv (p : S.pt) (b : B.stalk p) :
    u.app p ((u.binv hu).app p b) = b :=
  (AddEquiv.ofBijective _ (hu p)).apply_symm_apply _

@[simp] lemma binv_app (p : S.pt) (a : A.stalk p) :
    (u.binv hu).app p (u.app p a) = a :=
  (AddEquiv.ofBijective _ (hu p)).symm_apply_apply _

@[simp] lemma comp_binv : u.comp (u.binv hu) = .id _ :=
  app_injective (funext fun _ => AddMonoidHom.ext (app_binv u hu _))

@[simp] lemma binv_comp : (u.binv hu).comp u = .id _ :=
  app_injective (funext fun _ => AddMonoidHom.ext (binv_app u hu _))

end Hom

namespace Arrow

variable {A : AbSh S} {B : AbSh T} {C : AbSh R}

lemma app_heq_of_eq {u v : A.Arrow B} (e : u = v) (p : T.pt) :
    HEq (u.app p) (v.app p) := by cases e; rfl

variable {u : A.Arrow B} {v w : B.Arrow C}

/-- Cancel a stalk-surjective arrow on the right, if the bases agree. -/
lemma cancel_surjective (hu : ∀ p, Surjective (u.app p))
    (h : v.base = w.base) (e : v.comp u = w.comp u) : v = w := by
  obtain ⟨f,a,_⟩ := v
  obtain ⟨f',b,_⟩ := w
  obtain rfl : f = f' := h
  refine ext rfl (fun p => heq_of_eq (AddMonoidHom.ext fun x => ?_))
  obtain ⟨y,rfl⟩ := hu (f p) x
  exact DFunLike.congr_fun (eq_of_heq (app_heq_of_eq e p)) y

/-- Cancel a stalk-injective vertical map on the left. -/
lemma cancel_injective {u u' : A.Arrow B} {C : AbSh T} {v : B.Hom C}
    (hv : ∀ p, Injective (v.app p)) (e : v.arrow.comp u = v.arrow.comp u') : u = u' := by
  obtain ⟨f,a,_⟩ := u
  obtain ⟨f',b,_⟩ := u'
  obtain rfl : f = f' := (Geom.comp_id f).symm.trans ((congrArg base e).trans (Geom.comp_id f'))
  exact ext rfl (fun p => heq_of_eq (AddMonoidHom.ext fun x =>
    hv p (DFunLike.congr_fun (eq_of_heq (app_heq_of_eq e p)) x)))

def IsPull (u : A.Arrow B) : Prop := ∀ p, Bijective (u.app p)

lemma isPull_id : (id A).IsPull := fun _ => Function.bijective_id

lemma exists_vertical {B : AbSh S} (u : A.Arrow B) (h : u.base = .id S) :
    ∃ v : A.Hom B, v.arrow = u := by
  obtain ⟨f,a,ha⟩ := u
  obtain rfl : f = Geom.id S := h
  rw [Geom.pull_id] at ha
  exact ⟨⟨a,ha⟩,rfl⟩

def vertical {B : AbSh S} (u : A.Arrow B) (h : u.base = .id S) : A.Hom B :=
  (u.exists_vertical h).choose

@[simp] lemma vertical_arrow {B : AbSh S} (u : A.Arrow B) (h : u.base = .id S) :
    (u.vertical h).arrow = u := (u.exists_vertical h).choose_spec

namespace IsPull

lemma comp (hv : v.IsPull) (hu : u.IsPull) : (v.comp u).IsPull :=
  fun p => (hv p).comp (hu (v.base p))

lemma of_comp (hu : u.IsPull) (h : (v.comp u).IsPull) : v.IsPull :=
  fun p => ((hu (v.base p)).of_comp_iff _).mp (h p)

lemma cancel (hu : u.IsPull) (h : v.base = w.base)
    (e : v.comp u = w.comp u) : v = w :=
  cancel_surjective (fun p => (hu p).2) h e

section

variable (hu : u.IsPull) (k : A.Arrow C) (g : Geom R T) (hg : k.base = u.base.comp g)
include hu hg

lemma exists_factorHom :
    ∃ v : (g.pullAb B).Hom C, (ofHom g v).comp u = k := by
  obtain ⟨f,a,ha⟩ := k
  obtain rfl : f = u.base.comp g := hg
  rw [Geom.pull_comp] at ha
  let v : (g.pullAb (u.base.pullAb A)).Hom C := ⟨a,ha⟩
  refine ⟨v.comp (g.pullAbHom (u.hom.binv hu)), ?_⟩
  exact ext rfl fun p => heq_of_eq (AddMonoidHom.ext fun x =>
    congrArg (a p) (u.hom.binv_app hu (g p) x))

def factorHom : (g.pullAb B).Hom C := (hu.exists_factorHom k g hg).choose

@[implicit_reducible]
def factor : B.Arrow C := ofHom g (hu.factorHom k g hg)

@[simp] lemma factor_base : (hu.factor k g hg).base = g := rfl

@[simp] lemma factor_comp : (hu.factor k g hg).comp u = k :=
  (hu.exists_factorHom k g hg).choose_spec

lemma isPull_factor (hk : k.IsPull) : (hu.factor k g hg).IsPull :=
  hu.of_comp (by rw [factor_comp]; exact hk)

end

variable {D : AbSh T}

def verticalFactor (hu : u.IsPull) (k : A.Arrow D) (h : k.base = u.base) : B.Hom D :=
  (hu.factor k (.id T) (h.trans (Geom.comp_id _).symm)).vertical rfl

@[simp] lemma verticalFactor_comp (hu : u.IsPull) (k : A.Arrow D) (h : k.base = u.base) :
    (hu.verticalFactor k h).arrow.comp u = k := by
  rw [verticalFactor,vertical_arrow,factor_comp]

lemma verticalFactor_bijective (hu : u.IsPull) {k : A.Arrow D} (hk : k.IsPull)
    (h : k.base = u.base) :
    ∀ p, Bijective ((hu.verticalFactor k h).app p) :=
  hu.of_comp (v := (hu.verticalFactor k h).arrow) (by rw [verticalFactor_comp]; exact hk)

end IsPull

end Arrow

end AbSh

namespace Geom

@[implicit_reducible]
def pullAbArrow (f : Geom T S) (A : AbSh S) : A.Arrow (f.pullAb A) :=
  .ofHom f (.id _)

@[simp] lemma pullAbArrow_base (f : Geom T S) (A : AbSh S) :
    (f.pullAbArrow A).base = f := rfl

lemma isPull_pullAbArrow (f : Geom T S) (A : AbSh S) :
    (f.pullAbArrow A).IsPull := fun _ => Function.bijective_id

end Geom

end OAI.NumberTheory.Transcendence
