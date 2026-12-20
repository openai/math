module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Codes

/-!
# Composing morphisms of corners and codes
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding

variable {k : Type} [Field k]

namespace Corner.Hom

variable {A B C : Corner k}

def id (A : Corner k) : A.Hom A where
  f := LinearMap.id
  x _ := rfl
  t _ := rfl

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  f := g.f ∘ₗ f.f
  x _ := by rw [LinearMap.comp_apply, f.x, g.x]; rfl
  t _ := by rw [LinearMap.comp_apply, f.t, g.t]; rfl

variable (f : A.Hom B) (hf : Bijective f.f)

def symm (hf : Bijective f.f) : B.Hom A where
  f := (LinearEquiv.ofBijective _ hf).symm
  x v := (LinearEquiv.symm_apply_eq _).mpr <| by
    nth_rw 1 [← (LinearEquiv.ofBijective _ hf).apply_symm_apply v]
    exact (f.x _).symm
  t v := (LinearEquiv.symm_apply_eq _).mpr <| by
    nth_rw 1 [← (LinearEquiv.ofBijective _ hf).apply_symm_apply v]
    exact (f.t _).symm

lemma symm_bijective : Bijective (f.symm hf).f := (LinearEquiv.ofBijective _ hf).symm.bijective

lemma symm_apply (v) : (f.symm hf).f (f.f v) = v :=
  (LinearEquiv.ofBijective _ hf).symm_apply_apply _

end Corner.Hom

namespace Code.Hom

variable {d : ℕ} {A B C : Code k d}

def id (A : Code k d) : A.Hom A where
  s := LinearMap.id
  cor _ := .id _
  ev _ _ := rfl

theorem iso_id (A : Code k d) : (id A).Iso :=
  ⟨bijective_id, fun _ => bijective_id⟩

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  s := g.s ∘ₗ f.s
  cor i := (g.cor i).comp (f.cor i)
  ev i v := congrArg (g.cor i).f (f.ev i v) |>.trans (g.ev i _)

theorem Iso.comp {g : B.Hom C} {f : A.Hom B} (hg : g.Iso) (hf : f.Iso) : (g.comp f).Iso :=
  ⟨hg.1.comp hf.1, fun i => (hg.2 i).comp (hf.2 i)⟩

theorem Iso.siteInjective {f : A.Hom B} (h : f.Iso) : f.SiteInjective :=
  fun i => (h.2 i).1

theorem SiteInjective.comp {g : B.Hom C} {f : A.Hom B}
    (hg : g.SiteInjective) (hf : f.SiteInjective) : (g.comp f).SiteInjective :=
  fun i => (hg i).comp (hf i)

def symm (f : A.Hom B) (hf : f.Iso) : B.Hom A where
  s := (LinearEquiv.ofBijective _ hf.1).symm
  cor i := (f.cor i).symm (hf.2 i)
  ev i v := by
    obtain ⟨v,rfl⟩ := hf.1.2 v
    rw [← f.ev, Corner.Hom.symm_apply]
    exact congrArg _ ((LinearEquiv.ofBijective _ hf.1).symm_apply_apply v).symm

theorem Iso.symm {f : A.Hom B} (hf : f.Iso) : (f.symm hf).Iso :=
  ⟨(LinearEquiv.ofBijective _ hf.1).symm.bijective, fun _ => Corner.Hom.symm_bijective ..⟩

def pi {I : Type} {D : I → Code k d} (f : ∀ i, A.Hom (D i)) : A.Hom (Code.pi D) where
  s := LinearMap.pi fun i => (f i).s
  cor j :=
    { f := LinearMap.pi fun i => ((f i).cor j).f
      x := fun v => funext fun i => ((f i).cor j).x v
      t := fun v => funext fun i => ((f i).cor j).t v }
  ev j v := funext fun i => (f i).ev j v

end Code.Hom

end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
