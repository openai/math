module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sheaf

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Topology
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Colimits

/-!
# Sheafification

We need only that sheafifications exist up to locally bijective
unit. The universal property follows by gluing; this applies
to any local isomorphism so is convenient e.g. to sheafify
a binary operation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Probe

universe u
variable {P : Probe.{u}}

namespace Pre

variable {X Y Z : P.Pre} {U : P.C}

def LocSurj (f : Hom X Y) : Prop :=
  ∀ ⦃U⦄ (y : Y U), Loc (fun a => ∃ x, f x = Y.res a y)

def LocInj (f : Hom X Y) : Prop :=
  ∀ ⦃U⦄ ⦃x y : X U⦄, f x = f y → Loc (fun a => X.res a x = X.res a y)

structure LocIso (f : Hom X Y) : Prop where
  surj : LocSurj f
  inj : LocInj f

theorem LocSurj.ext {f : Hom X Y} (hf : LocSurj f) (hZ : Z.IsSheaf)
    (g k : Hom Y Z) (h : ∀ {U} (x : X U), g (f x) = k (f x)) : g = k := by
  refine Pre.ext _ _ fun y => hZ.sep ((hf y).mono ?_)
  rintro V a ⟨x,e⟩
  rw [g.natural, k.natural, ←e]; exact h x

theorem LocSurj.desc_exists {f : Hom X Y} (hf : LocSurj f) (hZ : Z.IsSheaf)
    (g : Hom X Z) (hg : ∀ {U} {x x' : X U}, f x = f x' → g x = g x') :
    ∃ k : Hom Y Z, ∀ {U} (x : X U), k (f x) = g x := by
  have claim (U) (y : Y U) : ∃ z : Z U,
      ∀ {V} (a : V ⟶ U) (x : X V), f x = Y.res a y → Z.res a z = g x := by
    obtain ⟨z,hz⟩ := hZ.glue
      (fun a z => ∃ x, f x = Y.res a y ∧ z = g x)
      (by
        rintro V a z ⟨x,hx,rfl⟩ W b
        refine ⟨X.res b x, ?_, g.natural ..⟩
        rw [← f.natural, hx]; simp)
      (by
        rintro V a _ _ ⟨x,hx,rfl⟩ ⟨x',hx',rfl⟩
        exact hg (hx.trans hx'.symm))
      ((hf y).mono (by rintro V a ⟨x,hx⟩; exact ⟨_,x,hx,rfl⟩))

    exact ⟨z,fun a x e => hz a _ ⟨x,e,rfl⟩⟩
  choose k hk using claim
  refine ⟨⟨k _, ?_⟩, ?_⟩
  · intro U V a y
    apply hZ.sep
    apply (hf (Y.res a y)).mono
    rintro W b ⟨x,hx⟩
    rw [hk V _ b x hx, ← Z.res_comp]
    exact hk U y _ x (by simpa using hx)
  · intro U x
    change k U (f x) = _
    simpa using hk U (f x) (𝟙 _) x (by simp)

theorem LocIso.desc_exists {f : Hom X Y} (hf : LocIso f) (hZ : Z.IsSheaf)
    (g : Hom X Z) : ∃ k : Hom Y Z, ∀ {U} (x : X U), k (f x) = g x :=
  hf.surj.desc_exists hZ g (fun e => hZ.sep ((hf.inj e).mono fun _ h => by rw [g.natural, g.natural, h]))

def LocIso.desc {f : Hom X Y} (hf : LocIso f) (hZ : Z.IsSheaf) (g : Hom X Z) : Hom Y Z :=
  (hf.desc_exists hZ g).choose

@[simp] theorem LocIso.desc_apply {f : Hom X Y} (hf : LocIso f) (hZ : Z.IsSheaf) (g : Hom X Z) (x : X U) :
    hf.desc hZ g (f x) = g x :=
  (hf.desc_exists hZ g).choose_spec x

theorem sheafification_exists (X : P.Pre) : ∃ (Y : P.Sh) (f : Hom X Y.toPre), LocIso f := by
  let F := (presheafToSheaf P.top (Type u)).obj X.presheaf
  let Y := ofPresheaf F.obj
  let u := toSheafify P.top X.presheaf
  refine ⟨⟨Y, Y.isSheaf_iff.mpr F.property⟩, ofNat u, ⟨?_, ?_⟩⟩
  · intro U y
    exact Presheaf.imageSieve_mem P.top u (U := Opposite.op U) y
  · intro U x y h
    exact Presheaf.equalizerSieve_mem P.top u (X := Opposite.op U) x y h

/-- Sheafification of a presheaf of sets. -/
def sheafify (X : P.Pre) : P.Sh := X.sheafification_exists.choose

def unit (X : P.Pre) : Hom X X.sheafify.toPre := X.sheafification_exists.choose_spec.choose

theorem locIso_unit (X : P.Pre) : LocIso X.unit :=
  X.sheafification_exists.choose_spec.choose_spec

end Pre

namespace PreAb

variable {X Y Z : P.PreAb} {U : P.C}

def LocSurj (f : Hom X Y) : Prop :=
  ∀ ⦃U⦄ (y : Y U), Loc (fun a => ∃ x, f x = Y.res a y)

def LocInj (f : Hom X Y) : Prop :=
  ∀ ⦃U⦄ ⦃x y : X U⦄, f x = f y → Loc (fun a => X.res a x = X.res a y)

structure LocIso (f : Hom X Y) : Prop where
  surj : LocSurj f
  inj : LocInj f

theorem LocSurj.ext {f : Hom X Y} (hf : LocSurj f) (hZ : Z.toPre.IsSheaf)
    (g k : Hom Y Z) (h : ∀ {U} (x : X U), g (f x) = k (f x)) : g = k := by
  refine Hom.ext _ _ fun y => hZ.sep ((hf y).mono ?_)
  rintro V a ⟨x,e⟩
  rw [g.natural, k.natural, ←e]; exact h x

theorem LocSurj.desc_exists {f : Hom X Y} (hf : LocSurj f) (hZ : Z.toPre.IsSheaf)
    (g : Hom X Z) (hg : ∀ {U} {x x' : X U}, f x = f x' → g x = g x') :
    ∃ k : Hom Y Z, ∀ {U} (x : X U), k (f x) = g x := by
  obtain ⟨k,hk⟩ := Pre.LocSurj.desc_exists (f := f.toPre) hf hZ g.toPre hg
  change ∀ {U} (x : X U), k (f x) = g x at hk
  refine ⟨⟨k.app,k.natural,?_⟩, hk⟩
  intro U y y'
  apply hZ.sep
  apply ((hf y).and (hf y')).mono
  rintro V a ⟨⟨x,hx⟩,⟨x',hx'⟩⟩
  simp only [Z.res_add, k.natural, Y.res_add, ←hx, ←hx', ←f.app_add, hk, g.app_add]

theorem LocIso.desc_exists {f : Hom X Y} (hf : LocIso f) (hZ : Z.toPre.IsSheaf)
    (g : Hom X Z) : ∃ k : Hom Y Z, ∀ {U} (x : X U), k (f x) = g x :=
  hf.surj.desc_exists hZ g (fun e => hZ.sep ((hf.inj e).mono fun _ h => by rw [g.natural, g.natural, h]))

def LocIso.desc {f : Hom X Y} (hf : LocIso f) (hZ : Z.toPre.IsSheaf) (g : Hom X Z) : Hom Y Z :=
  (hf.desc_exists hZ g).choose

@[simp] theorem LocIso.desc_apply {f : Hom X Y} (hf : LocIso f) (hZ : Z.toPre.IsSheaf) (g : Hom X Z) (x : X U) :
    hf.desc hZ g (f x) = g x :=
  (hf.desc_exists hZ g).choose_spec x

theorem LocIso.toPre {f : Hom X Y} (hf : LocIso f) : Pre.LocIso f.toPre := ⟨hf.surj,hf.inj⟩

theorem sheafification_exists (X : P.PreAb) :
    ∃ (Y : P.PreAb) (f : Hom X Y), Y.toPre.IsSheaf ∧ LocIso f := by
  let F := (presheafToSheaf P.top AddCommGrpCat.{u}).obj X.presheaf
  let Y := ofPresheaf F.obj
  let u := toSheafify P.top X.presheaf
  refine ⟨Y, ofNat u, Y.isSheaf_iff.mpr F.property, ⟨?_, ?_⟩⟩

  · intro U y
    exact Presheaf.imageSieve_mem P.top u (U := Opposite.op U) y
  · intro U x y h
    exact Presheaf.equalizerSieve_mem P.top u (X := Opposite.op U) x y h

def sheafify (X : P.PreAb) : P.PreAb := X.sheafification_exists.choose

def unit (X : P.PreAb) : Hom X X.sheafify := X.sheafification_exists.choose_spec.choose

theorem isSheaf_sheafify (X : P.PreAb) : X.sheafify.toPre.IsSheaf :=
  X.sheafification_exists.choose_spec.choose_spec.1

theorem locIso_unit (X : P.PreAb) : LocIso X.unit :=
  X.sheafification_exists.choose_spec.choose_spec.2

theorem LocSurj.surjective_quiet {f : Hom X Y} (hf : LocSurj f) (hU : P.k.quiet U) (y : Y U) :
    ∃ x, f x = y := by
  simpa using (hf y).now_quiet hU

theorem LocInj.injective_quiet {f : Hom X Y} (hf : LocInj f) (hU : P.k.quiet U)
    {x y : X U} (h : f x = f y) : x = y := by
  simpa using (hf h).now_quiet hU

theorem LocSurj.reduced {f : Hom X Y} (hf : LocSurj f) (h : X.Reduced) : Y.Reduced := by
  intro U hU
  constructor
  intro y y'
  obtain ⟨x,rfl⟩ := hf.surjective_quiet hU y
  obtain ⟨x',rfl⟩ := hf.surjective_quiet hU y'
  rw [(h hU).allEq x x']

def assoc (X : P.PreAb) (h : X.Reduced) : P.RAb :=
  ⟨_, X.isSheaf_sheafify, X.locIso_unit.surj.reduced h⟩

def assocUnit (X : P.PreAb) (h : X.Reduced) : Hom X (X.assoc h).toPreAb := X.unit

theorem locIso_assocUnit (X : P.PreAb) (h : X.Reduced) : LocIso (X.assocUnit h) :=
  X.locIso_unit

def assocDesc {Y : P.RAb} (h : X.Reduced) (f : Hom X Y.toPreAb) : X.assoc h ⟶ Y :=
  (X.locIso_assocUnit h).desc Y.sheaf f

@[simp] theorem assocDesc_assocUnit {Y : P.RAb} (h : X.Reduced) (f : Hom X Y.toPreAb) (x : X U) :
    assocDesc h f (X.assocUnit h x) = f x :=
  (X.locIso_assocUnit h).desc_apply Y.sheaf f x

theorem assoc_ext {Y : P.RAb} {h : X.Reduced} (f g : X.assoc h ⟶ Y)
    (he : ∀ {U} (x : X U), f (X.assocUnit h x) = g (X.assocUnit h x)) : f = g :=
  (X.locIso_assocUnit h).surj.ext Y.sheaf f g he

def assocMap (hx : X.Reduced) (hy : Y.Reduced) (f : Hom X Y) :
    X.assoc hx ⟶ Y.assoc hy :=
  assocDesc hx ((Y.assocUnit hy).comp f)

@[simp] theorem assocMap_assocUnit (hx : X.Reduced) (hy : Y.Reduced) (f : Hom X Y) (x : X U) :
    assocMap hx hy f (X.assocUnit hx x) = Y.assocUnit hy (f x) := by
  simp [assocMap]

end PreAb
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
