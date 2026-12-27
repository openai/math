module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sheafify
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
## Sheaf quotient API

A presheaf `Kernel` specifies a restriction-stable subgroup, containing
all sections over quiet probes. It has a universal reduced sheaf quotient
`k.Quo` with projection `k.π`.

More generally a `k.IsProjection` to any reduced abelian sheaf presents that
sheaf by generators and relations over the site. This allows construction of
morphisms using local representatives, independently of the chosen model.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Probe.PreAb

variable {P : Probe.{u}}

structure Kernel (X : P.PreAb) where
  sub (U : P.C) : AddSubgroup (X U)
  res {U V} (a : V ⟶ U) {x : X U} : x ∈ sub U → X.res a x ∈ sub V
  quiet {U} : P.k.quiet U → ∀ x : X U, x ∈ sub U

namespace Kernel

variable {X : P.PreAb} (k : X.Kernel)
variable {U V W : P.C} {Y Z : P.RAb}

def Kills {Y : P.PreAb} (f : Hom X Y) : Prop :=
  ∀ ⦃U⦄ ⦃x : X U⦄, x ∈ k.sub U → f x = 0

/- Auxiliary presheaf quotient. -/

def pre : P.PreAb where
  val U := X U ⧸ k.sub U
  res a := QuotientAddGroup.map _ _ (X.resAdd a) fun _ h => k.res a h
  addGroup _ := inferInstance
  res_id x := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    exact congrArg (QuotientAddGroup.mk' _) (X.res_id x)
  res_comp a b x := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    exact congrArg (QuotientAddGroup.mk' _) (X.res_comp a b x)
  res_add _ := map_add _

def mkPre : Hom X k.pre where
  app := QuotientAddGroup.mk' _
  natural _ _ := rfl
  app_add x y := map_add (QuotientAddGroup.mk' _) x y

theorem mkPre_surj : Function.Surjective (k.mkPre.app (U := U)) :=
  QuotientAddGroup.mk'_surjective _

theorem mkPre_eq_zero (x : X U) : k.mkPre x = 0 ↔ x ∈ k.sub U :=
  QuotientAddGroup.eq_zero_iff x

theorem reduced : k.pre.Reduced := by
  intro U hU
  constructor
  intro x y
  rw [← sub_eq_zero]
  obtain ⟨z, hz⟩ := k.mkPre_surj (x - y)
  rw [← hz, k.mkPre_eq_zero]
  exact k.quiet hU z

structure IsProjection (π : Hom X Y.toPreAb) : Prop where
  surj : LocSurj π
  kills : k.Kills π
  reflects ⦃U : P.C⦄ ⦃x : X U⦄ (hx : π x = 0) : Loc (fun a => X.res a x ∈ k.sub _)

theorem exists_projection : ∃ (Y : P.RAb) (π : Hom X Y.toPreAb), k.IsProjection π := by
  let u := k.pre.assocUnit k.reduced
  have hu := k.pre.locIso_assocUnit k.reduced
  refine ⟨_, u.comp k.mkPre, ?_, ?_, ?_⟩
  · intro U y
    refine (hu.surj y).mono ?_
    rintro _ _ ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := k.mkPre_surj x
    exact ⟨x, hx⟩
  · intro U x hx
    simp [(k.mkPre_eq_zero x).mpr hx]
  · intro U x hx
    have e : u (k.mkPre x) = u 0 := hx.trans u.app_zero.symm
    refine (hu.inj e).mono fun a ha => ?_
    rw [← mkPre_eq_zero, ← k.mkPre.natural, ha, k.pre.res_zero]

namespace IsProjection

variable {k} {π : Hom X Y.toPreAb}

theorem desc_exists (h : k.IsProjection π) (f : Hom X Z.toPreAb) (hf : k.Kills f) :
    ∃ g : Y ⟶ Z, ∀ ⦃U⦄ (x : X U), g (π x) = f x := by
  refine h.surj.desc_exists Z.sheaf f ?_
  intro U x y hxy
  rw [← sub_eq_zero, ← Hom.app_sub] at hxy ⊢
  refine Z.sheaf.sep ((h.reflects hxy).mono fun _ ha => ?_)
  rw [f.natural, hf ha, Z.res_zero]

def desc (h : k.IsProjection π) (f : Hom X Z.toPreAb) (hf : k.Kills f) : Y ⟶ Z :=
  (h.desc_exists f hf).choose

@[simp]
theorem desc_apply (h : k.IsProjection π) (f : Hom X Z.toPreAb) (hf : k.Kills f) (x : X U) :
    h.desc f hf (π x) = f x :=
  (h.desc_exists f hf).choose_spec x

theorem ext (h : k.IsProjection π) {f g : Y ⟶ Z}
    (he : ∀ ⦃U⦄ (x : X U), f (π x) = g (π x)) : f = g :=
  h.surj.ext Z.sheaf f g (fun x => he x)

end IsProjection

def Quo : P.RAb := k.exists_projection.choose

def π : Hom X k.Quo.toPreAb := k.exists_projection.choose_spec.choose

theorem isProjection_π : k.IsProjection k.π :=
  k.exists_projection.choose_spec.choose_spec

def desc (f : Hom X Y.toPreAb) (hf : k.Kills f) : k.Quo ⟶ Y :=
  k.isProjection_π.desc f hf

@[simp]
theorem desc_π (f : Hom X Y.toPreAb) (hf : k.Kills f) (x : X U) :
    k.desc f hf (k.π x) = f x :=
  k.isProjection_π.desc_apply f hf x

theorem ext {f g : k.Quo ⟶ Y} (he : ∀ ⦃U⦄ (x : X U), f (k.π x) = g (k.π x)) : f = g :=
  k.isProjection_π.ext he

end Kernel

end BSD.Probe.PreAb

end OAI.NumberTheory.BirchSwinnertonDyer
