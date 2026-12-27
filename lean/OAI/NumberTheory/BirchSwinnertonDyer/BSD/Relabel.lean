module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Axes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Relabel.Sub

/-!
## Relabeling of PP relations

Given a relabeling of the object, transport operators, relations and
preservation properties. Any group action by relabeling determines
a PP system by taking fixed points; we also give an axis parameterization
of this constraint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD

open Probe P3.Support

universe u

variable {P : Probe.{u}} {X Y X' Y' : P.RAb}
  {I J : Type} [Finite I] [Finite J]

namespace P3.Support.Power

/-- Concrete product presentation of the biproduct. -/
def tupleIso (X : P.RAb) (I : Type) [Finite I] :
    Power X I ≅ RAb.pi (fun _ : I => X) where
  hom := RAb.piLift (fun i => biproduct.π _ i)
  inv := biproduct.lift (fun i => RAb.proj _ i)
  hom_inv_id := by apply biproduct.hom_ext; intro i; simp
  inv_hom_id := by apply RAb.pi_ext; intro i; simp

@[reassoc (attr := simp)]
lemma tupleIso_hom_proj (i : I) :
    (tupleIso X I).hom ≫ RAb.proj _ i = biproduct.π _ i := RAb.piLift_proj ..

@[reassoc (attr := simp)]
lemma tupleIso_inv_π (i : I) :
    (tupleIso X I).inv ≫ biproduct.π _ i = RAb.proj _ i := biproduct.lift_π ..

@[reassoc]
lemma tupleIso_natural (f : X ⟶ Y) :
    powerMap I f ≫ (tupleIso Y I).hom =
      (tupleIso X I).hom ≫ RAb.piMap (fun _ => f) := by
  apply RAb.pi_ext; intro i; simp [RAb.piMap]

end P3.Support.Power

namespace Probe.Relabel

namespace Iso

variable {σ : P.Relabel}

open Power

def power (e : σ.Iso X Y) (I : Type) [Finite I] :
    σ.Iso (Power X I) (Power Y I) :=
  ((pi fun _ => e).pre (tupleIso X I)).post (tupleIso Y I).symm

variable (e : σ.Iso X Y) (d : σ.Iso X' Y')

theorem power_π (i : I) :
    (e.power I).conj e (biproduct.π _ i) = biproduct.π _ i := by
  rw [conj_eq_iff_app]
  intro U x
  unfold power
  rw [post_app, pre_app]
  rw [← RAb.comp_apply, CategoryTheory.Iso.symm_hom, tupleIso_inv_π]
  rfl

theorem power_ι (i : I) :
    e.conj (e.power I) (biproduct.ι (fun _ => X) i) = biproduct.ι (fun _ => Y) i := by
  classical
  apply biproduct.hom_ext
  intro j
  conv_lhs => rw [← e.power_π j, ← conj_comp]
  by_cases h : i = j <;> simp [h]

theorem power_powerMap (f : X ⟶ X') :
    (e.power I).conj (d.power I) (powerMap I f) = powerMap I (e.conj d f) := by
  apply biproduct.hom_ext
  intro j
  rw [powerMap_π, ← d.power_π j, ← conj_comp, powerMap_π,
    ← e.power_π j, ← conj_comp]

theorem power_wiring (w : Wiring I J) :
    (e.power I).conj (e.power J) (w.run X) = w.run Y := by
  apply biproduct.hom_ext
  intro j
  rw [Wiring.run_π, ← e.power_π j, ← conj_comp, Wiring.run_π]
  match w j with
  | none => simp [Wiring.read]
  | some (false,i) => simp [Wiring.read,power_π]
  | some (true,i) => simp [Wiring.read,power_π]

theorem power_graphMap (f : X ⟶ X) :
    e.conj (e.power Bool) (graphMap f) = graphMap (e.conj e f) := by
  apply biproduct.hom_ext
  intro j
  rw [graphMap_π, ← e.power_π j, ← conj_comp, graphMap_π]
  cases j <;> simp

theorem sub_graphRel (f : X ⟶ X) :
    (e.power Bool).sub (graphRel f) = graphRel (e.conj e f) := by
  rw [graphRel, sub_image e, power_graphMap]
  rfl

theorem preserves_iff (f : X ⟶ X) (R : Subobject (Power X I)) :
    Preserves (e.conj e f) ((e.power I).sub R) ↔ Preserves f R := by
  rw [Preserves, ← e.power_powerMap e, ← sub_push, OrderIso.le_iff_le]
  rfl

end Iso
namespace Action

variable {G : Type*} [Monoid G] {ρ : G →* P.Relabel}

def partPerm (a : Action ρ X) : G →* Equiv.Perm X.Part where
  toFun g := (a.act g).part.toEquiv
  map_one' := Equiv.ext a.part_one
  map_mul' g h := Equiv.ext (a.part_mul g h)

def subPerm (a : Action ρ X) : G →* Equiv.Perm (Subobject X) where
  toFun g := (a.act g).sub.toEquiv
  map_one' := Equiv.ext a.sub_one
  map_mul' g h := Equiv.ext (a.sub_mul g h)

def endPerm (a : Action ρ X) : G →* Equiv.Perm (End X) where
  toFun g := ((a.act g).conj (a.act g)).toEquiv
  map_one' := Equiv.ext (a.conj_one a)
  map_mul' g h := Equiv.ext (a.conj_mul a g h)

def power (a : Action ρ X) (I : Type) [Finite I] : Action ρ (Power X I) :=
  (pi fun _ => a).transfer (Power.tupleIso X I).symm

variable (a : Action ρ X)

theorem power_act (g : G) : (a.power I).act g = (a.act g).power I := rfl

@[simp] theorem partPerm_apply (g : G) (A : X.Part) : a.partPerm g A = (a.act g).part A := rfl
@[simp] theorem subPerm_apply (g : G) (S : Subobject X) : a.subPerm g S = (a.act g).sub S := rfl
@[simp] theorem endPerm_asHom (g : G) (f : End X) :
    (a.endPerm g f).asHom = (a.act g).conj (a.act g) f.asHom := rfl

end Action
end Probe.Relabel

namespace P3.Support.PPSystem

variable {A G : Type*} [Group G] {ρ : G →* P.Relabel}
  (axis : G →* Equiv.Perm A) (a : Relabel.Action ρ X) (s : Set A)

/-- Fixed PP system. -/
def fixed : PPSystem X :=
  ofWiring (fun {I} _ R => Fixed axis (a.power I).subPerm s R)
    (by
      intro I _ S h g hg
      rw [Relabel.Action.subPerm_apply, sSup_eq_iSup', map_iSup]
      exact iSup_congr (fun i => h i.1 i.2 g hg))
    (by
      intro I _ S h g hg
      rw [Relabel.Action.subPerm_apply, sInf_eq_iInf', map_iInf]
      exact iInf_congr (fun i => h i.1 i.2 g hg))
    (by
      intro I J _ _ f hf R h g hg
      obtain ⟨w,rfl⟩ := hf.exists_wiring
      have e : ((a.act g).power I).sub R = R := h g hg
      rw [Relabel.Action.subPerm_apply, Relabel.Action.power_act,
        Relabel.Iso.sub_push ((a.act g).power I),
        Relabel.Iso.power_wiring, e])

theorem fixed_good (R : Subobject (Power X I)) :
    (fixed axis a s).Good R ↔ Fixed axis (a.power I).subPerm s R := .rfl

theorem fixed_mem (f : End X) :
    f ∈ (fixed axis a s).maps ↔ Fixed axis a.endPerm s f := by
  rw [mem_maps, Admits, fixed_good]
  unfold Fixed
  apply forall₂_congr
  intro g _
  rw [Relabel.Action.subPerm_apply, Relabel.Action.power_act,
    Relabel.Iso.sub_graphRel, graphRel_injective.eq_iff]
  rfl

end P3.Support.PPSystem
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
