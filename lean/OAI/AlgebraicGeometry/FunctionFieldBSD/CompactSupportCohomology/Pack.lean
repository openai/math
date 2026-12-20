module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Coast
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.PullingAPI
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.PocketComp
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.PocketAdd
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Obs
public import OAI.NumberTheory.Transcendence.Deep.Et.Map

/-!
# The canonical pocket for a pair of boundary maps
-/
@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence Function _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

variable {S T : Site} (r : Geom T S)

lemma Geom.pullAbArrow_nat {A B : AbSh S} (f : A.Hom B) :
    (r.pullAbArrow B).comp f.arrow =
      (r.pullAbHom f).arrow.comp (r.pullAbArrow A) :=
  AbSh.Arrow.ext ((Geom.id_comp _).trans (Geom.comp_id _).symm) (fun _ => .refl _)

lemma AbSh.ShortExact.pullAb {A B C : AbSh S} {f : A.Hom B} {g : B.Hom C}
    (h : AbSh.ShortExact f g) :
    AbSh.ShortExact (r.pullAbHom f) (r.pullAbHom g) :=
  ⟨fun _ => h.1 _, fun _ => h.2 _, fun _ => h.3 _⟩

end OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Sel

universe u v

variable {S : Site.{u}} {T : Bool → Site} (r : ∀ v, Geom (T v) S)

@[implicit_reducible]
def pack (A : AbSh S) : Pocket S T where
  U := A
  L v := (r v).pullAb A
  res v := (r v).pullAbArrow A

lemma pack_pulling (A : AbSh S) : (pack r A).Pulling r :=
  ⟨fun _ => rfl, fun _ _ => bijective_id⟩


variable {A B C : AbSh S}

@[implicit_reducible]
def packMap (f : A.Hom B) : (pack r A).Hom (pack r B) where
  U := f
  L v := (r v).pullAbHom f
  res v := (r v).pullAbArrow_nat f

lemma packMap_id : packMap r (.id A) = .id _ := rfl

lemma packMap_comp (f : B.Hom C) (g : A.Hom B) :
    packMap r (f.comp g) = (packMap r f).comp (packMap r g) := rfl

lemma packMap_add (f g : A.Hom B) :
    packMap r (f + g) = packMap r f + packMap r g := rfl

lemma packMap_ses {f : A.Hom B} {g : B.Hom C} (h : AbSh.ShortExact f g) :
    Pocket.ShortExact (packMap r f) (packMap r g) :=
  ⟨h, fun v => h.pullAb (r v)⟩

section
variable {S' : Site} {T' : Bool → Site} (r' : ∀ v, Geom (T' v) S')
    {A' : AbSh S'} (i : A.Arrow A')
    (g : ∀ v, Geom (T' v) (T v))
    (h : ∀ v, i.base.comp (r' v) = (r v).comp (g v))

@[implicit_reducible]
def packArrow : (pack r A).Arrow (pack r' A') where
  U := i
  L v := ((r v).isPull_pullAbArrow A).factor
    (((r' v).pullAbArrow A').comp i) (g v) (h v)
  res _ := (AbSh.Arrow.IsPull.factor_comp ..).symm

end


@[implicit_reducible]
def packObs (i : ℤ) : Obs.{u} S where
  obj A := (pack r A).C.H i
  map := AddMonoidHom.mk' (fun f => (packMap r f).C.H i) fun f g => by
    rw [packMap_add, Pocket.Hom.add_C, Cx.Hom.add_H]
  id {A} := by
    change (packMap r (.id A)).C.H i = _
    rw [packMap_id, Pocket.Hom.id_C, Cx.Hom.id_H]
  comp f g := by
    change (packMap r (f.comp g)).C.H i = ((packMap r f).C.H i).comp ((packMap r g).C.H i)
    rw [packMap_comp, Pocket.Hom.comp_C, Cx.Hom.comp_H]
  phi _ := .id _
  comm _ _ := by simp only [AddMonoidHom.id_apply]

namespace Coast

variable {k : Type} [Field k] {U : Scheme.{0}} (C : Coast k U)

abbrev rim (v : Bool) := EtSite.map (C.tip v)

abbrev pack (A : AbSh.{1,0} (EtSite U)) := Elle.pack C.rim A
abbrev packMap {A B : AbSh.{1,0} (EtSite U)} (f : A.Hom B) := Elle.packMap C.rim f

abbrev hc (i : ℤ) := packObs C.rim i

end Coast
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
