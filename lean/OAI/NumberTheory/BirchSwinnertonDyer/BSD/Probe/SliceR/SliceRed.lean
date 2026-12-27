module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatRed

/-!
# Reductions on slices

A modulo-n reduction endofunctor for SliceR. Define `Mod` testing
reduction in SliceAb. Thus for slice-restrictions of reductions we
get Mod. Lift the universal property back to SliceR to compare Mod-arrows,
functorially.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.Probe.SliceR
open SharedCat.Adic

variable {P : Probe} {U : P.C} {X Y Z : SliceR U}

/-- This arrow is a reduction modulo m. -/
def Mod (m : ℕ) (π : X ⟶ Y) : Prop := IsReduction m ((toAb U).map π)

namespace Mod
variable {m : ℕ} {π : X ⟶ Y} {π' : X ⟶ Z}

lemma over (U : P.C) {V W : P.RAb} {t : V ⟶ W}
    (h : IsReduction m t) : Mod m ((P.over U).map t) :=
  h.map (P.slice U)

variable (h : Mod m π)
include h

lemma reduction : IsReduction m ((toAb U).map π) := h

lemma epi : Epi π := by
  have := h.reduction.epi
  exact (toAb U).epi_of_epi_map inferInstance

lemma kill : m • 𝟙 Y = 0 := by
  apply (toAb U).map_injective
  rw [Functor.map_nsmul,(toAb U).map_id,Functor.map_zero]
  exact h.reduction.kill

lemma smul_zero : m • π = 0 := by
  rw [← Category.comp_id π, ← Preadditive.comp_nsmul, h.kill, comp_zero]

def desc (t : X ⟶ Z) (ht : m • t = 0) : Y ⟶ Z :=
  (toAb U).preimage (h.reduction.desc ((toAb U).map t)
    (by rw [← Functor.map_nsmul, ht, Functor.map_zero]))

@[reassoc (attr := simp)]
lemma fac (t : X ⟶ Z) (ht : m • t = 0) : π ≫ h.desc t ht = t := by
  apply (toAb U).map_injective
  rw [Functor.map_comp, desc, Functor.map_preimage, IsReduction.fac]

def iso (h' : Mod m π') : Y ≅ Z where
  hom := h.desc _ h'.smul_zero
  inv := h'.desc _ h.smul_zero
  hom_inv_id := by
    have := h.epi
    rw [← cancel_epi π, fac_assoc, fac, Category.comp_id]
  inv_hom_id := by
    have := h'.epi
    rw [← cancel_epi π', fac_assoc, fac, Category.comp_id]

@[reassoc (attr := simp)]
lemma iso_hom (h' : Mod m π') : π ≫ (h.iso h').hom = π' := h.fac _ h'.smul_zero
@[reassoc (attr := simp)]
lemma iso_inv (h' : Mod m π') : π' ≫ (h.iso h').inv = π := h'.fac _ h.smul_zero

end Mod

namespace Modulo
variable (m : ℕ)

def π (X : SliceR U) : X ⟶ (Red m X.obj).over U :=
  (P.over U).map (SharedCat.Adic.mk m X.obj)

lemma isMod (X : SliceR U) : Mod m (π m X) :=
  .over _ ⟨inferInstance,.cokernel _⟩

instance (X : SliceR U) : Epi (π m X) := (isMod m X).epi

def map (f : X ⟶ Y) : (Red m X.obj).over U ⟶ (Red m Y.obj).over U :=
  (isMod m X).desc (f ≫ π m Y)
    (by rw [← Preadditive.comp_nsmul,(isMod m Y).smul_zero,comp_zero])

@[reassoc (attr := simp)]
lemma π_map (f : X ⟶ Y) : π m X ≫ map m f = f ≫ π m Y :=
  (isMod m X).fac _ _

end Modulo

open Modulo

variable (U)

/-- Reduction endofunctor. -/
@[instance_reducible]
def modulo (m : ℕ) : SliceR U ⥤ SliceR U where
  obj X := (Red m X.obj).over U
  map f := map m f
  map_id X := by rw [← cancel_epi (π m X)]; simp
  map_comp {X Y Z} _ _ := by rw [← cancel_epi (π m X)]; simp

variable (m : ℕ)

instance : (modulo U m).Additive where
  map_add {X Y f g} := by
    change map m _ = map m f + map m g
    rw [← cancel_epi (π m X), π_map, Preadditive.add_comp,
      Preadditive.comp_add, π_map, π_map]

def quotient (X : SliceR U) : X ⟶ (modulo U m).obj X := π m X

variable {U m}

lemma mod_quotient (m : ℕ) (X : SliceR U) : Mod m (quotient U m X) := isMod m X

instance (X : SliceR U) : Epi (quotient U m X) := (mod_quotient m X).epi

@[reassoc]
lemma quot_nat (f : X ⟶ Y) :
    quotient U m X ≫ (modulo U m).map f = f ≫ quotient U m Y := π_map m f

variable {C : Type*} [Category* C] {G H : C ⥤ SliceR U}
  (p : G ⟶ H) (h : ∀ X, Mod m (p.app X))

/-- Comparison iso for any functorial reduction. -/
def moduloIso : G ⋙ modulo U m ≅ H :=
  NatIso.ofComponents (fun X => (mod_quotient m (G.obj X)).iso (h X)) (by
    intro X Y f
    change (modulo U m).map (G.map f) ≫ ((mod_quotient m (G.obj Y)).iso (h Y)).hom =
      ((mod_quotient m (G.obj X)).iso (h X)).hom ≫ H.map f
    rw [← cancel_epi (quotient U m (G.obj X)), quot_nat_assoc, Mod.iso_hom,
      Mod.iso_hom_assoc, p.naturality])

@[reassoc]
lemma moduloIso_hom (X : C) :
    quotient U m (G.obj X) ≫ (moduloIso p h).hom.app X = p.app X :=
  (mod_quotient m (G.obj X)).iso_hom (h X)

@[reassoc]
lemma moduloIso_inv (X : C) :
    p.app X ≫ (moduloIso p h).inv.app X = quotient U m (G.obj X) :=
  (mod_quotient m (G.obj X)).iso_inv (h X)

end BSD.Probe.SliceR

namespace BSD.Probe.SliceR
variable {P : Probe} {U : P.C} {X Y : SliceR U} {I : Type}

def Sep (n : I → ℕ) (Y : SliceR U) : Prop :=
  ∀ (X : SliceR U) (f g : X ⟶ Y),
    (∀ i, f ≫ quotient U (n i) Y = g ≫ quotient U (n i) Y) → f = g

variable {n : I → ℕ}

lemma Sep.map (h : Sep n Y) {f g : X ⟶ Y}
    (w : ∀ i, (modulo U (n i)).map f = (modulo U (n i)).map g) : f = g :=
  h _ _ _ (fun i => by rw [← quot_nat,← quot_nat,w])

lemma Sep.of_mono (h : Sep n Y) (f : X ⟶ Y) [Mono f] : Sep n X := by
  intro V g j w
  rw [← cancel_mono f]
  apply h
  intro i
  rw [Category.assoc,Category.assoc,← quot_nat,← Category.assoc,w,Category.assoc]

lemma Sep.of_joint {Z : I → SliceR U} (π : ∀ i, Y ⟶ Z i)
    (char : ∀ i, n i • π i = 0)
    (joint : ∀ (X : SliceR U) (f g : X ⟶ Y), (∀ i, f ≫ π i = g ≫ π i) → f = g) :
    Sep n Y := by
  intro V f g w
  apply joint
  intro i
  rw [← (mod_quotient (n i) Y).fac (π i) (char i), ← Category.assoc, w, Category.assoc]

lemma joint_over {W : P.RAb} {Z : I → P.RAb} (π : ∀ i, W ⟶ Z i)
    (joint : ∀ (A : P.RAb) (f g : A ⟶ W), (∀ i, f ≫ π i = g ≫ π i) → f = g)
    (f g : X ⟶ (P.over U).obj W)
    (h : ∀ i, f ≫ (P.over U).map (π i) = g ≫ (P.over U).map (π i)) : f = g := by
  have : Mono (Pi.lift π) :=
    ⟨fun _ _ e => joint _ _ _ fun i => by rw
      [← Pi.lift_comp_π π i, ← Category.assoc,e,Category.assoc]⟩
  rw [← cancel_mono ((P.over U).map (Pi.lift π))]
  apply (isLimitOfPreserves (P.over U) (limit.isLimit (Discrete.functor Z))).hom_ext
  intro i
  change (f ≫ (P.over U).map (Pi.lift π)) ≫ (P.over U).map (Pi.π Z i.as) =
    (g ≫ (P.over U).map (Pi.lift π)) ≫ (P.over U).map (Pi.π Z i.as)
  rw [Category.assoc,Category.assoc,← Functor.map_comp,Pi.lift_comp_π,h]

lemma Sep.over {W : P.RAb} {Z : I → P.RAb} (π : ∀ i, W ⟶ Z i)
    (char : ∀ i, n i • π i = 0)
    (joint : ∀ (A : P.RAb) (f g : A ⟶ W), (∀ i, f ≫ π i = g ≫ π i) → f = g) :
    Sep n ((P.over U).obj W) :=
  .of_joint _ (fun i => by rw [← Functor.map_nsmul,char,Functor.map_zero]) fun _ => joint_over π joint

end BSD.Probe.SliceR

end OAI.NumberTheory.BirchSwinnertonDyer
