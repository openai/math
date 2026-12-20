module

public import OAI.NumberTheory.BSD.C08.Pose.Root
import OAI.NumberTheory.BSD.Cat.Exact

/-! Isomorphic presentations. -/

@[expose] public section
noncomputable section
open Function

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose

variable {S : Stage} {B C D X Y Z : S.Obj}
variable (P : B.Pose X) (Q : C.Pose Y)

structure DescIso (e : B ≅ₒ C) (u : X ≅ₒ Y) : Prop where
  hom : P.Desc Q e.hom u.hom
  inv : Q.Desc P e.symm.hom u.symm.hom

namespace DescIso
variable {P Q} {R : D.Pose Z} {e : B ≅ₒ C} {u : X ≅ₒ Y} {f : C ≅ₒ D} {v : Y ≅ₒ Z}

theorem refl (P : B.Pose X) : P.DescIso P (.refl _) (.refl _) where
  hom := .id P
  inv := by rw [Iso.symm_refl, Iso.symm_refl]; exact .id P

theorem trans (d : P.DescIso Q e u) (d' : Q.DescIso R f v) :
    P.DescIso R (e.trans f) (u.trans v) where
  hom := d'.hom.comp d.hom
  inv := by rw [Iso.symm_trans, Iso.symm_trans]; exact d.inv.comp d'.inv

theorem symm (d : P.DescIso Q e u) : Q.DescIso P e.symm u.symm where
  hom := d.inv
  inv := by rw [Iso.symm_symm, Iso.symm_symm]; exact d.hom

theorem of_square (j : P.bar ≅ₒ Q.bar)
    (hπ : Q.π.comp e.hom = j.hom.comp P.π)
    (hι : Q.ι.comp u.hom = j.hom.comp P.ι) :
    P.DescIso Q e u where
  hom := .of_square j.hom hπ hι
  inv := by
    refine .of_square j.symm.hom ?_ ?_
    · rw [← Hom.cancel_left j.injective, ← Hom.assoc, ← hπ]
      rw [Hom.assoc, Iso.hom_symm_comp, Hom.comp_id, ← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp]
    · rw [← Hom.cancel_left j.injective, ← Hom.assoc, ← hι]
      rw [Hom.assoc, Iso.hom_symm_comp, Hom.comp_id, ← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp]

theorem of_iff (h : ∀ (a : B) (x : X), Q.Coin (e a) (u x) ↔ P.Coin a x) :
    P.DescIso Q e u where
  hom _ _ := (h _ _).mpr
  inv _ _ haa := (h _ _).mp (by simpa using haa)

theorem full (e : B ≅ₒ C) : (Pose.full B).DescIso (Pose.full C) e e :=
  ⟨.full _, .full _⟩

variable (d : P.DescIso Q e u)
include d

theorem coin_iff (a : B) (x : X) :
    Q.Coin (e a) (u x) ↔ P.Coin a x :=
  ⟨fun h ↦ by simpa using d.inv h, fun h ↦ d.hom h⟩

theorem map_lo : e.hom.map P.lo = Q.lo := by
  apply le_antisymm d.hom.adm.lo
  simpa using e.hom.map_mono d.inv.adm.lo

theorem map_hi : e.hom.map P.hi = Q.hi := by
  apply le_antisymm d.hom.adm.hi
  simpa using e.hom.map_mono d.inv.adm.hi

theorem map_pre (U) : e.hom.map (P.pre U) = Q.pre (u.hom.map U) := by
  rw [d.hom.pre_map, ← d.map_lo, sup_eq_right.mpr (e.hom.map_mono (P.le_pre _))]

theorem comap_pre (V) : e.hom.comap (Q.pre V) = P.pre (u.hom.comap V) := by
  rw [d.hom.pre_comap]
  refine (inf_eq_right.mpr ?_).symm
  calc e.hom.comap (Q.pre V)
      _ ≤ e.hom.comap Q.hi := e.hom.comap_mono (Q.pre_le V)
      _ = P.hi := by rw [← d.map_hi, Hom.comap_map_of_injective e.injective]

end DescIso
end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Bundle.Pose

variable {A : AC} {B C D X Y Z : A.Bundle}
variable (P : B.Pose X) (Q : C.Pose Y)

structure DescIso (e : B ≅ᵦ C) (u : X ≅ᵦ Y) : Prop where
  hom : P.Desc Q e.hom u.hom
  inv : Q.Desc P e.symm.hom u.symm.hom

namespace DescIso
variable {P Q} {R : D.Pose Z} {e : B ≅ᵦ C} {u : X ≅ᵦ Y} {f : C ≅ᵦ D} {v : Y ≅ᵦ Z}

theorem fiber (d : P.DescIso Q e u) :
    P.fiber.DescIso Q.fiber e.fiber u.fiber :=
  ⟨d.hom.fiber, d.inv.fiber⟩

theorem of_fiber (d : P.fiber.DescIso Q.fiber e.fiber u.fiber) :
    P.DescIso Q e u :=
  ⟨⟨d.hom⟩, ⟨d.inv⟩⟩

theorem refl (P : B.Pose X) : P.DescIso P (.refl _) (.refl _) :=
  of_fiber (.refl _)

theorem trans (d : P.DescIso Q e u) (d' : Q.DescIso R f v) :
    P.DescIso R (e.trans f) (u.trans v) :=
  of_fiber (d.fiber.trans d'.fiber)

theorem symm (d : P.DescIso Q e u) : Q.DescIso P e.symm u.symm :=
  of_fiber d.fiber.symm

theorem of_square (j : P.bar ≅ᵦ Q.bar)
    (hπ : Q.π ∘ᵦ e.hom = j.hom ∘ᵦ P.π)
    (hι : Q.ι ∘ᵦ u.hom = j.hom ∘ᵦ P.ι) :
    P.DescIso Q e u :=
  of_fiber (.of_square j.fiber (congrArg Hom.fiber hπ) (congrArg Hom.fiber hι))

theorem full (e : B ≅ᵦ C) : (Pose.full B).DescIso (Pose.full C) e e :=
  ⟨.full _, .full _⟩

variable (d : P.DescIso Q e u)
include d

theorem map_lo : e.fiber.hom.map P.lo = Q.lo :=
  d.fiber.map_lo

theorem map_hi : e.fiber.hom.map P.hi = Q.hi :=
  d.fiber.map_hi

theorem map_pre (U) : e.fiber.hom.map (P.pre U) = Q.pre (u.fiber.hom.map U) :=
  d.fiber.map_pre U

theorem comap_pre (V) : e.fiber.hom.comap (Q.pre V) = P.pre (u.fiber.hom.comap V) :=
  d.fiber.comap_pre V

end DescIso

theorem DescIso.pull (e : C ≅ᵦ B) :
    (P.pull e).DescIso P e (.refl X) where
  hom := .pull _ _
  inv := by
    constructor
    rw [Iso.hom_fiber, Iso.hom_fiber, Iso.symm_fiber, Iso.symm_fiber,
      Iso.refl_fiber, Obj.Iso.symm_refl]
    exact (Desc.pull_symm _ _).fiber

theorem DescIso.push (e : X ≅ᵦ Y) :
    P.DescIso (P.push e) (.refl B) e where
  hom := .push _ _
  inv := by
    constructor
    rw [Iso.hom_fiber, Iso.symm_fiber, Iso.refl_fiber, Obj.Iso.symm_refl]
    exact (Desc.push_symm _ _).fiber

end OAI.NumberTheory.BSD.AC.Bundle.Pose
