module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.FlatTensor
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Künneth

The Künneth morphism `kappa` is bijective over a field
(`kappa_bijective`). The proof over more general rings gives a long exact
sequence involving boundaries and cycles when these are flat for one
factor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG
open Function

variable (A : DG)

/-- The projection to boundaries. -/
def bdry : A.Hom A.boundaries.dg 1 :=
  A.differential.codRestrict _ (boundary_d A)

@[simp] theorem coe_bdry (x) : (A.bdry x : A) = A.d x := rfl

theorem bdry_linear (R : Type) [CommRing R] [Module R A] [A.Linear R] :
    A.bdry.Linear R :=
  (A.differential_linear R).codRestrict _ _

theorem ses_bdry : SES A.cycles.ι A.bdry.toRaise where
  injective := A.cycles.injective_ι
  exact := exact_iff_range.mpr ((Sub.range_ι _).trans (Sub.ext fun x => by
    change A.d x = 0 ↔ A.bdry x = 0
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩))
  surjective := by
    intro x
    obtain ⟨y,e⟩ := (show A.Boundary x.val from x.prop)
    exact ⟨y,Subtype.ext e⟩

theorem ses_classMap :
    SES (Sub.inclusion (boundaries_le_cycles (A:=A))) A.classMap where
  injective := Sub.injective_inclusion _
  exact := exact_iff_range.mpr ((Sub.range_inclusion _).trans
    (Sub.ext fun x => (classMap_eq_zero x).symm))
  surjective := A.surjective_classMap

@[simp] theorem d_boundaries (x) : A.boundaries.dg.d x = 0 :=
  Subtype.ext (boundaries_le_cycles x.prop)

end DG

namespace DG
open Function
open scoped TensorProduct

variable {R S : Type} [CommRing R] [CommRing S]
  {A B C D : DG} {i j k : ℤ} [Module R A] [Module R B]
  [A.Linear R] [B.Linear R] [Module R C] [Module R D] [C.Linear R] [D.Linear R]

namespace Kunneth

variable (R A B)
open tensor

def inclusion : (tensor R A.boundaries.dg B.H).Hom (tensor R A.cycles.dg B.H) :=
  mapLeft R B.H _ (Sub.inclusion_linear R boundaries_le_cycles)

def projection : (tensor R A.cycles.dg B.H).Hom (tensor R A.H B.H) :=
  mapLeft R B.H _ (A.classMap_linear R)

theorem surjective_projection : Surjective (projection R A B) :=
  surj_mapLeft B.H _ A.surjective_classMap

theorem inclusion_exact : Exact (inclusion R A B) (projection R A B) :=
  rexact_mapLeft B.H _ _ A.ses_classMap.exact A.surjective_classMap

abbrev Shift (A : DG) := A.boundaries.dg.raise (-1)

theorem cycleShift (x) : (Shift A).Cycle x :=
  raise_cycle.mpr (A.d_boundaries x)

def a := mapLeft R B _ (A.cycles.ι_linear R)
def b := mapLeft R B A.bdry.toRaise (show A.bdry.Linear R from A.bdry_linear R)

local instance [Module.Flat R A.boundaries.dg] : Module.Flat R (Shift A) :=
  (inferInstance : Module.Flat R A.boundaries.dg)

theorem ses [Module.Flat R A.boundaries.dg] : SES (a R A B) (b R A B) :=
  A.ses_bdry.tensorLeft_of_quot B _ _

abbrev z := kappaLeft R A.cycles.dg B (fun _ => d_cycles _)

def w : (tensor R A.boundaries.dg B.H).Hom (tensor R (Shift A) B).H (-1) :=
  (kappaLeft R (Shift A) B (cycleShift A)).composeLeft
    (mapLeft R B.H _ (raiser_linear _ R (-1)))

theorem bijective_w [Module.Flat R A.boundaries.dg] : Bijective (w R A B) :=
  (bijective_kappaLeft R (Shift A) B _).comp (bij_mapLeft B.H _ (bijective_raiser _ _))

theorem a_z (t) :
    (a R A B).H (z R A B t) = kappa R A B (projection R A B t) := by
  induction t using tensor.induction with
  | tmul x y =>
    induction y using H_induction
    simp [z,a,kappaLeft_tmul,projection,classMap_apply]
  | add _ _ h h' => simp [h,h']

variable [Module.Flat R A.boundaries.dg]

theorem δ_w (t) : (ses R A B).δ (w R A B t) = z R A B (inclusion R A B t) := by
  induction t using tensor.induction with
  | tmul x y =>
    obtain ⟨y,hy,rfl⟩ := B.exists_cl y
    obtain ⟨x,rfl⟩ : ∃ t, A.bdry t = x := A.ses_bdry.surjective x
    simp only [w,inclusion,z,Hom.composeLeft_apply,mapLeft_tmul,kappaLeft_tmul,Pair.H_cl]
    apply (ses R A B).triangle.δ_eq _ _ (tmul R A B x y)
    · rw [b,mapLeft_tmul]; rfl
    · simp [a,hy.eq]
  | add _ _ h h' => simp [h,h']

def obstruction : (tensor R A B).H.Hom (tensor R A.boundaries.dg B.H) 1 :=
  ((w R A B).inverse (bijective_w R A B)).composeRight (b R A B).H

theorem obstruction_linear : (obstruction R A B).Linear R := by
  have hw : (w R A B).Linear R :=
    (kappaLeft_linear R (Shift A) B (cycleShift A)).composeLeft
      (mapLeft_linear R B.H _ (raiser_linear _ R (-1)))
  have hb : (b R A B).Linear R := mapLeft_linear R B A.bdry.toRaise (A.bdry_linear R)
  exact ((Hom.Linear.inverse hw (bijective_w R A B)).composeRight hb.H : _)

theorem w_obstruction (t) : w R A B (obstruction R A B t) = (b R A B).H t :=
  (w R A B).apply_inverse (bijective_w R A B) ((b R A B).H t)

variable [Module.Flat R A.cycles.dg]

theorem les : LES (inclusion R A B) ((kappa R A B).comp (projection R A B)) (obstruction R A B) :=
  (LES.equiv (w R A B) (z R A B) (tensor R A B).H.id
    (δ_w R A B) (a_z R A B) (fun t => (w_obstruction R A B t).symm)
    (bijective_w ..) (bijective_kappaLeft ..) bijective_id).mpr
      (ses R A B).les.rotate.rotate

theorem kappa_injective : Injective (kappa R A B) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  obtain ⟨x,rfl⟩ := surjective_projection R A B x
  exact (inclusion_exact R A B x).mpr (((les R A B).middle x).mp e)

theorem kappa_exact : Exact (kappa R A B) (obstruction R A B) := by
  intro t
  rw [(les R A B).right]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := surjective_projection R A B x
    exact ⟨x,rfl⟩

theorem kappa_bijective_iff :
    Bijective (kappa R A B) ↔ Injective (inclusion R A B) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x e
    obtain ⟨t,rfl⟩ := ((les R A B).left x).mp e
    exact (kappa_exact R A B t).mpr (h.surjective t)
  · intro h
    exact ⟨kappa_injective R A B, fun t =>
      (kappa_exact R A B t).mp (h _ ((les R A B).left.apply_apply_eq_zero t))⟩

theorem bijective_of_flatH_left [Module.Flat R A.H] : Bijective (kappa R A B) :=
  (kappa_bijective_iff ..).mpr (A.ses_classMap.tensorLeft_of_quot B.H
    (Sub.inclusion_linear R _) (A.classMap_linear R)).injective

theorem bijective_of_flatH_right [Module.Flat R B.H] : Bijective (kappa R A B) :=
  (kappa_bijective_iff ..).mpr (A.ses_classMap.tensorLeft B.H
    (Sub.inclusion_linear R _) (A.classMap_linear R)).injective

end Kunneth

namespace Pair

variable {p : A.Pair B C}

/-- The pairing induces a tensor description of cohomology. -/
structure Kunneth (p : A.Pair B C) (R : Type) [CommRing R]
    [Module R A] [Module R B] [Module R C] [A.Linear R] [B.Linear R] [C.Linear R] : Prop where
  bilinear : p.Bilinear R
  bijective : Bijective (p.H.liftTensor bilinear.H.balanced)

theorem Bilinear.kappa_factor (hp : p.Bilinear R) :
    p.H.liftTensor hp.H.balanced = (p.liftTensor hp.balanced).H.comp (kappa R A B) := by
  apply tensor.hom_ext
  intro x y
  induction x using H_induction
  induction y using H_induction
  simp

theorem kunneth_iff_of_bijective (hp : p.Bilinear R) (h : Bijective (kappa R A B)) :
    p.Kunneth R ↔ (p.liftTensor hp.balanced).QI := by
  have e : p.Kunneth R ↔ Bijective (p.H.liftTensor hp.H.balanced) :=
    ⟨fun a => a.bijective,fun a => ⟨hp,a⟩⟩
  rw [e,hp.kappa_factor]
  exact h.of_comp_iff (p.liftTensor hp.balanced).H

end Pair

end DG
namespace DG

open Function
variable (K : Type) [Field K] (A B : DG) [Module K A] [Module K B] [A.Linear K] [B.Linear K]

theorem kappa_bijective : Bijective (kappa K A B) := Kunneth.bijective_of_flatH_left ..

theorem tmul_kunneth : (tmul K A B).Kunneth K :=
  ⟨tmul_bilinear K A B,kappa_bijective K A B⟩

theorem acyclic_tensor_left (h : A.Acyclic) : (tensor K A B).Acyclic := by
  rw [acyclic_iff]
  intro z
  obtain ⟨z,rfl⟩ := (kappa_bijective K A B).2 z
  induction z using tensor.induction with
  | tmul x y => rw [acyclic_iff.mp h x]; simp
  | add _ _ h h' => simp [h,h']

theorem acyclic_tensor_right (h : B.Acyclic) : (tensor K A B).Acyclic :=
  ((tensor.swap K A B).qi_of_bijective (tensor.bijective_swap ..)).acyclic_iff.mpr
    (acyclic_tensor_left K B A h)

variable {A B K}
  {C D : DG} [Module K C] [Module K D] [C.Linear K] [D.Linear K] {i j : ℤ}

theorem Pair.kunneth_iff {p : A.Pair B C} (hp : p.Bilinear K) :
    p.Kunneth K ↔ (p.liftTensor hp.balanced).QI :=
  Pair.kunneth_iff_of_bijective hp (kappa_bijective ..)

namespace tensor

theorem qi_mapL {f : A.Hom C i} {g : B.Hom D j} (hf : f.Linear K) (hg : g.Linear K)
    (h : f.QI) (k : g.QI) : (mapL K f g hf hg).QI := by
  rw [Hom.QI,← (kappa_bijective K A B).of_comp_iff]
  have e : kappa K C D ∘ mapL K f.H g.H hf.H hg.H =
      (mapL K f g hf hg).H ∘ kappa K A B := funext (kappa_mapL f g hf hg)
  rw [← e]
  exact (kappa_bijective ..).comp (bij_mapL _ _ h k)

variable (B) in
theorem qi_mapLeft {f : A.Hom C i} (hf : f.Linear K) (h : f.QI) :
    (mapLeft K B f hf).QI := by
  rw [mapLeft,Hom.qi_cast]
  exact qi_mapL _ _ h (Hom.qi_id _)

variable (A) in
theorem qi_mapRight {g : B.Hom D j} (hg : g.Linear K) (h : g.QI) :
    (mapRight K A g hg).QI := by
  rw [mapRight,Hom.qi_cast]
  exact qi_mapL _ _ (Hom.qi_id _) h

end tensor

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
