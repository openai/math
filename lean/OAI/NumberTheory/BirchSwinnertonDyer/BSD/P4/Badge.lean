module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Represented
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# Lifting a cokernel

Two sensed objects rigged (via representable models), and a
split-mono map upstairs. A `Badge` assembles this information,
given a sensed cokernel, and computes a rig for it.

We also spell out what we need for comparing the lifted objects:
the reading vis-à-vis an inclusion, when the inclusion on the
readout lifts isomorphically.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rig

open _root_.CategoryTheory CategoryTheory Limits

variable {A C : Type*} [Category* A] [Category* C] {F : A ⥤ C}
variable {x y z t : C} {X : Rig F x} {Y : Rig F y} {Z : Rig F z} {T : Rig F t}

/-- Lifted isomorphism (unbundled). -/
structure Link (X : Rig F x) (Y : Rig F y) (f : x ⟶ y) : Prop where
  lsm : X.LSM Y f
  lse : X.LSE Y f

namespace Link

lemma lift {f : x ⟶ y} (h : X.Link Y f) : X.Lift Y f := h.lsm.lift

lemma of_ap {f : x ⟶ y} {F' : X.rep ⟶ Y.rep} (i : IsIso F') (e : X.ap Y F' = f) :
    X.Link Y f := e ▸ ⟨X.lsm_ap ..,X.lse_ap ..⟩


lemma cancel {f : x ⟶ y} {g : x ⟶ z} {k : y ⟶ z} (hf : X.Link Y f)
    (hg : X.Link Z g) (e : f ≫ k = g) : Y.Link Z k := by
  subst g
  obtain ⟨s,hs,r⟩ := hf.lse.exists_sec
  have s' : Y.LSM X s := ⟨hs,_,hf.lift,r⟩
  exact ⟨by simpa [reassoc_of% r] using s'.comp hg.lsm, hg.lse.of_comp' hf.lse⟩

end Link

section
variable {f : x ⟶ y} {f' : z ⟶ t} {r : x ⟶ z} {r' : y ⟶ t}
variable (sq : f ≫ r' = r ≫ f') (h : Z.Link T f')
include sq h

lemma link_lsm (hr : X.LSM Z r) (hr' : Y.LSM T r') : X.LSM Y f :=
  LSM.of_comp' (sq.symm ▸ hr.comp h.lsm) hr'

lemma link_push (hf : X.Lift Y f) (hr : X.LSE Z r) (hr' : Y.Lift T r') : Y.LSE T r' :=
  LSE.of_comp (sq.symm ▸ hr.comp h.lse) hf hr'

end
end BSD.P4.Rig

namespace BSD.P4.Double

open _root_.CategoryTheory CategoryTheory Limits P2

section
variable {A : Type*} [Category* A] [Abelian A] {x y : A}

lemma split_quot {f : x ⟶ y} (s : IsSplitMono f) : IsSplitEpi (cokernel.π f) := by
  refine .mk' ⟨cokernel.desc _ (𝟙 y - retraction f ≫ f) (by simp [Preadditive.comp_sub]), ?_⟩
  rw [← cancel_epi (cokernel.π f), cokernel.π_desc_assoc]
  simp [Preadditive.sub_comp]

end

variable {P C : Type*} [Category* P] [Preadditive P] [Category* C] [Abelian C]
variable {F : Obj P ⥤ C}
variable {x y z x' y' z' : C} {X : Rig F x} {Y : Rig F y} {X' : Rig F x'} {Y' : Rig F y'}

lemma quot_rep [IsIdempotentComplete P] {A B : Obj P} {f : A ⟶ B}
    (s : IsSplitMono f) (h : (reps P).essImage B) :
    (reps P).essImage (cokernel f) := by
  have := split_quot s
  let π := cokernel.π f
  have e : Retract (cokernel f) B := ⟨section_ π, π, by simp⟩
  exact ObjectProperty.IsStableUnderRetracts.of_retract e h

/-- A split model arrow with known sensed cokernel. -/
structure Badge (X : Rig F x) (Y : Rig F y) (f : X.rep ⟶ Y.rep) (π : y ⟶ z) : Prop where
  repr : Y.Represented
  split : IsSplitMono f
  ses : IsSES (X.ap Y f) π


namespace Badge

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {f : X.rep ⟶ Y.rep} {π : y ⟶ z} (b : Badge X Y f π)

include b in
lemma ses_map :
    IsSES (X.ap Y f) (Y.iso.inv ≫ F.map (cokernel.π f)) := by
  have := b.split
  exact ((IsSES.cokernel f).map F).of_iso X.iso Y.iso (.refl _) (by simp) (by simp)

@[instance_reducible] def rig (b : Badge X Y f π) : Rig F z where
  rep := cokernel f
  iso := b.ses_map.isCokernel.coconePointUniqueUpToIso b.ses.isCokernel

lemma ap_π : Y.ap b.rig (cokernel.π f) = π := by
  rw [Rig.ap, ← Category.assoc]
  exact b.ses_map.isCokernel.comp_coconePointUniqueUpToIso_hom b.ses.isCokernel .one

lemma lse_π : Y.LSE b.rig π := by
  have := split_quot b.split
  have h := Y.lse_ap b.rig (cokernel.π f)
  rwa [b.ap_π] at h

lemma represented [IsIdempotentComplete P] : b.rig.Represented :=
  quot_rep b.split b.repr

variable {f' : X'.rep ⟶ Y'.rep} {π' : y' ⟶ z'} (b' : Badge X' Y' f' π')
variable {a : X.rep ⟶ X'.rep} {k : Y.rep ⟶ Y'.rep} {u : z ⟶ z'}

lemma ap_map (w : f ≫ k = a ≫ f') (h : π ≫ u = Y.ap Y' k ≫ π') :
    b.rig.ap b'.rig (cokernel.map _ _ _ _ w) = u := by
  have := b.ses.epi
  rw [← cancel_epi π,h]
  nth_rw 1 [← b.ap_π]
  rw [← Rig.ap_comp,cokernel.π_desc,Rig.ap_comp _ Y',b'.ap_π]


lemma link (sq : IsPushout f a k f') (h : π ≫ u = Y.ap Y' k ≫ π') :
    b.rig.Link b'.rig u :=
  .of_ap (isIso_cokernel_map_of_isPushout sq) (b.ap_map b' sq.w h)

lemma lift (h : π ≫ u = Y.ap Y' k ≫ π') : b.rig.Lift b'.rig u :=
  b.lse_π.lift_of_comp (h.symm ▸ (Rig.lift_ap ..).comp b'.lse_π.lift)

lemma lse (hk : IsSplitEpi k) (h : π ≫ u = Y.ap Y' k ≫ π') : b.rig.LSE b'.rig u :=
  Rig.LSE.of_comp' (h.symm ▸ (Y.lse_ap Y' k).comp b'.lse_π) b.lse_π

lemma lsm [IsIdempotentComplete P] (sq : IsPullback f a k f') (h : π ≫ u = Y.ap Y' k ≫ π') :
    b.rig.LSM b'.rig u := by
  have := Abelian.mono_cokernel_map_of_isPullback sq
  have : IsSplitMono (cokernel.map _ _ _ _ sq.w) :=
    Obj.splitMono b.represented b'.represented _
  exact b.ap_map b' sq.w h ▸ Rig.lsm_ap ..

end Badge
end BSD.P4.Double

end OAI.NumberTheory.BirchSwinnertonDyer
