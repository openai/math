module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfDefs

/-!
# Entropy as length
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.Probe

open RAb RAb.Part SharedCat

universe u
variable {P : Probe.{u}} {X Y : P.RAb}

@[simp] theorem h_image_of_mono (A B : X.Part) (f : X ⟶ Y) [Mono f] :
    h (A.image f) (B.image f) = h A B := by rw [h_image,preimage_image_of_mono]

@[simp] theorem h_preimage_of_epi (A B : Y.Part) (f : X ⟶ Y) [Epi f] :
    h (A.preimage f) (B.preimage f) = h A B := by rw [←h_image,image_preimage_of_epi]

theorem h_image_zero (A : X.Part) (f : X ⟶ Y) [Mono f] :
    h (A.image f) 0 = h A 0 := by
  simpa only [image_zero] using h_image_of_mono A 0 f

namespace RAb

theorem entropy_iso (e : X ≅ Y) : X.entropy = Y.entropy := by
  have hh := h_image_zero ⊤ e.hom
  rw [image_top] at hh
  exact hh.symm


theorem isZero_iff (X : P.RAb) :
    IsZero X ↔ ∀ {U} (x : X U), x = 0 := by
  rw [IsZero.iff_id_eq_zero]
  exact ⟨fun e _ x => congr_apply e x,fun e => hom_ext _ _ e⟩

@[simp] theorem entropy_eq_zero : X.entropy = 0 ↔ IsZero X := by
  rw [entropy,h_eq_zero,Part.le_iff,isZero_iff]; simp

theorem entropy_exact {S : ShortComplex P.RAb} (e : S.ShortExact) :
    S.X₂.entropy = S.X₁.entropy + S.X₃.entropy := by
  have := e.mono_f
  have := e.epi_g
  rw [←h_add_top (Part.image ⊤ S.f),h_image_zero,
    (exact_iff_part S).mp e.exact,←h_image,image_top,add_comm]
  rfl

instance : LengthInf P.RAb where
  chosen := {
    toFun := entropy
    zero' e := entropy_eq_zero.mpr e
    nonneg' _ := bot_le
    iso' := entropy_iso
    exact' := entropy_exact
  }
  faithful _ := entropy_eq_zero.mp

theorem entropy_eq_elen (X : P.RAb) : X.entropy = elen X := rfl

end RAb

theorem esize_eq (S : Subobject X) : esize S = h S.part 0 :=
  (h_image_zero ⊤ S.arrow).symm

theorem erk_eq (f : X ⟶ Y) : erk f = h (Part.image ⊤ f) 0 := by
  change esize (imageSubobject f) = _
  simpa only [Subobject.part_image] using esize_eq (imageSubobject f)

theorem h_image_proj (A : X.Part) (T : Subobject X) :
    h (A.image T.proj) 0 = h A T.part := by
  have e : Part.preimage 0 T.proj = T.part := by ext; simp
  rw [h_image,e]

theorem elen_quot_eq (S : Subobject X) : elen S.quot = h ⊤ S.part := by
  rw [←h_image_proj,image_top]
  rfl

theorem erk_proj_eq (S T : Subobject X) :
    erk (S.arrow ≫ T.proj) = h S.part T.part := by
  rw [erk_eq,image_comp,h_image_proj]
  rfl

theorem esize_iSup {ι : Sort*} (S : ι → Subobject X) (hd : Directed (· ≤ ·) S) :
    esize (⨆ i, S i) = ⨆ i, esize (S i) := by
  simp only [esize_eq,Subobject.part_iSup S hd,h_iSup]


theorem h_trans_group {A B C : X.Part} (hs : A + B ≤ A) (hb : B.IsGroup) (cb : C ≤ B) :
    h A C = h A B + h B C :=
  le_antisymm (h_triangle ..) <|
    calc
      _ ≤ h A (C-B) + h B C :=
        add_le_add (h_anti_right _ ((Part.sub_mono cb le_rfl).trans hb.sub_self.le)) le_rfl
      _ ≤ h (A+B) C := h_shear ..
      _ ≤ _ := h_mono_left hs _

theorem h_trans_subobject {S T : Subobject X} (ts : T ≤ S)
    {C : X.Part} (ct : C ≤ T.part) :
    h S.part C = h S.part T.part + h T.part C :=
  h_trans_group ((add_le_add le_rfl (Subobject.part_mono ts)).trans S.part_add_self.le)
    T.isGroup_part ct

theorem h_top_eq_of_eq {A : X.Part} (fin : X.entropy ≠ ∞) (g : h A 0 = X.entropy) :
    A = ⊤ := by
  have e := h_add_top A
  rw [g] at e
  apply top_unique
  apply h_eq_zero.mp
  exact (ENNReal.add_left_inj fin).mp (e.trans (zero_add _).symm)

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
