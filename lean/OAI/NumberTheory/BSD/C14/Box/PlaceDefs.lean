module

public import OAI.NumberTheory.BSD.C03.LocalStage
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs

/-!
# Dual boxes at a place: definitions

We go through the arithmetic category. A local dual cut in a reduction
extends to an arithmetic dual cut by dual image along reduction projection.
This is injective and respects changing duration by prefix.

A dual box is obtained by tensoring extensions, then contracting again.
The validity of this prescription uses monoidality; see later lemmas.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} (v : A.BarePlace)
variable (t : ℝ) (B D : A.Bundle)

def dextend (U : (v.RL t B).DCut) : B.obj.DCut :=
  (v.proj t B.obj).dmap ((v.wrapR t B).dual.symm U)

def dcontract (X : B.obj.DCut) : (v.RL t B).DCut :=
  (v.wrapR t B).dual ((v.proj t B.obj).dcomap X)

/-- The dual box in a fixed-duration reduction. -/
def dbox [A.Tensor] (U : (v.RL t B).DCut) (V : (v.RL t D).DCut) :
    (v.RL t (B ⊗ᵦ D)).DCut :=
  v.dcontract t (B ⊗ᵦ D) (v.dextend t B U ⊗ᵈ v.dextend t D V)

/-! ## Extension and contraction -/

theorem dextend_gc : GaloisConnection (v.dextend t B) (v.dcontract t B) := by
  intro U X
  rw [dextend, Hom.dmap_le_iff_le_dcomap]
  exact (v.wrapR t B).dual.symm_apply_le

theorem dextend_mono : Monotone (v.dextend t B) := (v.dextend_gc t B).monotone_l

theorem dcontract_mono : Monotone (v.dcontract t B) := (v.dextend_gc t B).monotone_u

@[simp] theorem dextend_bot : v.dextend t B ⊥ = ⊥ := (v.dextend_gc t B).l_bot

@[simp] theorem dcontract_top : v.dcontract t B ⊤ = ⊤ := (v.dextend_gc t B).u_top

theorem dextend_top : v.dextend t B ⊤ = (v.proj t B.obj).drange := by
  rw [dextend, map_top, Hom.dmap_top]

theorem dextend_dcontract (X : B.obj.DCut) :
    v.dextend t B (v.dcontract t B X) = v.dextend t B ⊤ ⊓ X := by
  rw [dextend_top, dextend, dcontract, OrderIso.symm_apply_apply, Hom.dmap_dcomap]

@[simp] theorem dcontract_dextend (U : (v.RL t B).DCut) :
    v.dcontract t B (v.dextend t B U) = U := by
  rw [dcontract, dextend, Hom.dcomap_dmap_of_injective, OrderIso.apply_symm_apply]
  exact Hom.injective_dapply.mpr (v.proj_surjective _ _)

theorem dextend_injective : Function.Injective (v.dextend t B) :=
  Function.LeftInverse.injective (v.dcontract_dextend t B)

theorem dextend_le_dextend {U V : (v.RL t B).DCut} :
    v.dextend t B U ≤ v.dextend t B V ↔ U ≤ V := by
  rw [v.dextend_gc, dcontract_dextend]

@[simp] theorem dcontract_bot : v.dcontract t B ⊥ = ⊥ := by
  rw [← v.dcontract_dextend t B ⊥, dextend_bot]

theorem dextend_sup (U V : (v.RL t B).DCut) :
    v.dextend t B (U ⊔ V) = v.dextend t B U ⊔ v.dextend t B V :=
  (v.dextend_gc t B).l_sup

theorem dcontract_inf (X Y : B.obj.DCut) :
    v.dcontract t B (X ⊓ Y) = v.dcontract t B X ⊓ v.dcontract t B Y :=
  (v.dextend_gc t B).u_inf

theorem dextend_inf_dcontract (U : (v.RL t B).DCut) (X : B.obj.DCut) :
    v.dextend t B (U ⊓ v.dcontract t B X) = v.dextend t B U ⊓ X := by
  rw [dextend, map_inf, dcontract, OrderIso.symm_apply_apply, Hom.dmap_inf_dcomap, dextend]

theorem dextend_inf (U V : (v.RL t B).DCut) :
    v.dextend t B (U ⊓ V) = v.dextend t B U ⊓ v.dextend t B V := by
  rw [← dextend_inf_dcontract, dcontract_dextend]

/-! ## Naturality -/

theorem dextend_dmap (f : B.obj ⟶ₒ D.obj) (V : (v.RL t D).DCut) :
    v.dextend t B (((v.redL t).map f).dmap V) = f.dmap (v.dextend t D V) := rfl

theorem dcontract_dcomap (f : B.obj ⟶ₒ D.obj) (X : B.obj.DCut) :
    v.dcontract t D (f.dcomap X) = ((v.redL t).map f).dcomap (v.dcontract t B X) := by
  symm
  refine eq_of_forall_le_iff fun V => ?_
  rw [← Hom.dmap_le_iff_le_dcomap, ← v.dextend_gc, v.dextend_dmap t B D,
    Hom.dmap_le_iff_le_dcomap, v.dextend_gc]

theorem dextend_dker (f : B.obj ⟶ₒ D.obj) :
    v.dextend t D ((v.redL t).map f).dker = v.dextend t D ⊤ ⊓ f.dker := by
  rw [← dextend_dcontract, Hom.dker, Hom.dker, v.dcontract_dcomap t B D, dcontract_bot]

-- Telescope order duration h, then B.
theorem dextend_dmap_shorter {s t : ℝ} (h : s ≤ t) (B : A.Bundle) (U : (v.RL s B).DCut) :
    v.dextend t B ((v.shorterL h B.obj).dmap U) = v.dextend s B U := rfl

theorem dextend_top_le {s t : ℝ} (h : s ≤ t) (B : A.Bundle) :
    v.dextend s B ⊤ ≤ v.dextend t B ⊤ := by
  rw [← v.dextend_dmap_shorter h]
  exact v.dextend_mono t B le_top

end OAI.NumberTheory.BSD.AC.BarePlace
