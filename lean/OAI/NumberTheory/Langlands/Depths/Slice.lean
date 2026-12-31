module

public import OAI.NumberTheory.Langlands.DepthOverlap
import OAI.NumberTheory.Langlands.Length.LengthBasic

import OAI.NumberTheory.Langlands.AFBasic

/-! # A profile slice as an embedded subobject -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Depths
open scoped Ac

variable {C : Ac} [Abel C] [Depths C] {X Y : C}

/-- Depth subobject. -/
def dCut (t : ℝ) (U : Sb X) : Sb X :=
  U.incl.push (D t U.obj)

theorem dCut_range (t : ℝ) (f : Mor X Y) :
    dCut t f.range = f.push (D t X) := by
  rw [dCut, ← push_D _ f.factor_epic, ← Mor.seq_push,f.factor_incl]

theorem push_dCut (t : ℝ) (f : Mor X Y) (U : Sb X) :
    f.push (dCut t U) = dCut t (f.push U) := by
  rw [← U.range_incl,dCut_range,← Mor.range_seq,dCut_range,Mor.seq_push]

variable (t ε : ℝ)

/-- Read the profile on [t,t+ε). -/
def slice (U : Sb X) : Sb X :=
  dCut t U ⊓ K ε X

theorem slice_le_K (U : Sb X) : slice t ε U ≤ K ε X :=
  inf_le_right

theorem push_slice_le (f : Mor X Y) (U : Sb X) :
    f.push (slice t ε U) ≤ slice t ε (f.push U) := by
  rw [slice,slice, ← push_dCut]
  exact le_inf (f.push_mono inf_le_left)
    ((f.push_mono inf_le_right).trans ((Mor.sends_iff_push).mp (sends_K _ _)))


omit [Depths C] in
theorem iso_push {f : Mor X Y} (hf : f.Monic) (U : Sb X) :
    Nonempty (IsoA U.obj (f.push U).obj) := by
  let e := U.incl ≫ₐ f
  have i : e.factor.Monic := by
    apply Mor.Monic.of_seq (g := e.range.incl)
    rw [e.factor_incl]
    exact U.incl_monic.seq hf
  have h : f.push U = e.range := by
    change _ = (U.incl ≫ₐ f).range
    rw [Mor.range_seq,U.range_incl]
  rw [h]
  exact ⟨(i.isIso e.factor_epic).iso⟩

theorem iso_slice (U : Sb X) :
    Nonempty (IsoA (K ε (D t U.obj).obj).obj (slice t ε U).obj) := by
  let f := (D t U.obj).incl ≫ₐ U.incl
  have hf : f.Monic := (Sb.incl_monic _).seq U.incl_monic
  have e : f.range = dCut t U := by rw [Mor.range_seq,Sb.range_incl]; rfl
  rw [slice, ← e, inf_comm, ← Mor.push_pull,pull_K _ hf]
  exact iso_push hf _

section
variable (ℓ : Length C ℝ) [ℓ.DepthBounded] {t ε : ℝ}

theorem profile_slice (ht : 0 ≤ t) (he : 0 < ε) (U : Sb X) :
    ℓ.profile (slice t ε U).obj 0 = ℓ.profile U.obj t := by
  obtain ⟨i⟩ := iso_slice t ε U
  rw [← ℓ.profile_iso i,ℓ.profile_K,max_self, ite_eq_left he,ℓ.profile_D _ ht le_rfl,add_zero]

open Filter Topology

theorem slice_slope (ht : 0 ≤ t) (U : Sb X) :
    Tendsto (fun ε => ℓ.sb (slice t ε U) / ε) (𝓝[>] 0) (𝓝 (ℓ.profile U.obj t)) := by
  rw [← add_zero t, ← ℓ.profile_D _ ht le_rfl,add_zero]
  have h := (ℓ.hasDerivWithinAt_h (D t U.obj).obj le_rfl)
  refine ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp
    (h.mono Set.Ioi_subset_Ici_self)).congr' ?_
  filter_upwards with ε
  obtain ⟨i⟩ := iso_slice t ε U
  rw [Length.sb, ← ℓ.iso i, ← Length.sb,ℓ.sb_K,slope_def_field]
  simp

end

section
variable [SemTensor C] [TensorRightExact C] {I : Type*} {ℓ : I → Length C ℝ}
  [∀ i, (ℓ i).DepthBounded] (h : Separating ℓ)
variable {d t ε : ℝ}
include h

theorem Separating.tensor_dCut (hx : Killed d X) (hy : ∀ i, (ℓ i).Flat d Y)
    (ht : 0 ≤ t) (U : Sb X) :
    (dCut t U).tensor (⊤ : Sb Y) = dCut t (U.tensor (⊤ : Sb Y)) := by
  rw [dCut,Sb.tensor_top _ Y,Sb.tensor_top,(tRight_rightExact _).sub_push,← Sb.tensor_top,
    h.tensor_D (hx.sub U) hy ht]
  exact (dCut_range t (U.incl ▷ₐ Y)).symm

end
end OAI.NumberTheory.Langlands.Depths
