module

public import OAI.NumberTheory.Langlands.Length.Flat.Reflect
public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Overlap of rectangles in a flat window -/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open Depths
open scoped Ac

variable {C : Ac} [Abel C] [Depths C] [SemTensor C]

/-- Profile multiplicativity and cut-off. -/
structure Length.ProfileLaw (ℓ : Length C ℝ) : Prop where
  tensor (X Y : C) (t : ℝ) :
    ℓ.profile (X ⊗ₒ Y) t = ℓ.profile X t * ℓ.profile Y t
  kill {X Y : C} {d : ℝ} : Killed d X → Killed d (X ⊗ₒ Y)

namespace Length.ProfileLaw
variable {ℓ : Length C ℝ} [ℓ.DepthBounded]
variable {d : ℝ} {X Y : C} (h : ProfileLaw ℓ)
include h

section
variable [TensorRightExact C]

theorem image (hd : 0 ≤ d) (hx : ℓ.Flat d X) (U : Sb X) (Y : C) :
    ℓ.sb (U.tensor (⊤ : Sb Y)) =
      ∫ t in (0:ℝ)..d, ℓ.profile U.obj (d-t) * ℓ.profile Y t := by
  rw [Sb.tensor_top]
  have s := U.short
  obtain ⟨e,g⟩ := tRight_rightExact Y s.exact s.epic
  exact hx.rank_tensor hd s e g (h.kill hx.killed) Y (h.tensor _ _) (h.tensor _ _)

theorem overlap (hd : 0 ≤ d) (hx : ℓ.Flat d X) (hy : ℓ.Flat d Y) (U : Sb X) (V : Sb Y) :
    ℓ.sb (U.tensor ⊤ ⊓ (⊤ : Sb X).tensor V) =
      ∫ t in (0:ℝ)..d, ℓ.profile U.obj t * ℓ.profile V.obj t := by
  rw [← hy.rank_tensor_sub hd V.short, ← h.image hd hx, ← h.image hd hx]
  rw [Sb.top_tensor, (tLeft_rightExact _).sub_eq_ker_proj,eq_sub_iff_add_eq,add_comm]
  have p := ℓ.sb_push_add (X ◁ₐ V.proj) (U.tensor ⊤)
  rw [Sb.push_tensor,Mor.aid_push,Mor.push_top,V.proj_epic.range] at p
  exact p

end

theorem len_le (hd : 0 ≤ d) (hy : Killed d Y) :
    ℓ (X ⊗ₒ Y) ≤ ℓ.profile X 0 * ℓ Y := by
  have hk := (h.kill (Y := X) hy).iso (tBraid ..)
  rw [← ℓ.h_killed hk,← ℓ.h_killed hy, ← ℓ.integral_profile_zero _ hd,
    ← ℓ.integral_profile_zero _ hd,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hd (ℓ.intervalIntegrable_profile ..)
    ((ℓ.intervalIntegrable_profile ..).const_mul _) fun t ht => ?_
  rw [h.tensor]
  exact mul_le_mul_of_nonneg_right (ℓ.profile_anti _ ht.1) (ℓ.profile_nonneg ..)

theorem overlap_le [TensorRightExact C]
    (hd : 0 ≤ d) (hx : ℓ.Flat d X) (hy : ℓ.Flat d Y) (U : Sb X) (V : Sb Y) :
    ℓ.sb (U.tensor ⊤ ⊓ (⊤ : Sb X).tensor V) ≤ ℓ.profile U.obj 0 * ℓ.sb V := by
  rw [h.overlap hd hx hy]
  unfold Length.sb
  convert h.len_le (X := U.obj) hd (hy.killed.sub V) using 1
  rw [← ℓ.h_killed (h.kill (hx.killed.sub U)),← ℓ.integral_profile_zero _ hd]
  simp only [h.tensor]

theorem profile_flat (hx : Killed d X) (hy : ℓ.Flat d Y) (t : ℝ) :
    ℓ.profile (X ⊗ₒ Y) t = ℓ.profile X t * ℓ.profile Y 0 := by
  rw [h.tensor,hy.profile_eq]
  split
  · rfl
  · rename_i e
    rw [← ℓ.profile_clamp X t,ℓ.profile_killed (hx.mono (not_lt.mp e))]
    simp

theorem h_flat (hx : Killed d X) (hy : ℓ.Flat d Y) {t} (ht : 0 ≤ t) :
    ℓ.h (X ⊗ₒ Y) t = ℓ.h X t * ℓ.profile Y 0 := by
  rw [← ℓ.integral_profile_zero _ ht, ← ℓ.integral_profile_zero _ ht,
      ← intervalIntegral.integral_mul_const]
  congr 1
  exact funext (h.profile_flat hx hy)

theorem len_flat (hx : Killed d X) (hy : ℓ.Flat d Y) :
    ℓ (X ⊗ₒ Y) = ℓ X * ℓ.profile Y 0 := by
  have k := hx.mono (le_max_right 0 d)
  rw [← ℓ.h_killed (h.kill k), ← ℓ.h_killed k,h.h_flat hx hy (le_max_left ..)]

theorem cyl [TensorRightExact C] (hx : Killed d X) (hy : ℓ.Flat d Y) (U : Sb X) :
    ℓ.sb (U.tensor (⊤ : Sb Y)) = ℓ.sb U * ℓ.profile Y 0 := by
  obtain ⟨e,p⟩ := tRight_rightExact Y U.short.exact U.short.epic
  have k := ℓ.rk_add e
  rw [ℓ.rk_epic p] at k
  change _ + ℓ (U.quot ⊗ₒ Y) = ℓ (X ⊗ₒ Y) at k
  rw [h.len_flat (hx.quot _) hy,h.len_flat hx hy,← ℓ.sb_add_quot U,add_mul] at k
  rw [Sb.tensor_top]
  exact add_right_cancel k

end Length.ProfileLaw

/-- A separating family of evaluations (with profile law). -/
structure Depths.Separating {I : Type*} (ℓ : I → Length C ℝ) : Prop where
  nonempty : Nonempty I
  sep {X : C} {S T : Sb X} : S ≤ T → (∀ i, (ℓ i).sb S = (ℓ i).sb T) → S = T
  law (i : I) : (ℓ i).ProfileLaw

namespace Depths.Separating

variable [TensorRightExact C] {I : Type*} {ℓ : I → Length C ℝ}
  [∀ i, (ℓ i).DepthBounded] (h : Separating ℓ)
variable {d : ℝ} {X Y : C}
include h

theorem tensor_K (hx : Killed d X) (hy : ∀ i, (ℓ i).Flat d Y) {t : ℝ} (ht : 0 ≤ t) :
    (K t X).tensor (⊤ : Sb Y) = K t (X ⊗ₒ Y) := by
  apply h.sep
  · obtain ⟨i⟩ := h.nonempty
    rw [Sb.tensor_top]
    exact ((h.law i).kill (killed_K t X)).range_le _
  · intro i
    rw [(h.law i).cyl hx (hy i), (ℓ i).sb_K,(ℓ i).sb_K,(h.law i).h_flat hx (hy i) ht]


theorem tensor_D (hx : Killed d X) (hy : ∀ i, (ℓ i).Flat d Y) {t : ℝ} (ht : 0 ≤ t) :
    (D t X).tensor (⊤ : Sb Y) = D t (X ⊗ₒ Y) := by
  symm
  apply h.sep
  · obtain ⟨i⟩ := h.nonempty
    rw [Sb.tensor_top,(tRight_rightExact _).sub_eq_ker_proj]
    exact ((h.law i).kill (killed_T t X)).le_ker _
  · intro i
    have e := (ℓ i).sb_D_add_h (X ⊗ₒ Y) t
    rw [(h.law i).h_flat hx (hy i) ht,(h.law i).len_flat hx (hy i),
        ← (ℓ i).sb_D_add_h X t,add_mul] at e
    rw [add_right_cancel e,(h.law i).cyl hx (hy i)]

/-- Object underlying the cylinder is the tensor. -/
theorem iso_tensor (hx : Killed d X) (hy : ∀ i, (ℓ i).Flat d Y) (U : Sb X) :
    Nonempty (IsoA (U.obj ⊗ₒ Y) (U.tensor (⊤ : Sb Y)).obj) := by
  rw [Sb.tensor_top]
  let f := U.incl ▷ₐ Y
  have e : (⊥ : Sb (U.obj ⊗ₒ Y)) = f.factor.ker := by
    refine h.sep bot_le (fun i => ?_)
    rw [Length.sb_bot]
    have k := (ℓ i).ker_add_rk f.factor
    rw [(ℓ i).rk_epic f.factor_epic] at k
    apply add_right_cancel
    refine ((zero_add _).trans ?_).trans k.symm
    rw [(h.law i).len_flat (hx.sub U) (hy i), ← Length.sb]
    have c := (h.law i).cyl hx (hy i) U
    rw [Sb.tensor_top] at c
    exact c
  exact ⟨((Mor.monic_iff_ker.mpr e.symm).isIso f.factor_epic).iso⟩

end Depths.Separating
end OAI.NumberTheory.Langlands
