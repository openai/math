module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Sail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

/-!
# Local norm control
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof

open Common
open Nat (Primes)

open NumberField
variable [Palette] (w : FPlace gField) {a b : Gauss ℤ}

def land := (algebraMap gField w.Completion).comp gVal

theorem land_le (a) : ‖land w a‖ ≤ 1 := w.abs_le_one (gOrder a)

theorem land_lt : ‖land w a‖ < 1 ↔ gOrder a ∈ w.asIdeal :=
  w.abs_lt_one_iff_mem (gOrder a)

theorem land_diff {D : ℕ} (he : gCast (ZMod D) b = gCast _ a) :
    ‖land w b - land w a‖ ≤ ‖(D : w.Completion)‖ := by
  obtain ⟨c,hc⟩ : (D:Gauss ℤ) ∣ b-a := (gCast_mod_eq_zero _).mp (by rw [map_sub,he,sub_self])
  rw [← map_sub,hc,map_mul,map_natCast,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (land_le ..)

theorem cast_lt {D : ℕ} : ‖(D : w.Completion)‖ < 1 ↔ w.p.val ∣ D := by
  rw [← map_natCast (land w),land_lt,map_natCast,w.natCast_mem]

theorem cast_eq {D : ℕ} (h : ¬ w.p.val ∣ D) : ‖(D : w.Completion)‖ = 1 := by
  refine le_antisymm ?_ (not_lt.mp ((cast_lt w).not.mpr h))
  rw [← map_natCast (land w)]
  exact land_le ..

theorem land_one (h : ¬ w.p.val ∣ gNorm a) : ‖land w a‖ = 1 := by
  apply le_antisymm (land_le ..)
  calc
    1 = ‖(gNorm a : w.Completion)‖ := (cast_eq w h).symm
    _ ≤ _ := by
      rw [← map_natCast (land w),gNorm_in,map_mul,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (land_le ..)

variable {w} {π : Gauss ℤ}


theorem moor (h : Sailing w π) :
    ‖land w π‖ ^ w.localDegree = (w.q : ℝ)⁻¹ := by
  have hn : gOrder π ≠ 0 := fun e => w.toPrime.ne_bot
    (h.span.symm.trans (Ideal.span_singleton_eq_bot.mpr e))
  refine (w.norm_pow_localDegree (algebraMap _ _ (gOrder π))).trans ?_
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding_int,
    w.toPrime.intValuation_singleton hn h.span.symm,w.q_eq]
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change ((↑(Ideal.absNorm w.asIdeal) ^ (-1:ℤ) : NNReal) : ℝ) = _
  simp

theorem away (h : Sailing w π) {v} (hv : v ≠ w) : ‖land v π‖ = 1 := by
  apply le_antisymm (land_le ..)
  by_contra! hd
  rw [land_lt, ← Ideal.span_singleton_le_iff_mem,h.span] at hd
  exact hv.symm (FPlace.asIdeal_injective
    (w.toPrime.isMaximal.eq_of_le v.toPrime.isMaximal.ne_top hd))

theorem land_unit {ε : Gauss ℤ} (he : gNorm ε = 1) :
    ‖land w ε‖ = 1 := land_one w (by rw [he]; exact w.p.prop.not_dvd_one)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof
