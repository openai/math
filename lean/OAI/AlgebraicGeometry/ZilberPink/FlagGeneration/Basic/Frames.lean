module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Dual
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution

/-!
# Flag arithmetic via frames

Includes adaptation/modification of FormalFlags.FinalCut's private tensor
frame lemmas (to avoid a large import);
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags Matrix
open scoped Kronecker
variable {R S : Type} [CommRing R] [CommRing S]
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {K : Type} [Field K]
open PeriodBounds.FlagInterpolation

lemma jump_framed (a : ℤ) :
    (ModuleFlag.jump a : ModuleFlag R I) = framed 1 (fun _ => a) := by
  ext i v
  rw [ModuleFlag.mem_jump, mem_framed]
  simp only [one_mulVec, exists_eq_right]
  exact ⟨fun h r e => congr_fun (h e) r, fun h e => funext fun r => h r e⟩

lemma plus_framed (g : GL I R) (h : GL J R) (p : I → ℤ) (q : J → ℤ) :
    (framed g.val p).plus (framed h.val q) =
      framed (glSum (g,h)).val (Sum.elim p q) := by
  ext i v
  simp only [ModuleFlag.mem_plus, mem_framed_iff, glSum_inv_val]
  simp [fromBlocks_mulVec, Sum.forall]

lemma dual_std (p : I → ℤ) :
    dualF (std (R := K) p) = std (-p) := by
  ext i v
  rw [dualF, mem_dotPerp]
  constructor
  · intro h r hr
    change -p r < i at hr
    simpa using h _ ((single_std (i := r)).mpr (by omega))
  · intro h w hw
    unfold dotProduct
    refine Finset.sum_eq_zero (fun r _ => ?_)
    by_cases e : p r < 1 - i
    · exact mul_eq_zero_of_right _ (hw r e)
    · exact mul_eq_zero_of_left (h r (show -p r < i by omega)) _

lemma dual_framed (g : GL I K) (p : I → ℤ) :
    dualF (framed g.val p) = framed (glDual g).val (-p) := by
  funext i
  change dotPerp (((std p) (1-i)).map _) = ((std (-p)) i).map _
  rw [← glSub_eq_map, ← glSub_eq_map, dotPerp_glSub, ← dual_std]
  rfl

section

variable {m n : Type} [Fintype m] [Fintype n]

variable {k : Type} [Field k] (p : m → ℤ) (q : n → ℤ)

-- Adapted from OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLift.Frames stdF_tensor;
-- also OAI.NumberTheory.Transcendence.IteratedPeriods.J.Adapt tens_mem_W.
lemma tensor_std :
    ModuleFlag.tensor (std (R := k) p) (std q) = std (fun i => p i.1 + q i.2) := by
  classical
  funext r
  apply le_antisymm
  · refine convSub_le fun a b e => Submodule.map₂_le.mpr fun x hx y hy i hi => ?_
    change x i.1 * y i.2 = 0
    change p i.1 + q i.2 < r at hi
    by_cases h : p i.1 < a
    · rw [hx _ h, zero_mul]
    · rw [hy _ (show q i.2 < b by omega), mul_zero]
  · intro v hv
    rw [← Finset.univ_sum_single v]
    apply Submodule.sum_mem
    rintro ⟨i,j⟩ _
    by_cases h : p i + q j < r
    · rw [hv _ h, Pi.single_zero]
      apply Submodule.zero_mem
    have t := apply_mem_convSub vecTensor
      ((single_std (R := k) (d := p) (i := i)).mpr le_rfl)
      ((single_std (d := q) (p := r - p i) (i := j)).mpr (by omega))
    rw [vecTensor_single_single, one_mul, add_sub_cancel] at t
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using!
      Submodule.smul_mem _ (v (i,j)) t

lemma tensor_frame (M : Matrix m m k) (N : Matrix n n k) :
    (framed M p).tensor (framed N q) =
      framed (M ⊗ₖ N) (fun i => p i.1 + q i.2) := by
  have t := ModuleFlag.map_tensor (std p) (std q) M N
  rw [tensor_std] at t
  exact t.symm

end

lemma tensor_framed (g : GL I K) (h : GL J K) (p : I → ℤ) (q : J → ℤ) :
    (framed g.val p).tensor (framed h.val q) =
      framed (glTens (g,h)).val (fun r => p r.1 + q r.2) :=
  tensor_frame ..

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
