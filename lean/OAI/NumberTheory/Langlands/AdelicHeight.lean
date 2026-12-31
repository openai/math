module

public import OAI.NumberTheory.Langlands.HeightDefs
public import OAI.NumberTheory.Langlands.MGL.Split
public import OAI.NumberTheory.Langlands.PlaceProd
public import OAI.NumberTheory.Langlands.BlockSize
import OAI.NumberTheory.Langlands.MGL.Topology
import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.NumberTheory.Langlands.AdelicIwasawa

/-!
# GL height estimates
-/

public section

namespace OAI.NumberTheory.Langlands

open Filter Topology

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

namespace MGL

variable (g h : MGL n (Adele F))

lemma placeProd_height : PlaceProd (fun v => groupSize (eval v g)) (height g) :=
  ⟨fun _ => (groupSize_pos _).le,
    (eventually_maxK g).mono fun _ => groupSize_of_mem_maxK, rfl⟩

@[fun_prop]
lemma continuous_height : Continuous (height (n := n) (F := F)) := by
  refine PlaceProd.continuous placeProd_height (fun _ => ?_) (fun g => ?_)
  · fun_prop
  · exact (eventually_maxK_prod tendsto_id).mono fun _ => groupSize_of_mem_maxK

lemma groupSize_pow_le_height (v : Place F) :
    groupSize (eval v g) ^ absDegree v.Comp ≤ height g :=
  (placeProd_height g).le_all (fun _ => one_le_groupSize _) v

lemma groupSize_le_height (v : Place F) : groupSize (eval v g) ≤ height g :=
  (le_self_pow₀ (one_le_groupSize _) (absDegree_pos _).ne').trans
    (groupSize_pow_le_height g v)

lemma height_mul_le : height (g * h) ≤ height g * height h := by
  refine (placeProd_height _).le ((placeProd_height g).mul (placeProd_height h)) fun v => ?_
  rw [map_mul]
  exact groupSize_mul_le ..

lemma height_mul_of_mem_adelK {h : MGL n (Adele F)} (hh : h ∈ adelK n F) :
    height (g * h) = height g := by
  have hh' := height_of_mem_adelK hh
  apply le_antisymm
  · simpa [hh'] using height_mul_le g h
  · simpa [hh'] using height_mul_le (g * h) h⁻¹

lemma height_mul_of_mem_adelK_left {h : MGL n (Adele F)} (hh : h ∈ adelK n F) :
    height (h * g) = height g := by
  rw [← height_inv, mul_inv_rev, height_mul_of_mem_adelK _ ((adelK n F).inv_mem hh),
    height_inv]

lemma height_eq_one_iff : height g = 1 ↔ g ∈ adelK n F :=
  ⟨fun hh => mem_adelK.mpr fun v => (groupSize_eq_one_iff _).mp
    (((groupSize_le_height g v).trans hh.le).antisymm (one_le_groupSize _)),
   height_of_mem_adelK⟩

@[simp] lemma height_transpose : height (transpose g) = height g := by
  simp [height, eval_transpose]

@[simp] lemma height_contragredient : height (contragredient g) = height g :=
  (height_transpose g⁻¹).trans (height_inv g)

lemma height_single (v : Place F) (x : MGL n v.Comp) :
    height (single v x) = groupSize x ^ absDegree v.Comp := by
  rw [(placeProd_height _).eq_prod (s := {v}), Finset.prod_singleton]
  · simp
  · intro w hw
    rw [eval_single_of_ne (by simpa using hw), groupSize_one]

lemma placeProd_detNorm : PlaceProd (fun v => ‖(eval v g).val.det‖) (detNorm g) := by
  refine ⟨fun v => norm_nonneg _, (eventually_maxK g).mono fun _ => norm_det_of_mem_maxK, ?_⟩
  rw [detNorm_eq_finprod]
  simp only [detNorm_eq_modulus, coe_modulus]

lemma detNorm_le_height_pow : detNorm g ≤ height g ^ n :=
  (placeProd_detNorm g).le ((placeProd_height g).pow n) fun _ =>
    (det_le_opSize _).trans (pow_le_pow_left₀ (opSize_nonneg _) (opSize_le_groupSize _) _)

lemma qheight_mul_le : qheight (g * h) ≤ qheight g * height h := by
  rw [← div_le_iff₀ (height_pos h)]
  refine le_ciInf fun γ => (div_le_iff₀ (height_pos h)).mpr ?_
  apply (qheight_le _ γ).trans
  rw [← mul_assoc]
  exact height_mul_le ..

@[fun_prop]
lemma continuous_qheight : Continuous (qheight (n := n) (F := F)) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have hu : Continuous fun x => qheight g * height (g⁻¹ * x) :=
    continuous_const.mul (by fun_prop)
  have hl : Continuous fun x => qheight g / height (x⁻¹ * g) :=
    continuous_const.div (by fun_prop) fun _ => (height_pos _).ne'
  have tu := hu.tendsto g
  have tl := hl.tendsto g
  simp only [inv_mul_cancel, height_one, mul_one, div_one] at tu tl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tl tu (fun x => ?_) (fun x => ?_)
  · exact (div_le_iff₀ (height_pos _)).mpr (by simpa using qheight_mul_le x (x⁻¹ * g))
  · simpa using qheight_mul_le g (g⁻¹ * x)

end MGL

namespace Blocks

open MGL

variable {ι : Type} [LinearOrder ι] [Fintype ι] (s : Blocks n ι)

lemma height_block_le (d : ∀ i, MGL (s.size i) (Adele F)) :
    height (s.block d) ≤ ∏ i, height (d i) := by
  refine (placeProd_height _).le (PlaceProd.prod _ (fun i => placeProd_height (d i))) ?_
  intro v
  rw [s.eval_block]
  exact s.groupSize_block_le_prod _

lemma height_proj_le (g : s.parabolic (Adele F)) (i : ι) :
    height (s.proj g i) ≤ height g.val := by
  refine (placeProd_height _).le (placeProd_height _) fun v => ?_
  rw [s.eval_proj]
  exact s.groupSize_proj_le _ i

lemma height_lowerProj_le (g : s.lower (Adele F)) (i : ι) :
    height (s.lowerProj g i) ≤ height g.val := by
  refine (placeProd_height _).le (placeProd_height _) fun v => ?_
  rw [s.eval_lowerProj]
  exact s.groupSize_lowerProj_le _ i

end Blocks
end OAI.NumberTheory.Langlands
