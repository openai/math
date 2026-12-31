module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Linear operations on packed tensors

API for the packing maps used in the wave reduction and its linearization,
as well as the conversion between ten-component spacetime fields and geometric
tensors in `Mat 4`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
noncomputable section
section
namespace ER
@[expose] public section

variable {R S ι : Type*}

lemma unpack_injective : Function.Injective (unpack (R := R)) :=
  fun _ _ h => ext_ten fun i j => congrFun (congrFun h i) j

lemma unpack_zero [Zero R] : unpack (0 : Ten R) = 0 := rfl

lemma unpack_add [Add R] (f g : Ten R) : unpack (f + g) = unpack f + unpack g := rfl

lemma unpack_neg [Neg R] (f : Ten R) : unpack (-f) = - unpack f := rfl

lemma unpack_sub [Sub R] (f g : Ten R) : unpack (f - g) = unpack f - unpack g := rfl

lemma unpack_smul [SMul S R] (c : S) (f : Ten R) : unpack (c • f) = c • unpack f := rfl

lemma unpack_sum [AddCommMonoid R] (s : Finset ι) (f : ι → Ten R) :
    unpack (∑ i ∈ s, f i) = ∑ i ∈ s, unpack (f i) := by
  funext i j
  simp only [unpack, Finset.sum_apply]

/-- Unpack as a linear map. -/
def unpackLM (R : Type*) [Semiring R] : Ten R →ₗ[R] Four (Four R) where
  toFun := unpack
  map_add' := unpack_add
  map_smul' := unpack_smul

lemma unpackLM_apply [Semiring R] (f : Ten R) : unpackLM R f = unpack f := rfl

section
variable [CommRing R] [Algebra ℚ R]

lemma pack_surjective : Function.Surjective (pack (R := R)) :=
  fun f => ⟨unpack f, pack_unpack f⟩

lemma pack_add (f g : Four (Four R)) : pack (f + g) = pack f + pack g := by
  refine ext_ten fun i j => ?_
  simp only [unpack_add, unpack_pack, Pi.add_apply]
  rw [add_add_add_comm, mul_add]

lemma pack_smul [Semiring S] [Module S R] [SMulCommClass R S R] (c : S) (f : Four (Four R)) :
    pack (c • f) = c • pack f := by
  refine ext_ten fun i j => ?_
  simp only [unpack_smul, unpack_pack, Pi.smul_apply]
  rw [← smul_add]
  exact smul_comm (half : R) c _

/-- Pack (symmetric part) as a linear map. -/
def packLM (R : Type*) [CommRing R] [Algebra ℚ R] : Four (Four R) →ₗ[R] Ten R where
  toFun := pack
  map_add' := pack_add
  map_smul' := pack_smul

lemma packLM_apply (f : Four (Four R)) : packLM R f = pack f := rfl

lemma pack_zero : pack (0 : Four (Four R)) = 0 := map_zero (packLM R)

lemma pack_neg (f : Four (Four R)) : pack (-f) = - pack f := map_neg (packLM R) _

lemma pack_sub (f g : Four (Four R)) : pack (f - g) = pack f - pack g := map_sub (packLM R) _ _

lemma pack_sum (s : Finset ι) (f : ι → Four (Four R)) :
    pack (∑ i ∈ s, f i) = ∑ i ∈ s, pack (f i) := map_sum (packLM R) _ _
end

lemma unpack_symm (f : Ten ℝ) : Mat.Symm (unpack f) := unpack_swap f

lemma unpack_pack_mat (g : Mat 4) :
    unpack (pack g) = (half : ℝ) • (g + g.tp) := rfl

lemma pack_tp (g : Mat 4) : pack g.tp = pack g := by
  refine ext_ten fun i j => ?_
  rw [unpack_pack, unpack_pack, add_comm]
  rfl

lemma tensor_symm (f : TenF) (x : X 4) : (tensor f x).Symm := unpack_swap _

lemma tensor_zero : tensor 0 = 0 := rfl

lemma tensor_add (f g : TenF) : tensor (f + g) = tensor f + tensor g := rfl

lemma tensor_sub (f g : TenF) : tensor (f - g) = tensor f - tensor g := rfl

lemma tensor_neg (f : TenF) : tensor (-f) = - tensor f := rfl

lemma tensor_smul (c : ℝ) (f : TenF) : tensor (c • f) = c • tensor f := rfl

lemma tensor_injective : Function.Injective tensor :=
  fun _ _ h => funext fun x => unpack_injective (congrFun h x)

lemma continuous_unpack : Continuous (unpack (R := ℝ)) :=
  (unpackLM ℝ).continuous_of_finiteDimensional

lemma continuous_pack : Continuous (pack (R := ℝ)) :=
  (packLM ℝ).continuous_of_finiteDimensional

/-- Unpack as a continuous linear map. -/
def unpackCLM : Ten ℝ →L[ℝ] Mat 4 where
  toLinearMap := unpackLM ℝ
  cont := continuous_unpack

/-- Pack as a continuous linear map. -/
def packCLM : Mat 4 →L[ℝ] Ten ℝ where
  toLinearMap := packLM ℝ
  cont := continuous_pack

lemma unpackCLM_apply (f : Ten ℝ) : unpackCLM f = unpack f := rfl

lemma packCLM_apply (g : Mat 4) : packCLM g = pack g := rfl

end
end ER
end

public section

open ER

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞} {x : E} {f : E → Ten ℝ} {g : E → Mat 4}

lemma CAt.pack (h : CAt k g x) : CAt k (fun x => pack (g x)) x :=
  h.clm packCLM

lemma CAt.unpack (h : CAt k f x) : CAt k (fun x => unpack (f x)) x :=
  h.clm unpackCLM

lemma CAt.tensor {f : TenF} {x : X 4} (h : CAt k f x) : CAt k (tensor f) x :=
  h.unpack

namespace ER

lemma cAt_unpack_iff : CAt k (fun x => unpack (f x)) x ↔ CAt k f x :=
  ⟨fun h => by simpa only [pack_unpack] using h.pack, CAt.unpack⟩

lemma cAt_tensor_iff {f : TenF} {x : X 4} : CAt k (tensor f) x ↔ CAt k f x :=
  cAt_unpack_iff

lemma diff_pack (h : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun x => pack (g x)) x :=
  packCLM.differentiableAt.comp x h

lemma pd_pack [Axes E ι] (i : ι) (h : DifferentiableAt ℝ g x) :
    pd i (fun x => pack (g x)) x = pack (pd i g x) :=
  pd_clm i packCLM h

lemma diff_unpack_iff :
    DifferentiableAt ℝ (fun x => unpack (f x)) x ↔ DifferentiableAt ℝ f x :=
  ⟨fun h => by simpa only [pack_unpack] using diff_pack h,
    unpackCLM.differentiableAt.comp x⟩

lemma pd_unpack [Axes E ι] (i : ι) (f : E → Ten ℝ) (x : E) :
    pd i (fun x => unpack (f x)) x = unpack (pd i f x) := by
  by_cases h : DifferentiableAt ℝ f x
  · exact pd_clm i unpackCLM h
  · rw [pd, pd, fderiv_zero_of_not_differentiableAt (diff_unpack_iff.not.mpr h),
      fderiv_zero_of_not_differentiableAt h]
    rfl

lemma pd_tensor (i : Fin 4) (f : TenF) : pd i (tensor f) = tensor (pd i f) :=
  funext (pd_unpack i f)

lemma pds_tensor (w : List (Fin 4)) (f : TenF) : pds w (tensor f) = tensor (pds w f) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [pds_cons, pds_cons, ih, pd_tensor]

lemma norm_unpack {R : Type*} [SeminormedAddCommGroup R] (f : Ten R) :
    ‖unpack f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      norm_le_pi_norm f s(i, j)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
      Sym2.inductionOn a fun i j =>
        (norm_le_pi_norm (unpack f i) j).trans (norm_le_pi_norm (unpack f) i)

end ER

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
