module

public import OAI.CategoryTheory.Langlands.GenRed.GenRedNested
public import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.TailTensorBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Tensor rectangles in nested PP
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands.GenRed

open NumberTheory.Langlands

open Filter Depths MeasureTheory
open scoped Ac Topology

universe u

variable {C : Ac.{u}} [Abel C] [Measured C]

private theorem sub_gap (F : AF C C) (hr : F.RightExact) {k : ℝ}
    (h : ∀ X : C, len C (F X) ≤ k * len C X)
    {Y : C} (S T : Sb Y) :
    gap (F.sub S) (F.sub T) ≤ k * gap S T := by
  rw [hr.sub_eq_ker_proj T]
  change gap (F.map S.incl).range _ ≤ _
  rw [gap_range_ker, ← AF.map_seq, Sb.gap_eq_rk]
  let f := S.incl ≫ₐ T.proj
  refine le_trans ?_ (h f.range.obj)
  change (len C).rk (F.map f) ≤ len C (F _)
  calc
    _ = (len C).rk (F.map f.factor ≫ₐ F.map f.range.incl) := by rw [← AF.map_seq,Mor.factor_incl]
    _ ≤ (len C).rk (F.map f.range.incl) := Length.rk_seq_le_right ..
    _ ≤ _ := Length.rk_le_src ..

variable [TauDepth C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {A B : FB C}

private theorem lipschitz (A : FB C) :
    ∃ k, ∀ (d : ℝ) (S : Sb (win d A)) {Y : C} (T T' : Sb Y),
      rdist (S.tensor T) (S.tensor T') ≤ k * rdist T T' := by
  obtain ⟨b,hb⟩ := isCompact_range (continuous_evlen (win 1 A)) |>.bddAbove
  refine ⟨max b 0, fun d S Y T T' => ?_⟩
  rw [Sb.tensor_eq_push_left,Sb.tensor_eq_push_left]
  refine (Mor.dist_push_le ..).trans ?_
  change rdist ((tLeft S.obj).sub T) ((tLeft S.obj).sub T') ≤ _
  rw [rdist,rdist,mul_add]
  suffices h : ∀ X : C, len C (S.obj ⊗ₒ X) ≤ max b 0 * len C X from
    add_le_add (sub_gap _ (TailTensor.rightExact _) h _ _) (sub_gap _ (TailTensor.rightExact _) h _ _)
  intro X
  obtain ⟨_,hx⟩ := LocalCore.torsion X
  rw [← killed_iff_tau] at hx
  have hy := hx.tensor_left S.obj
  rw [← integral_evlen, ← integral_evlen, ← integral_const_mul]
  refine integral_mono (integrable_evlen _) ((integrable_evlen _).const_mul _) fun e => ?_
  rw [← (evlen e).integral_profile_total hy, ← (evlen e).integral_profile_total hx,
    ← integral_const_mul]
  refine integral_mono ((evlen e).integrableOn_profile hy)
    (((evlen e).integrableOn_profile hx).integrable.const_mul _) fun t => ?_
  rw [profile_tensor]
  refine mul_le_mul_of_nonneg_right ?_ ((evlen e).profile_nonneg ..)
  refine ((evlen e).profile_monic S.incl_monic _).trans ?_
  rw [Length.profile_win]
  split
  · exact (hb (Set.mem_range_self e)).trans (le_max_left ..)
  · exact le_max_right ..

variable [GenericKit.{u}] [LengthComplete C]
variable {S : Sb (gen C A)} {T : Sb (gen C B)}
variable {s : ∀ d, Sb (win d A)} {t : ∀ d, Sb (win d B)}

theorem Mirrors.tensor (h : Mirrors S s) (k : Mirrors T t) :
    Mirrors (A := A ⊗ₒ B) (S.tensor (Y := gen C B) T) (fun d => (s d).tensor (t d)) := by
  obtain ⟨a,ha⟩ := lipschitz A
  obtain ⟨b,hb⟩ := lipschitz B
  have e : Tendsto (fun d =>
      (b * rdist (genRed d S) (s d) + a * rdist (genRed d T) (t d)) / d) atTop (𝓝 0) := by
    unfold Mirrors at h k
    simpa only [add_div,mul_div_assoc,mul_zero,add_zero] using (h.const_mul b).add (k.const_mul a)
  refine (mirrors _).perturb e fun d _ => ?_
  rw [genRed_tensor]
  refine (rdist_triangle _ ((s d).tensor (genRed d T)) _).trans (add_le_add ?_ (ha d (s d) _ _))
  have rd := Mor.dist_push_le (tBraid (win d B) (win d A)).hom
    ((genRed d T).tensor (genRed d S)) ((genRed d T).tensor (s d))
  rw [Sb.braid_push_tensor, Sb.braid_push_tensor] at rd
  exact rd.trans (hb d _ _ _)

end OAI.CategoryTheory.Langlands.GenRed
