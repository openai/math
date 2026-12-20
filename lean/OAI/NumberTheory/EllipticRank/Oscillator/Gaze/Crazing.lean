module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Split
public import OAI.NumberTheory.RankCircuits.Ramp.SoftBoil

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable (E : EC.Env)

@[trop_unfold] abbrev rakuS := QS 795

/-- Comparing after rowwise tiny deformation. -/
theorem starling {x y : MVec} {δ : ℝˢ} (h : ∀ i, y i - x i ≤ δ)
    (F : Shape) (s : ℝˢ) (p : Packet E) (z : Marks E) :
    (1-δ)*markCost E (dil y * F) s p z ≤ markCost E (dil x * F) s p z := by
  simp only [markCost,massQuad,hm_mul,hmvec_mul,hvnorm_sq]
  generalize hmvec (hm F) _ = v
  have t := dil_mulVec x v; have u := dil_mulVec y v
  standardize with h t u
  rw [dotProduct,dotProduct,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [t,u]
  have rep (a : ℝ) :
      Real.exp (a/2) * v i * (Real.exp (a/2) * v i) = Real.exp a * (v i)^2 := by
    nth_rw 3 [show a = a/2+a/2 by ring]; rw [Real.exp_add]; ring
  push_cast
  rw [rep,rep,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  linarith [h i,Real.add_one_le_exp (x i - y i)]

theorem crazing (x : MVec) (F : Shape) (s : ℝˢ) :
    Relates rakuS (beacon E (dil (annotate x) * F) s) (beacon E (dil x * F) s) := by
  refine Relates.prod ?_ (Relates.refl _)
  refine relates_plain (by trop) (by trop [info_marks_mod E]) (markCost E _ _) (markCost E _ _)
    (by legal) (by legal) 1 (fun _ => ⟨_,(markCost_zero ..).le⟩) (fun _ => ⟨_,(markCost_zero ..).le⟩) ?_
  intro p z
  rw [show (1 : HPerm (Marks E)) z = z by standardize; rfl]
  intro M _ _
  have t := starling E (δ:=mesh) (x:=x) (y:=annotate x) (fun i => by rw [annotate_val]; trop)
    F s p z
  have u := starling E (δ:=mesh) (y:=x) (x:=annotate x) (fun i => by rw [annotate_val]; trop)
    F s p z
  rw [sub_mul,one_mul] at t u
  trop [markCost_nn E (dil x * F) s p z,markCost_nn E (dil (annotate x) * F) s p z]
