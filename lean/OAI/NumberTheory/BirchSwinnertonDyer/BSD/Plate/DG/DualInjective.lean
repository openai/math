module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.PIDDual
public import Mathlib.Algebra.Module.Injective

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG

/-! Evaluation is bijective with injective target. -/

variable {A B : DG} {K : Type} [CommRing K]
variable (M : Type) [AddCommGroup M] [Module K M] [Module.Injective K M]
variable [Module K A] [A.Linear K] [Module K B] [B.Linear K]

theorem Hom.dual_surjective {i} (f : A.Hom B i) (hf : f.Linear K)
    (hi : Function.Injective f) :
    Function.Surjective (f.dualMapOver M hf) := by
  intro φ
  induction φ using DG.induction with
  | deg j φ h =>
    obtain ⟨g,e⟩ := Module.Injective.out hf.map hi φ.val
    refine ⟨dualOver.cut (j-i) g, dualOver.ext fun x => ?_⟩
    rw [dualMapOver_apply,dualOver.cut_apply,part_apply,show -(j-i)-i = -j by omega]
    exact (e _).trans (h.dual_part x)
  | add _ _ h k =>
    obtain ⟨φ,rfl⟩ := h
    obtain ⟨ψ,rfl⟩ := k
    exact ⟨φ+ψ,map_add ..⟩

variable (A K)

theorem bijective_evalH_of_injective : Function.Bijective (A.evalH K M) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro φ hφ
    obtain ⟨φ,h,rfl⟩ := (A.dualOver K M).exists_cl φ
    obtain ⟨ψ,e⟩ := A.toBd.dual_exists_desc (A.toBd_linear K)
      A.surjective_toBd φ fun x hx => by
        rw [← evalH_cl φ h x (congrArg Subtype.val hx), hφ]
        rfl
    obtain ⟨u,rfl⟩ := A.boundaries.ι.dual_surjective M
      (A.boundaries.ι_linear K) (fun _ _ => Subtype.ext) ψ
    exact (cl_eq_zero _).mpr ⟨u,dualOver.ext e⟩
  · intro ψ
    obtain ⟨φ,e⟩ := A.cycles.ι.dual_surjective M
      (A.cycles.ι_linear K) (fun _ _ => Subtype.ext)
      (A.classMap.dualMapOver M (A.classMap_linear K) ψ)
    have h x hx : φ x = ψ (A.cl x hx) := DFunLike.congr_fun e ⟨x,hx⟩
    have cyc : (A.dualOver K M).Cycle φ := (dualOver.cycle_iff _).mpr
      (fun x => by rw [h _ (cycle_d ..),cl_d,map_zero])
    refine ⟨(A.dualOver K M).cl φ cyc, dualOver.ext fun x => ?_⟩
    obtain ⟨x,hx,rfl⟩ := A.exists_cl x
    rw [evalH_cl,h x hx]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG
