module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcAsymptoticJet

/-!
# Composition of asymptotic jets
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.HasJet

set_option autoImplicit false

open Filter Topology
variable {E F R ι κ : Type} {K : Scale}
  [NormedField R] [NormedAlgebra ℝ R]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ] [Fintype κ]

variable {x : ℋ E} {f : ℋ (E → F)} {g : ℋ (F → R)} {a : K.J κ R} {b : κ → K.J ι R}

/-- Composition assuming jets on the coordinate derivatives of the inner map;
the inner value itself needn't be moderate. -/
theorem comp_pd (hg : K.HasJet (f x) g a) (hf : UCAt ⊤ f x)
    (hb : ∀ i j, K.HasJet x (fun y => algebraMap ℝ R (Axes.coord j (StableAttractors.pd i f y))) ((b j).diff i)) :
    K.HasJet x (fun y => g (f y)) (Jet.subst b a) := by
  refine of_models (hg.uc.comp hf) fun w => ?_
  induction w using (measure List.length).wf.induction generalizing g a with
  | h w ih =>
    cases w using List.reverseRecOn with
    | nil => exact hg.models []
    | append_singleton w i =>
      refine ModelsAsc.congr ?_ (((hg.uc _ le_top).and (hf _ le_top)).mono fun h =>
        pds_comp_snoc w i h.1 h.2)
      rw [Jet.coeff_snoc, Jet.diff_subst, Jet.coeff_sum]
      refine ModelsAsc.sum _ fun j _ => ?_
      rw [Jet.coeff_mul]
      refine ModelsAsc.list _ fun p hp => ?_
      have lt : p.2.length < (w ++ [i]).length := by
        rw [List.length_append, List.length_singleton, ← (splits_perm hp).length_eq,
          List.length_append]
        omega
      refine (((hb i j).models p.1).mul (ih _ lt (hg.pd j))).congr ?_
      evt [hf (p.1.length + 1) le_top] with hf
      let L := (Algebra.linearMap ℝ R).toContinuousLinearMap.comp (Axes.coord (E := F) j)
      rw [pds_snoc, Algebra.smul_def]
      exact congrArg (· * _) (pds_clm L p.1 (hf.pd i (by simp))).symm

theorem comp (hg : K.HasJet (f x) g a) (hf : UCAt ⊤ f x)
    (hb : ∀ j, K.HasJet x (fun y => algebraMap ℝ R (Axes.coord j (f y - f x))) (b j)) :
    K.HasJet x (fun y => g (f y)) (Jet.subst b a) := by
  refine hg.comp_pd hf fun i j => ((hb j).pd i).congr ?_
  evt [hf 1 le_top] with hf
  filter_upwards [hf.ev_nat] with y hf
  have h := pd_clm i ((Algebra.linearMap ℝ R).toContinuousLinearMap.comp (Axes.coord j))
    ((hf.diff (by simp)).sub_const (f x))
  refine Eq.symm (h.trans ?_)
  simp only [StableAttractors.pd, fderiv_sub_const]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.HasJet
