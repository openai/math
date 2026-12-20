module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Target
import OAI.NumberTheory.HeckeWeil.Money

/-! # Parameter bounds for a play -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open Real

variable {E : Curve} {g : ℕ}

namespace Stage.Basic
variable {s : Stage E g} (h : s.Basic)
include h

lemma dBox : s.deg ∈ Set.Icc 1 (s.n : ℝ) :=
  ⟨s.color.one_le_degree, h.deg_le⟩

set_option linter.unusedSectionVars false in -- field notation
lemma dp : 0 < s.deg := s.color.degree_pos

lemma Wp : 0 < s.W := zero_lt_one.trans_le h.Wbox.1

lemma Rp : 0 < s.R := zero_lt_one.trans_le h.Rbox.1

lemma WBox : s.W ∈ Set.Icc 1 (s.n : ℝ) := by
  money only [h.Wbox, h.pos]

lemma np : 0 < (s.n : ℝ) := by exact_mod_cast h.pos

lemma np' : 1 ≤ (s.n : ℝ) := by exact_mod_cast h.pos

lemma k_hi : (s.k : ℝ) ≤ (s.n : ℝ)^2 := by
  unfold Stage.k torStage
  money only [h.g_le, h.huge]

set_option linter.unusedSectionVars false in -- field notation
lemma Np : 0 < N s.n := N_pos _

set_option linter.unusedSectionVars false in -- field notation
lemma Tp : 0 < T g s.n := T_pos _ _

end Stage.Basic

namespace Play.Ready
variable {s : Play E g} (h : s.Ready)
include h

lemma rad : s.radius ∈ Set.Icc ((N s.n ^ 2)⁻¹) (N s.n ^ (-1.999 : ℝ)) :=
  h.ell_bounds h.WBox h.dBox

lemma radp : 0 < s.radius := ell_pos h.pos _ h.Wp h.dp

lemma vp (i : Axis g) : 0 < v s.n s.j i := v_pos h.pos _ i

lemma mp : 0 < s.m := mass_pos h.pos _

lemma σp : 0 < s.σ := sd_pos h.pos _

lemma Λp : 0 < s.Λ := lam_pos h.pos _

lemma Λ_hi : s.Λ ≤ T g s.n ^ 2 := by
  rw [Play.Λ, lam_eq h.pos]
  money only [h.sd_hi, h.T_lo, h.N_lo, h.g_le, h.huge]

lemma qp : 0 < s.q := div_pos (OAI.NumberTheory.HeckeWeil.M.Gauss.dens_pos _) h.Tp

lemma q_hi : s.q ≤ (T g s.n ^ 20)⁻¹ := by
  rw [Play.q, q0, OAI.NumberTheory.HeckeWeil.M.Gauss.dens_eq]
  money only [h.T_huge]

lemma Kp (i : Axis g) : 0 < K s.n s.j i := K_pos h.pos _ _

lemma v_succ_lo (i : Fin g) : (N s.n)⁻¹ ≤ v s.n s.j i.succ := by
  rw [v_succ]
  money only [h.Np, h.np', h.scale_lo (s.j i.succ)]

/-! Input lemmas for `pmoney`. -/

lemma nInput : exp 1e100 ≤ s.n ∧ (g : ℝ) ≤ log s.n :=
  ⟨h.huge, h.g_le⟩

lemma NInput : exp s.n ≤ N s.n := h.N_lo

lemma TInput :
    T g s.n ∈ Set.Icc (N s.n ^ 100) (exp ((s.n : ℝ) ^ (1.01 : ℝ))) :=
  ⟨h.T_lo, h.T_hi⟩

lemma wInput : s.W ∈ Set.Icc 1 (√↑s.n) := h.Wbox
lemma rInput : s.R ∈ Set.Icc 1 (s.n : ℝ) := h.Rbox
lemma cInput : |s.C| ≤ s.n := h.cost
lemma dInput : s.deg ∈ Set.Icc 1 (s.n : ℝ) := h.dBox
lemma kInput : (s.k : ℝ) ≤ (s.n : ℝ)^2 := h.k_hi

lemma mInput : s.m ∈ Set.Icc (T g s.n ^ (-0.1 : ℝ)) 1 := ⟨h.mass_lo, h.mass_hi⟩
lemma σInput : s.σ ∈ Set.Icc (T g s.n ^ (-0.1 : ℝ)) 1 := ⟨h.sd_lo, h.sd_hi⟩
lemma ΛInput : s.Λ ∈ Set.Icc (T g s.n ^ (0.9 : ℝ)) (T g s.n ^ 2) := ⟨h.lam_lo, h.Λ_hi⟩
lemma qInput : s.q ∈ Set.Ioc 0 ((T g s.n ^ 20)⁻¹) := ⟨h.qp, h.q_hi⟩

lemma gridsInput : (grids g s.n : ℝ) ∈ Set.Icc 1 (T g s.n ^ 3) :=
  ⟨by exact_mod_cast grids_pos g h.pos, h.grids_hi⟩

lemma vInput (i : Axis g) :
    v s.n s.j i ∈ Set.Icc ((N s.n ^ 4)⁻¹) (N s.n ^ (-0.999 : ℝ)) :=
  ⟨h.v_lo _, h.v_hi _⟩

lemma vsInput (i : Fin g) :
    v s.n s.j i.succ ∈ Set.Icc ((N s.n)⁻¹) (N s.n ^ (-0.999 : ℝ)) :=
  ⟨h.v_succ_lo _, h.v_hi _⟩

lemma KInput (i : Axis g) :
    K s.n s.j i ∈ Set.Icc (T g s.n ^ 2) (T g s.n ^ 3) :=
  ⟨h.K_lo i, h.K_hi i⟩

lemma cntInput (i : Axis g) : (cnt g s.n i : ℝ) ∈ Set.Icc 1 (T g s.n ^ 3) :=
  ⟨by exact_mod_cast cnt_pos g s.n i, h.cnt_hi i⟩

end Play.Ready
end OAI.NumberTheory.BSD.RADCOM.Find
