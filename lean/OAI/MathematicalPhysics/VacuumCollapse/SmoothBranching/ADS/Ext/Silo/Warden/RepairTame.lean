module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.RepairTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps

/-!
# Raw tameness of the quiet repair

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

noncomputable section

open ZoomCalc

open Ultra T.Glide
open scoped Matrix.Norms.Elementwise ContDiff

private def cut (t : ℝ) := Real.smoothTransition (repairArg t)

private lemma cut_zero {t : ℝ} (ht : 0.8 ≤ |t|) : cut t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have b := pow_le_pow_left₀ (by norm_num) ht 2
  rw [sq_abs] at b
  unfold repairArg
  linarith

variable [Zoom]

private lemma tame_cut : TameZ (fun [_] => cut) (Set.univ : Set K) := by
  have k : HasCompactSupport cut :=
    .of_support_subset_isCompact (isCompact_Icc (a := -(0.8 : ℝ)) (b := 0.8)) fun _ hx =>
      abs_le.mp (lt_of_not_ge fun h => hx (cut_zero h)).le
  intro _ _ x _ n
  have s : ContDiff ℝ n cut :=
    Real.smoothTransition.contDiff.comp (by unfold repairArg; fun_prop)
  obtain ⟨C, b⟩ := (k.iteratedFDeriv n).exists_bound_of_continuous
    (s.continuous_iteratedFDeriv le_rfl)
  exact ⟨.of_forall s.contDiffAt, (Reads.real C).moderate.of_bound
    (wide.of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall (b x))))⟩

public theorem tame_repair {a : Ann K} {w} (h : a.toSpine.Regular w)
    {A : Hy (Ann ℝ)} (l : a.Link A) (p : TameZ A.pitch a.tube) (g : TameZ A.gCart a.tube)
    {V : Hy (Cloth ℝ)} (v : TameZ V (Set.univ : Set K4)) :
    TameZ (repair A V) (Set.univ : Set K4) := by
  let d (x) := (a.pitch x - a.p₀) / a.quiet
  have m : Models d (fun x => (A.pitch x - A.p₀) / A.quiet) :=
    fun _ hx _ hy => ((l.pitch hx hy).sub l.p₀).div l.quiet h.quiet.pos.ne'
  intro x _
  by_cases hx : x ∈ a.tube
  · have t : TameZ (fun y => (A.pitch y - A.p₀) / A.quiet) a.tube := by
      simp only [div_eq_mul_inv]
      exact (p.sub (.const l.p₀.moderate_norm)).smul (.const (l.quiet.inv h.quiet.pos.ne').moderate_norm)
    have u := v.mono (Set.subset_univ a.tube)
    exact u.add ((tame_cut.comp t (m.mono (Set.subset_univ _))
      (fun _ _ => Set.mem_univ _)).smul (g.sub u)) hx
  have k : 1 ≤ |d x| := by
    rw [show d x = _ / a.quiet from rfl, abs_div, abs_of_pos h.quiet.pos,
      le_div_iff₀ h.quiet.pos, one_mul]
    exact le_of_not_gt (fun e => hx (h.near_wide (h.quiet_near e)))
  refine ((v.mono (Set.subset_univ {x})).congr ?_) (Set.mem_singleton x)
  rintro _ rfl y hy
  have lt : K.real 0.8 < 1 := by
    rw [show (0.8 : ℝ) = 4 / 5 by norm_num, map_div₀, map_ofNat, map_ofNat]; norm_num
  refine ((Reads.real 0.8).ev_lt (m (Set.mem_univ _) hy).abs (lt.trans_le k)).mono ?_
  intro _ b
  change V y + cut _ • _ = _
  rw [cut_zero b.le, zero_smul, add_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
