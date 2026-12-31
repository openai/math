module

public import OAI.NumberTheory.Langlands.AG.Exp
public import OAI.NumberTheory.Langlands.AG.StampChargeAPI.StampCharge
public import OAI.NumberTheory.Langlands.AG.ChowBuild.CAssembly
public import OAI.NumberTheory.Langlands.AG.EulerOn

import OAI.NumberTheory.Langlands.AG.DualGrassMass
import OAI.NumberTheory.Langlands.AG.QC.TensorIso
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.QC.QCLocus

import OAI.NumberTheory.Langlands.AG.EQC.Preadditive

/-!
# Line-charge formula
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace ChowBuild

open Space PowerSeries locus

variable {k : Type} [Field k] {X : Space k}

lemma lift_line (L : QC.Line X) : ∃ M : ELine (GD.discrete X), M.val = L := by
  have e {A} {x y} {a : (GD.discrete X).arr A} (h : (GD.discrete X).Edge a x y) :
      x = y := h.1.symm.trans h.2
  let N : EQC (GD.discrete X) := {
    val := L.sheaf
    act := fun {A x _ _} h =>
      Eq.mp (congrArg (fun y => L.sheaf.obj x →ₗ[A] L.sheaf.obj y) (e h)) .id
    act_bij := by
      intro _ _ _ _ h
      cases e h
      exact Function.bijective_id
    act_act := by
      intro _ _ _ _ _ _ _ h i _ _ _
      cases e h
      cases e i
      rfl
    map_act := by
      intros _ _ _ _ _ _ _ _ _ h i _ _ _ _
      cases e h
      cases e i
      rfl
  }
  exact ⟨⟨N,L.isLine⟩,rfl⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k]
variable [CycleAPI k] [FlatAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
variable [ChargeAPI k] [EulerAPI k] [ChernAPI k] [StampChargeAPI k]

lemma vb_initial (L : QC.Line X) :
    (vb L.bund).part 0 = 1 ∧ (vb L.bund).part 1 = c1 L := by
  obtain ⟨M,hM⟩ := lift_line L
  let G := GD.discrete X
  let s : EStamp G := ⟨M, 0⟩
  have w : WK.forget (G := G) (WK.koszE s (Set.subset_univ _)) = 1 - WK.bundle L.bund := by
    rw [WK.koszE_univ,map_sub, WK.forget_LE]
    change WK.forget (WK.LE (ELine.one G)) - WK.bundle M.val.bund = _
    rw [hM,WK.forget_LE]
    rfl
  have h := (StampChargeAPI.leads s isClosed_univ (Set.subset_univ _)).post
    (proper isClosed_univ) (.id X) (Category.comp_id _)
  rw [w, charge_post (Carries.of_closed isClosed_univ) (Carries.id X) _ _ Set.Subset.rfl,
    eulerOn_top s.stamp.L.dual.isLine _ isClosed_univ (Set.subset_univ _)] at h
  have e (L : QC.Line X) : WK.enlarge Set.Subset.rfl (WK.bundle L.bund) = WK.bundle L.bund :=
    WK.enlarge_of _ _
  rw [map_sub,e, show WK.enlarge Set.Subset.rfl (1 : WK (Set.univ : Set X.Pt)) = 1 from
    e (QC.Line.one X),map_sub,charge_one] at h
  change (1 - vb L.bund).Leads 1 (c1 M.val.dual) at h
  rw [hM] at h
  constructor
  · have z := Op.part_add (.id X) (1 - vb L.bund) (vb L.bund) 0
    rw [h.lower 0 (by decide), sub_add_cancel,zero_add,
      (Op.HasDegree.one X).part_self (.id X)] at z
    exact z.symm
  · have z := Op.part_add (.id X) (1 - vb L.bund) (vb L.bund) 1
    rw [h.part, sub_add_cancel, (Op.HasDegree.one X).part_zero (.id X) (by decide)] at z
    exact add_left_cancel (z.symm.trans (c1_dual_add L).symm)

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable [ChargeScale k] [OpDetectAPI k] [ChowModelAPI k]
variable [ChargeRRAPI k] [GBasic k] [GPushAPI k] [CapBundleAPI k]

include p in
theorem lineChargeAPI : LineChargeAPI k where
  lineCharge_part {X} L n := by
    obtain ⟨z,h⟩ := vb_initial L
    have e := Newton.deriv_adams (Fact.out (p := p.Prime)).one_lt
      (adams_line p L) ((coeff_series _ _).trans z)
    have all (i : ℕ) : (i.factorial : ℚ) • (vb L.bund).part i = c1 L ^ i := by
      induction i with
      | zero => simpa using z
      | succ i ih =>
        have t := congrArg (coeff i) e
        rw [coeff_derivative,coeff_C_mul,coeff_series,coeff_series,coeff_series,
          Nat.cast_one,h] at t
        rw [Nat.factorial_succ,mul_comm,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
          mul_smul,Algebra.smul_def ((i : ℚ)+1), map_add,map_one,map_natCast,
          mul_comm _ ((vb _).part _), t, ← mul_smul_comm, ih, pow_succ']
    rw [← all, inv_smul_smul₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
    rfl
  rr_line {X} _ L := by
    refine (ChargeRRAPI.charge_rr (ClosedImm.of_isIso _)
      (Set.eq_univ_of_forall fun x => ⟨x,ptMap_id x⟩)
      (WK.bundle L.bund) (G.cl _ (QC.unit X)) _ ?_).symm
    rw [G.push_id (Set.subset_univ _), G.incl_id,
      CapBundleAPI.cap_bundle (M := QC.unit X) _ (QC.Line.one X).isLine.isBundle.isFinite.cohOn]
    exact (G.cl_iso _ (QC.tensorLid L.sheaf)).symm

end ChowBuild
end OAI.NumberTheory.Langlands.AG
