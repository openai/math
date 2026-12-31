module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.EOn
public import OAI.NumberTheory.Langlands.AG.StampChargeAPI.StampCharge
public import OAI.NumberTheory.Langlands.AG.KoszETensor
public import OAI.NumberTheory.Langlands.AG.ChowBuild.RFlat
public import OAI.NumberTheory.Langlands.AG.ChowBuild.QCheck
public import OAI.NumberTheory.Langlands.AG.RR

/-!
# Two final charge calibrations and orientation data
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

variable [ChowBM k] [Biv (Space k)]

section
variable [Orientation k] [FlatAPI k] [TotalChowAPI k]
variable [ChowCharge k] [ChargeAPI k] [KLeadAPI k]
variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
variable [CarrierAPI k] [FlatCyclesAPI k] [OpDetectAPI k]

lemma stampChargeAPI : StampChargeAPI k where
  leads s _ hu hs := by
    have hc := Carries.of_closed hu
    rw [WK.forget_koszE, WK.mul_comm _ Set.inter_subset_right, charge_scalar hc]
    have h : (vb s.L.val.bund).Leads 0 1 :=
      ⟨fun _ => OpDetectAPI.neg (Op.part_degree _ (.id _) _), vb_const s.L.val⟩
    have g := h.thenOp (kosz_leads _ s.stamp.sec hu (by rwa [s.zero_sec])) (.id _) hc.rep
    rw [← Op.unit_thenAs (eulerOn s.stamp.sec _) hc.rep]
    exact g

end

variable [ChowField k] [BMLibrary k]

omit [Biv (Space k)] in
lemma rrPushAPI : RRPushAPI k where
  rr_push := rr_fwd

lemma rrFlatAPI [Orientation k] [MatchFlat k] [TowerAPI k] [Refinement k]
    [QOps k] [GBasic k] [SoberAPI k] : RRFlatAPI k where
  filt_pull h := by
    obtain ⟨-,q⟩ := RFlat.qp_iff.mp (MatchFlat.flat.mp h)
    exact G.filt_pull q.flat q.dim
  rr_pull_part h z := by
    obtain ⟨-,q⟩ := RFlat.qp_iff.mp (MatchFlat.flat.mp h)
    rw [MatchFlat.op,q.rflat,qFlat_eval _ q.flat q.dim]

variable (k)

lemma orients [ChowCharge k] : ∃ _or : Orientation k, MatchFlat k ∧ MatchC k := by
  let : Orientation k := ⟨RFlat false,RFlat true,rflat,characteristic⟩
  refine ⟨inferInstance,⟨?_,?_,?_⟩,⟨?_⟩⟩ <;> intros <;> rfl

omit [Biv (Space k)] in
lemma properPE : ProperPE k where
  cancel h g := (ChowModelAPI.proper_good _).mpr ((uc_left h).mp g.uc)

end ChowBuild
end OAI.NumberTheory.Langlands.AG
