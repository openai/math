module

import OAI.NumberTheory.Langlands.LieInstance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Mechanic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Transpose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.LieTheory.Langlands.Ops

/-!
# A smooth focus giving concentrated braid target
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Profile _root_.MeasureTheory Set Function Filter KernelSource
open scoped NNReal ENNReal Ac Topology

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] {R : Arith} {P : PrimePlaces R}
  {L : ℝ} {t : Tape P L} {l : t.Label G}
  {m : PrimeMotion P G} {w : ℝ}

def Aperture (l : t.Label G) : Prop :=
  ∀ w, 0 < w → ∀ K ∈ 𝓝 (1,0), ∀ ε : ℝ, 0 < ε →
  ∃ A : Profile G, 0 < A.mass ∧ A.mass < ε ∧ A.shadow ⊆ K ∧
    IsGroupTest A.toFun ∧ ∀ B, l.BraidOK w 0 A B →
      (l.braidReplica w 0 A B).target.Focused w ε

private theorem smooth_focus [Ambient R] [HaveTapeTransfer]
    (p : l.Phase m) (g : l.Mechanic)
    (hw : 0 < w) {U} (hu : U ∈ 𝓝 (1 : TimeGroup G))
    {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ A, l.source.Focus w U c A ∧ IsGroupTest A.toFun ∧ A.mass < ε := by
  obtain ⟨B,hB,s,b,one⟩ := button isCompact_singleton
    (show U ∈ 𝓝ˢ {(1 : TimeGroup G)} by simpa using hu) 1 one_pos
  have bp : 0 < B.mass :=
    integral_pos_of_integrable_nonneg_nonzero hB.smooth.continuous B.integrable B.nonneg
      ((subset_of_mem_nhdsSet one rfl).symm ▸ one_ne_zero : B 1 ≠ 0)
  have be := (p.energy_ne_top B).mpr (g.smooth hB).regular
  let d := (l.energy B.signal).toReal
  have low {a y : ℝ} (hy : 0 < y) : ∀ᶠ x in 𝓝[>] 0, x * a < y :=
    mem_nhdsWithin_of_mem_nhds ((continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa)))
  have choose : ∀ᶠ x in 𝓝[>] 0, 0 < x ∧ x ≤ c ∧ x * B.mass < min w ε ∧
      x * d < c * B.mass :=
    inter_mem self_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hc))
        (inter_mem (low (lt_min hw he)) (low (mul_pos hc bp))))
  obtain ⟨x,hx,xc,xm,xd⟩ := choose.exists
  let r : ℝ≥0 := ⟨x,hx.le⟩
  let A := r • B
  have mass : A.mass = x * B.mass := mass_smul ..
  rw [← mass] at xm
  have aw := (lt_min_iff.mp xm).1
  have ap : 0 < A.mass := mass ▸ mul_pos hx bp
  have sm : IsGroupTest A.toFun := ⟨hB.smooth.const_smul x,A.hasCompactSupport⟩
  refine ⟨A,⟨ap,sm.smooth.continuous.lowerSemicontinuous,?_,fun z =>
    (mul_le_of_le_one_right hx.le (b z)).trans xc,?_⟩,sm,(lt_min_iff.mp xm).2⟩
  · intro z hz
    exact s (right_ne_zero_of_mul (show x * B z ≠ 0 from hz))
  rw [p.affine _ _ aw, energyHeight, ENNReal.ofReal_add
    (mul_nonneg hw.le A.moment_nonneg) (mul_nonneg hc.le ap.le)]
  refine add_le_add (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (sub_le_self _ ap.le) A.moment_nonneg)) ?_
  rw [mass,show A.signal = r • B.signal from signal_smul ..]
  calc
    _ = _ := p.isEnergy.smul B.signal.isSignal B.signal.nonneg r
    _ = ENNReal.ofReal ((x * x) * d) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hx.le hx.le), ENNReal.ofReal_mul hx.le,
        show ENNReal.ofReal d = _ from ENNReal.ofReal_toReal be,
        show ENNReal.ofReal x = ↑r from @ENNReal.ofReal_coe_nnreal r,pow_two]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc, mul_left_comm c]
      exact mul_le_mul_of_nonneg_left xd.le hx.le)

private theorem through [Coherent R] (g : l.Mechanic)
    {A B} (ok : l.BraidOK w 0 A B) :
    (l.braidReplica w 0 A B).target.dAbs w = (l.source.residue w A).dAbs w := by
  rw [residue_eq (show (l.source.T w).Rational _ from g.ri ok.single)]
  refine Bundle.dAbs_iso _ _ ((g.markMatch ok).1.iso.trans ?_) w
  change IsoA _ (l.stall w A).quot
  exact (g.epic ok.single).iso (l.stall w A).proj_epic (by rw [Sb.ker_proj,g.ker ok.single])

theorem Phase.aperture [Ambient R] [HaveTapeTransfer] [HaveTapeSource] [FocusSlopeAPI]
    (p : l.Phase m) (g : l.Mechanic) : l.Aperture := by
  intro w hw K hk ε he
  have c := p.source_good.concentration (l.source.aims_focusing w 1) hw tendsto_const_nhds
  rw [TimeGroup.scale_one,mul_one] at c
  obtain ⟨U,hu,d,hd,near⟩ :=
    eventually_focusing.mp (c.eventually (ge_mem_nhds (mul_pos he p.tape.mult_pos)))
  obtain ⟨K',hk',ck,ks⟩ := exists_mem_nhds_isClosed_subset hk
  obtain ⟨V,hv,T,ht,vt⟩ := mem_nhds_prod_iff.mp hk'
  obtain ⟨x,hx,xt⟩ := exists_Ico_subset_of_mem_nhds ht (exists_gt _)
  obtain ⟨a,ha,ax⟩ := exists_between (lt_min hd hx)
  obtain ⟨A,hA,s,j⟩ := smooth_focus p g hw (inter_mem hu hv) ha he
  refine ⟨A,hA.mass_pos,j,?_,s,?_⟩
  · refine (closure_minimal ?_ ck).trans ks
    exact fun z hz => vt ⟨(hA.support hz.1.ne').2,xt ⟨hz.2.1,
      hz.2.2.trans_lt ((hA.le _).trans_lt (lt_min_iff.mp ax).2)⟩⟩
  intro B ok
  let H := (l.braidReplica w 0 A B).target
  have h : H.dAbs w ≤ ε * H.rank := by
    rw [show H.rank = _ from g.rank ok, ← mul_assoc,
        show H.dAbs w = _ from through g ok]
    exact (div_le_iff₀ hA.mass_pos).mp
      (near A (hA.mono inter_subset_left (lt_min_iff.mp ax).1.le))
  refine ⟨fun S => (H.sb_le_dPlus w S).trans ((H.dPlus_le_dAbs w).trans h),?_⟩
  refine (le_abs_self _).trans ?_
  rw [abs_sub_comm]
  exact (H.abs_le_dAbs w).trans h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
