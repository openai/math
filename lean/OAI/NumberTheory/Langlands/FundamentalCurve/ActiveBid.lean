module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CriterionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Licensed
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.ActiveKeeps
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PenaltyActiveFocus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws

/-! # Optimizer criterion in the product setting -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter
open scoped Ac

namespace Tower.Active

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    {J : Type} [Finite J] {y : J} (e : T.Active y)
    (A : T.Atlas) [A.Valid]

private def clerk (X) : (e.atlas A).label.source.Clerk (e.F.bundle X) :=
  fun _ hw x => x ∈ Set.range (e.cut₂ (X := A.wire hw.le) (Y := X))

variable [SecondCountableTopology T.K] [ActiveTapeAPI] [e.Valid]

private theorem licensed_cut (X : B.R.N) :
    KernelSource.Licensed (fun x => x ∈ Set.range e.cut) (e.clerk A X) where
  keep _ hw := e.keeps_cut₂ (A.wire hw.le) X
  cyl w hw := by
    rintro _ ⟨p,rfl⟩
    exact ⟨_, e.cut₂_lcyl (A.wire hw.le) p⟩
  mask w hw f :=
    ⟨_, (e.cut₂_cyl X (A.kernel y hw.le f)).trans
      (congrArg _ (e.cut_kernel A hw.le f))⟩
  span w hw f hf hfw := by
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    have := e.atlas_valid A
    refine ⟨(e.atlas A).tape.radTG p f.mass w, ?_, ?_⟩
    · have hp : p ∈ (e.atlas A).tape.uses := by rw [(e.atlas A).uses]; trivial
      change Mor.pull _ ((e.atlas A).label.kernel w f) = _
      rw [(e.atlas A).labelValid.kernel_rad_pull (e.atlas A).tapeValid hp hf.le hfw]
      exact (e.source_good A).toRankLaws.ker_bot hf.le le_rfl
    · rintro _ ⟨z,rfl⟩; exact ⟨_, e.cut₂_pre_wr (A.rad p hf.le hw.le) z⟩
  close x h := by
    refine e.closed_cut x (fun ε he => ?_)
    obtain ⟨u,hu,_,⟨p,rfl⟩,d⟩ := h ε he
    refine ⟨A.wire hu.le,p,?_,d⟩
    have hs := (e.source_good A).source
    exact (hs.rank hu.le).symm ▸ mul_pos hs.mult_pos hu

variable {e A}

private theorem upfront_cut {X} {U : Sb (e.F.bundle X).obj} (h : e.Tall A U) :
    (e.atlas A).label.source.Upfront (e.F.bundle X) (e.clerk A X) U := by
  intro ε hε
  refine ((h ε hε).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro w ⟨⟨h0,F,hne,hF,p,hp,hr⟩,hw⟩
  refine ⟨hw,F,hne,?_, e.sat₂ p, ⟨p,(e.fiber_sat₂ hp.const).symm⟩, hp.obs, ?_⟩
  · rwa [e.focusing_atlas]
  · rw [e.rk_sat₂ hp.const]; exact hr

end Tower.Active

theorem activeOptimizer [HaveTiltTrick] [FocusSlopeAPI] [DeviationAPI] [ChargeTensorAPI]
    [ActiveTapeAPI] : CriterionAPI where
  keeps {_ _ _ _ _ _ _ _ _ X e _ A _ _} hl h :=
    (e.source_good A).keeps_shadow (e.licensed_cut A X) (e.keeps_cut X) hl
      (Tower.Active.upfront_cut h)

end OAI.NumberTheory.Langlands.FundamentalCurve
