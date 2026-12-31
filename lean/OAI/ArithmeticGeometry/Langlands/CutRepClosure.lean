module

public import OAI.NumberTheory.Langlands.Internal
import OAI.NumberTheory.Langlands.RankLimit.ScorePassLift
import OAI.NumberTheory.Langlands.RankLimit.ScoreWeakRep
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepOps
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepClosed
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Discharge strong representatives API
-/

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands
open _root_.Filter Topology

variable {I : Type} {U : UFrame I} {X : CutSeq.{0,0} U}

private theorem tendsto_dist {x F y G} (hx : X.Rep x F) (hy : X.Rep y G) :
    Tendsto (fun i => dist (x i) (y i)) U.f (𝓝 (dist F G)) := by
  simpa using hx.tendsto_dist hy

public theorem cutRepAPI : CutRepAPI where
  complete _ := inferInstance
  surj X := X.lim.lift_rep X.lim_surjective
  dist hx hy := tendsto_dist hx hy
  close {_ _ _ _ x _ y} hx h := by
    apply hx.stable
    simp only [Pi.one_apply, Real.sqrt_one, one_mul, dist_comm (x _) (y _)]
    exact h
  coneAdd hx hy := by
    simp only [Score2.coneAdd_eq]
    exact hx.add hy
  dilate hx hc := by
    simp only [Score2.dilate_eq]
    exact hx.scale hc
  exists_iff {_ V _} X x := by
    constructor
    · rintro ⟨F, hx⟩ ε hε
      have h : Tendsto (fun n : ℕ => F.clip (-n) n) atTop (𝓝 F) :=
        F.tendsto_clip_symm.comp tendsto_natCast_atTop_atTop
      obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp h ε hε).exists
      have hr : -(n : ℝ) ≤ n := neg_le_self (by positivity)
      obtain ⟨y, hy, hb⟩ := X.lim.lift_rep_bounded X.lim_surjective hr
        (F := F.clip (-n) n) (F.toScore.inRange_clip hr)
      use n
      rw [dist_comm] at hn
      filter_upwards [(tendsto_dist hx hy).eventually (gt_mem_nhds hn)] with i hi
      exact ⟨_, hb i, hi⟩
    · intro h
      refine X.lim.exists_rep_of_approx fun ε hε => ?_
      obtain ⟨n, hn⟩ := h ε hε
      obtain ⟨y, hy⟩ := V.eventually_exists.mp hn
      obtain ⟨G, hg⟩ := X.lim.exists_rep_bounded (f := y) ⟨_, _, hy.mono fun _ => And.left⟩
      refine ⟨_, _, hg, ?_⟩
      filter_upwards [hy] with i hi
      simpa using hi.2

end OAI.ArithmeticGeometry.Langlands
