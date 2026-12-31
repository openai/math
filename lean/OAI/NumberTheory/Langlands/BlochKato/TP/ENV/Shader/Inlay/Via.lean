module

public import OAI.NumberTheory.Langlands.BlochKato.TP.HopAPI

/-!
# Choosing a viable intermediate leg
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay

open Local
open scoped LiftChain
open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Venue p W} {S : Shader p ι} {I J : Gap p} {w : ℤ}


open Real (exp)

variable {ax cx ay cy l h b : ℝ}

private lemma direct (he : S.Eligible l h b ax cx ay cy) (hb : 0 < b)
    (x y : Ray p)
    (lo : l ≤ x.t - y.t + w * Real.log p)
    (hi : x.t - y.t + w * Real.log p ≤ h) :
    ∃ k : ℤ, b < (p:ℝ)^k * x.h ∧
      S.Via w (ix p ax x) (ix p cx x) (ix p ay y) (ix p cy y) k := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have eq (k : ℤ) :
      exp (x.t - y.t + w * Real.log p) * ((p:ℝ)^k * x.h) =
        (p:ℝ)^(k+w) * y.h := by
    rw [Ray.h,Ray.h,mul_left_comm,← Real.exp_add,
      show _ + -x.t = w * Real.log p + -y.t by ring,
      Real.exp_add,← Real.log_zpow,Real.exp_log (by positivity), zpow_add₀ hp.ne',mul_assoc]
  have low (k : ℤ) : exp l * ((p:ℝ)^k * x.h) ≤ (p:ℝ)^(k+w) * y.h := by
    rw [← eq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr lo)
      (mul_nonneg (by positivity) x.h_pos.le)
  have pos (cross : ay < exp l * ax)
      (k : ℤ) (le : ix p ax x ≤ k) : ix p ay y ≤ (↑(k+w : ℤ) : Cut) :=
    ix_le.mpr ((cross.trans (by gcongr; exact ix_le.mp le)).trans_le (low k))
  have common (bc : exp h * b < cy) (cc : exp h * cx < cy) :
      ∃ k : ℤ, b < (p:ℝ)^k * x.h ∧ ix p cx x ≤ k ∧
        ix p cy y = (↑(k+w : ℤ) : Cut) := by
    obtain ⟨j,hj⟩ := ix_coe y (lt_trans (by positivity) bc)
    let k := j-w
    have ly : ix p cy y = (↑(k+w : ℤ) : Cut) := by rwa [sub_add_cancel]
    have ly' : cy < exp h * ((p:ℝ)^k * x.h) := calc
      _ < _ := ix_le.mp ly.le
      _ ≤ _ := by
        rw [← eq]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hi)
          (mul_nonneg (by positivity) x.h_pos.le)
    exact ⟨k,(mul_lt_mul_iff_right₀ (Real.exp_pos h)).mp (bc.trans ly'),ix_le.mpr ((mul_lt_mul_iff_right₀ (Real.exp_pos h)).mp
      (cc.trans ly')), ly⟩
  rcases he with ⟨ac,bc,e,cc⟩ | ⟨n,ba,e⟩ | ⟨idle,bc,cc⟩
  · obtain ⟨k,hk,kr,ks⟩ := common bc cc
    refine ⟨k,hk,(fun _ => ⟨?_,ac ▸ ks.le⟩), fun _ => ⟨kr,ks.ge⟩⟩
    apply cut_le
    intro j hj
    by_contra! le
    have := pos e j le
    rw [ac,ks,WithBot.coe_le_coe] at this
    rw [WithBot.coe_lt_coe] at hj
    omega
  · obtain ⟨k,hk⟩ := ix_coe x (hb.trans ba)
    exact ⟨k,ba.trans (ix_le.mp hk.le),fun _ => ⟨hk.ge,pos e k hk.le⟩,fun ne => (ne n).elim⟩
  · obtain ⟨k,hk,kr,ks⟩ := common bc cc
    exact ⟨k,hk,fun ne => (ne idle).elim,fun _ => ⟨kr,ks.ge⟩⟩

open Filter Topology

private lemma buffer (he : S.Eligible l h b ax cx ay cy) :
    ∃ u : ℝ, 0 < u ∧ S.Eligible (l-u) (h+u) (exp u*b) ax cx ay cy := by
  have bc (h' : exp h*b < cy) : ∀ᶠ u in 𝓝 (0:ℝ), exp (h+u)*(exp u*b) < cy :=
    (show ContinuousAt _ _ from by fun_prop).eventually (gt_mem_nhds (by simpa))
  have cc (h' : exp h*cx < cy) : ∀ᶠ u in 𝓝 (0:ℝ), exp (h+u)*cx < cy :=
    (show ContinuousAt _ _ from by fun_prop).eventually (gt_mem_nhds (by simpa))
  have ac (h' : ay < exp l*ax) : ∀ᶠ u in 𝓝 (0:ℝ), ay < exp (l-u)*ax :=
    (show ContinuousAt _ _ from by fun_prop).eventually (lt_mem_nhds (by simpa))
  have ba (h' : b < ax) : ∀ᶠ u in 𝓝 (0:ℝ), exp u*b < ax :=
    (show ContinuousAt _ _ from by fun_prop).eventually (gt_mem_nhds (by simpa))
  refine (Eventually.and (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u)
    (Eventually.filter_mono nhdsWithin_le_nhds ?_)).exists
  rcases he with ⟨a,c,e,f⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · filter_upwards [bc c,ac e,cc f] with u i j k using .inl ⟨a,i,j,k⟩
  · filter_upwards [ba b,ac c] with u i j using .inr (.inl ⟨a,i,j⟩)
  · filter_upwards [bc b,cc c] with u i j using .inr (.inr ⟨a,i,j⟩)

def anchor (I : Gap p) : Ray p :=
  ⟨Classical.ofNonempty, I.lo, I.low, I.pos.trans_le I.high⟩

lemma belongs (I : Gap p) : anchor I ∈ I.zone :=
  Near.Cell.mem_zone.mpr ⟨le_rfl,I.pos⟩

lemma via (he : S.Eligible l h b ax cx ay cy) (hb : 0 < b) :
    ∃ u : ℝ, 0 < u ∧ ∀ {I J : Gap p} {w}, Could l h I J w →
      I.width ≤ u → J.width ≤ u →
      ∃ k : ℤ, b/I.slow < (p:ℝ)^k ∧
        S.Via w (ix p ax (anchor I)) (ix p cx (anchor I))
          (ix p ay (anchor J)) (ix p cy (anchor J)) k := by
  obtain ⟨u,hu,elig⟩ := buffer he
  refine ⟨u,hu,?_⟩
  rintro I J w ⟨x,⟨i,j⟩,y,⟨i',j'⟩,m,n⟩ wi wj
  unfold Near.Cell.width at wi wj
  obtain ⟨k,hk,v⟩ := direct (w:=w) elig (by positivity) (anchor I) (anchor J)
    (by simp only [anchor]; linarith) (by simp only [anchor]; linarith)
  refine ⟨k,(div_lt_iff₀ I.slow_pos).mpr ?_,v⟩
  rw [← mul_lt_mul_iff_right₀ (Real.exp_pos u),mul_left_comm (exp u) _ I.slow]
  apply hk.trans_le
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Ray.h,anchor,Near.Cell.slow,← Real.exp_add, Real.exp_le_exp]
  linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
