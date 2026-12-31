module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Feed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.Hist

/-!
# Histories obeying the feedback law
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist

set_option autoImplicit false
noncomputable section

open SmoothBranching.CEFE Kerr.Thread SmoothBranching.CEFE.Thread Kerr.Gauge SmoothBranching.CEFE.Gauge
open Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

open SmoothBranching
variable [Ctrl]

/-- Driver law over the periods. We require the identity even as germs,
convenient for differentiated estimates at period endpoints. -/
@[expose] def MoreValid (h : Hist) (S : Set (V 4)) : Prop :=
  ∀ i : ℕ, ∀ z ∈ S, z 0 ∈ Icc (tick i) (tick i + 32) →
    ∀ᶠ y in 𝓝 z, Play h.errA (deriv h.p) (tick i) y

variable {h : Hist} {S : Set (V 4)}

lemma MoreValid.mono {S' : Set (V 4)} (v : h.MoreValid S) (hsub : S' ⊆ S) :
    h.MoreValid S' :=
  fun i z hz => v i z (hsub hz)

lemma MoreValid.onBeat (v : h.MoreValid S) (i : ℕ) :
    OnBeat S h.errA (deriv h.p) (tick i) :=
  fun z hz ht => (v i z hz ht).self_of_nhds

lemma stationary_moreValid (p : V 4) (S : Set (V 4)) :
    (stationary p).MoreValid S := by
  intro i z _ _
  have hd : deriv (stationary p).p = 0 := funext fun t => deriv_const t p
  rw [stationary_errA, hd]
  exact Eventually.of_forall (Play.zero _)

lemma MoreValid.far (v : h.MoreValid S) {z : V 4} (hz : z ∈ S)
    (ht : 0 ≤ z 0) (hx : x z ≤ 0.2) :
    ∀ᶠ y in 𝓝 z, ∑ i, X y i • h.errA y i = 0 := by
  have hlt : x z < 0.24 := hx.trans_lt (by norm_num)
  filter_upwards [v _ _ hz (period_current ht),
    continuous_x.continuousAt.eventually (gt_mem_nhds hlt)] with y hy hx'
  rw [hy.2]
  exact feed_zero_space _ (hx'.trans (by norm_num))
    (le_trans (by linarith only [hx']) (neg_le_abs _)) _

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist
