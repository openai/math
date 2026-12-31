module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel

/-!
# Geodesics as causal and timelike paths

Use with `[GeoAPI] [PathTheory]`.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

open Set

variable [GeoAPI] [PathCalc]
variable {M : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M}
variable {γ : ℝ → Tangent M} {I : Set ℝ} {s t : ℝ} {x y : M}

omit [GeoAPI] in
lemma GeoOn.causalOn (h : g.GeoOn γ I) (hc : ∀ t ∈ I, g.IsCausal (γ t)) :
    g.CausalOn (fun t => (γ t).base) I :=
  CausalOn.of_hasVelWithinAt fun _ ht => ⟨_, h.hasVelWithinAt ht, hc _ ht⟩

lemma Regular.causalOn_pos (hg : g.Regular 2 U) (hp : g.IsCausal p) :
    g.CausalOn (g.pos U p) (g.life U p) :=
  (hg.geoOn_flow p).causalOn fun _ ht => Lives.isCausal ht hg hp

omit [PathCalc] in
lemma Regular.timelikeOn_pos (hg : g.Regular 2 U) (hp : g.Time p) :
    g.TimelikeOn (g.pos U p) (g.life U p) := by
  refine TimelikeOn.of_vel (fun _ ht => Lives.cdAt_path_one ht hg) ?_
  intro t ht
  rw [(Lives.hasVelAt_pos ht hg).vel]
  exact Lives.time ht hg hp

lemma GeoOn.causalOn_of (h : g.GeoOn γ I) (hg : g.Regular 2 U)
    (hm : MapsTo (fun t => (γ t).base) I U) (hI : I.OrdConnected)
    (hs : s ∈ I) (hc : g.IsCausal (γ s)) :
    g.CausalOn (fun t => (γ t).base) I :=
  h.causalOn fun _ ht => h.isCausal hg hm (hI.uIcc_subset hs ht) hc

lemma GeoOn.timelikeOn_of (h : g.GeoOn γ I) (hg : g.Regular 2 U)
    (hm : MapsTo (fun t => (γ t).base) I U) (hI : I.OrdConnected)
    (hs : s ∈ I) (hc : g.Time (γ s)) :
    g.TimelikeOn (fun t => (γ t).base) I := by
  have hm' : MapsTo (fun t => t - s) I (g.life U (γ s)) :=
    fun _ ht => h.lives hm (hI.uIcc_subset hs ht)
  refine ((hg.timelikeOn_pos hc).reparam hm'
    (fun _ _ => contDiffAt_id.sub contDiffAt_const)
    (fun _ _ => by rw [((hasDerivAt_id' _).sub_const s).deriv]; exact one_pos)).congr ?_
  intro t ht
  exact congrArg Tangent.base (h.flow_sub hg hm (hI.uIcc_subset hs ht)).symm

lemma Regular.causal_pos (hg : g.Regular 2 U) (hp : g.IsCausal p)
    (hs : g.Lives U p s) (ht : g.Lives U p t) (hst : s ≤ t) :
    g.Causal U (g.pos U p s) (g.pos U p t) :=
  (hg.causalOn_pos hp).causal_of_le mapsTo_pos hst ((g.life_ordConnected U p).out hs ht)

lemma Lives.causal (ht : g.Lives U p t) (hg : g.Regular 2 U) (hp : g.IsCausal p)
    (hst : 0 ≤ t) : g.Causal U p.base (g.pos U p t) := by
  simpa only [pos_zero] using hg.causal_pos hp ht.zero ht hst

lemma Lives.causal_past (ht : g.Lives U p t) (hg : g.Regular 2 U) (hp : g.IsCausal p)
    (hst : t ≤ 0) : g.Causal U (g.pos U p t) p.base := by
  simpa only [pos_zero] using hg.causal_pos hp ht ht.zero hst

lemma Lives.causal_exp (ht : g.Lives U p 1) (hg : g.Regular 2 U) (hp : g.IsCausal p) :
    g.Causal U p.base (g.exp U p) :=
  ht.causal hg hp zero_le_one

lemma Normal.causal_of_log (h : g.Normal U) (hx : x ∈ U) (hy : y ∈ U)
    (hp : g.IsCausal (g.log U x y)) : g.Causal U x y := by
  simpa only [log_base, h.exp_log hx hy] using (h.lives_log hx hy).causal_exp h.toRegular hp

lemma Regular.chron_pos (hg : g.Regular 2 U) (hp : g.Time p)
    (hs : g.Lives U p s) (ht : g.Lives U p t) (hst : s < t) :
    g.Chron U (g.pos U p s) (g.pos U p t) :=
  (hg.timelikeOn_pos hp).chron_of_lt mapsTo_pos hst ((g.life_ordConnected U p).out hs ht)

lemma Lives.chron (ht : g.Lives U p t) (hg : g.Regular 2 U) (hp : g.Time p)
    (hst : 0 < t) : g.Chron U p.base (g.pos U p t) := by
  simpa only [pos_zero] using hg.chron_pos hp ht.zero ht hst

lemma Lives.chron_past (ht : g.Lives U p t) (hg : g.Regular 2 U) (hp : g.Time p)
    (hst : t < 0) : g.Chron U (g.pos U p t) p.base := by
  simpa only [pos_zero] using hg.chron_pos hp ht ht.zero hst

lemma Lives.chron_exp (ht : g.Lives U p 1) (hg : g.Regular 2 U) (hp : g.Time p) :
    g.Chron U p.base (g.exp U p) :=
  ht.chron hg hp zero_lt_one

lemma Normal.chron_of_log (h : g.Normal U) (hx : x ∈ U) (hy : y ∈ U)
    (hp : g.Time (g.log U x y)) : g.Chron U x y := by
  simpa only [log_base, h.exp_log hx hy] using (h.lives_log hx hy).chron_exp h.toRegular hp

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
