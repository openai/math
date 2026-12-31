module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMRankEndgame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.FaceProbe
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Rank

/-!
# Completing the rank API

The joint rank argument leaves one grade (external readings) to a
standalone rank test. We give it here for the red-rate readings on
the opposite chart. Their probes can be run *in that chart* (with
full cap), using covariance of the criterion.
-/

set_option autoImplicit false

noncomputable section
section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl Filter Set SmoothBranching.Bichar Branching.Rig.Probe SmoothBranching.Rig.Probe Probe.OnCell
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Rig.Probe.FastFinite
sb_fix_matrix

attribute [local irreducible] Cyl.back PRS.face Frame.read Frame.locate

section
variable {p n : ℕ} {m : Cell p n}

private abbrev opp (u : Cell p n) := gi (PRS.face true u.val)

private lemma held {Z : Set (V 4)} {z} (hz : PRS.into true z ∈ Z) :
    z ∈ fixed opp m (away Z) := by
  intro w hw
  rw [fixedSet, mem_interior_iff_mem_nhds]
  filter_upwards [(PRS.contDiff_into true).continuous.continuousAt.eventually
    (mem_away.mp hw _ hz)] with y hy
  intro t
  unfold opp
  apply smul_right_injective _ (Real.exp_ne_zero (-2 * y 0))
  dsimp only
  rw [← PRS.pull_into, ← PRS.pull_into]
  simp only [met, Cyc.val_add, Cyc.val_smul, Pi.add_apply, Pi.smul_apply, hy, Pi.zero_apply,
    smul_zero, add_zero]

variable {α ν : ℝ} {e : Phase} [CurvatureAPI] [Frame.ReadingAPI]

private lemma red_test {a : ℕ} {P : ℝ} (hn : 10 ≤ n) (hP : P = Cyl.shift p)
    (hm : Frame.Present a P (chamber .i m) e)
    (hc : Band α p m.val ν .i (Icc 0 P) (Frame.point (chamber .i m) e) fun _ => True)
    (r : Frame.Rates →L[ℝ] ℝ)
    (h : Rules α ν m (fun u => r (Frame.read a P (chamber .i u)
      (Frame.locate P (chamber .i u) e)))) :
    r = 0 := by
  have hb := Beacon.of_locate hm (plots (by omega)) (fun z => hP.symm ▸ periodic .i z)
  rw [← uIcc_of_le hm.pos.le] at hc
  conv at hc => arg 7; rw [← hm.toFixed.locate_self]
  suffices r.toLinearMap = 0 from ContinuousLinearMap.ext fun z => DFunLike.congr_fun this z
  refine (hc.play h hb.base.lives (fun _ _ => rfl)).beacon hn hb _ ?_
  rintro D Z ⟨hd, -⟩ -
  exact ((D.has hb.rates).clm r).unique hd

variable [EAlg.CovarianceAPI]

private lemma opposite {j : Hb.Job} (hn : 10 ≤ n) (hp : 0 < p)
    (hα : 1 < α) (hg' : Good (PRS.face true m.val))
    (hr : ∀ {F}, CanProbe α p n F (PRS.face true m.val) →
      Rules α ν (PRS.faceCLM hp true m) F)
    (hP : j.P = Cyl.shift p)
    (hm : Frame.Present j.a j.P (opp m) e)
    (hc : OppBand α p m.val ν j.P e) :
    Extra α p n m.val (Dials.revRates j e) (oppShield m.val j.P e) := by
  have hb := Beacon.of_locate hm
  have eq : opp = fun u : Cell p n => chamber .i (PRS.faceCLM hp true u) := by
    funext u; simp [opp, chamber, gi]
  specialize hb (by
    rw [eq]
    exact fun _ h => ⟨joint_path (PRS.faceCLM hp true).contDiff.contDiffAt (by omega) _ _,
      sliced_path (PRS.faceCLM hp true).continuous.continuousAt h.sliced⟩)
    (fun _ => by rw [eq, hP]; exact periodic .i _)
  refine ⟨by rw [Cyc.lift_val]; exact hb.rates, fun r h => ?_, ?_⟩
  · refine red_test (m := PRS.faceCLM hp true m) hn hP (eq ▸ hm) ?_ r (hr ?_)
    · unfold chamber; rw [PRS.faceCLM_val]
      exact hc
    convert h.face hα hp hg' using 1
    ext; simp [chamber, Dials.revRates]
  intro m' hm'
  obtain rfl := (Cyc.ext hm').symm
  intro Z D hs h
  refine hb.private_fixed (D.has hb.rates) h ⟨hb.base.lives, ?_⟩
  rw [uIcc_of_le hm.pos.le, hm.toFixed.locate_self]
  exact fun t ht => held (hs t ht)

end

open SmoothBranching.Hb in
public theorem api [CurvatureAPI] [Probe.API] [MarkAPI] [CellAPI] [Hb.ReadingAPI]
    [Frame.ReadingAPI] [BridgeAPI] [Knot.API] [EAlg.CovarianceAPI] :
    Rank.API where
  threshold n hn hn' := by
    obtain ⟨k, ε, hε, h⟩ := Probe.API.threshold n hn
    refine ⟨max n k, ε, hε, ?_⟩
    intro α p hp g hg hc ν hν
    obtain ⟨m, rfl⟩ : ∃ m : Probe.Cell p n, m.val = g :=
      ⟨_, Cyc.val_lift hp hg.echo (hc.of_le (Nat.cast_le.mpr (le_max_left ..)))⟩
    have hcd := hc.of_le (Nat.cast_le.mpr (le_max_right ..))
    refine ⟨joint win (h hν hg hcd), ?_⟩
    intro j hP hα hg' e hm hb
    refine opposite hn' hp hα hg'.good ?_ hP hm hb
    intro F hf
    refine h hν (by simpa) ?_ (by simpa)
    rw [PRS.faceCLM_val, ← Cyc.val_lift hp hg.echo hcd, ← PRS.faceCLM_val hp]
    exact Cyc.isCd _

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Rank.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Rank
