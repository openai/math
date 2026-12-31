module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak.Weak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Weak

/-!
# Testing with covariant stresses

For the Ward equation we send covariant rather than contravariant stresses.
The weak-Killing density theorem for the divergence works in these variables
as well: solve first for a smooth compactly supported dual-density test,
convert to a covariant test, then regularize in C¹. This is needed because
we insist on smooth actuator profiles though the background solution may have
only finite regularity.
-/

set_option autoImplicit false

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.EAlg SmoothBranching.EAlg.Weak

open SmoothBranching.WJ _root_.Matrix _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ

variable {U : Set X}

private theorem tend_div {z : X} {f : X → G} {fn : ℕ → X → G} {g : X → G}
    (cg : ContDiffAt ℝ 1 g z) (det : (mat (g z)).det ≠ 0)
    (t : TendsCAt 1 atTop fn f z) :
    TendsCAt 0 atTop (fun n => Weak.D g (fn n)) (Weak.D g f) z := by
  let p (a : X →L[ℝ] G) := fun i => a (Pi.single i 1)
  have cp : ContDiff ℝ 0 p :=
    contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const
  have jet : TendsCAt 0 atTop (fun n => WJ.j1 (fn n)) (WJ.j1 f) z :=
    (t.of_le (by decide)).prodMk
      ((t.fderiv_right (by decide)).andThen cp.contDiffAt.tendsCAt)
  have jg := WJ.j1_cd cg (by decide : (0 : ℕ∞ω)+1 ≤ _)
  have cd := dvg_cd (n := (0 : ℕ∞ω)) (x := (WJ.j1 g z, WJ.j1 f z))
    contDiffAt_fst contDiffAt_snd det
  exact (jg.tendsCAt.prodMk jet).andThen cd.tendsCAt

public theorem dense_change [API] (ho : IsOpen U)
    {g : X → G} (hg : Healthy 50 U g)
    (hw : Coord.NoKilling (fun x => mat (g x)) U)
    {B C : X → G →L[ℝ] G} (hb : Weak.Reg 1 U B) (hc : Weak.Reg 1 U C)
    (hi : ∀ x ∈ U, Function.RightInverse (C x) (B x))
    {v : X → X} (hv : Continuous v) (hs : Inside U v) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : X → G, ContDiff ℝ ∞ s ∧ Inside U s ∧
      ∀ x, ‖D g (fun y => B y (s y)) x - v x‖ ≤ ε := by
  obtain ⟨s, cs, ins, es⟩ := API.dense ho hg hw hv hs (half_pos hε)
  -- Extend C with a cutoff around the support, then mollify the coefficient,
  -- avoiding enlargement of the test's support.
  obtain ⟨f, off, on, -⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (modelWithCornersSelf ℝ X) (n := 1)
      ho.isClosed_compl (isClosed_tsupport s) (disjoint_compl_left_iff_subset.mpr ins.2)
  have cf : ContDiff ℝ 1 (fun x => f x • C x) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · exact (contMDiff_iff_contDiff.mp f.contMDiff).contDiffAt.smul (hc x hx)
    · refine (contDiffAt_const (c := (0 : G →L[ℝ] G))).congr_of_eventuallyEq ?_
      filter_upwards [off.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from hx))] with y hy
      simp [hy]
  obtain ⟨m, cm, tm, -⟩ := PDE.smoothApprox (n := 1) cf
  let q i z := m i z (s z)
  let t i z := B z (q i z)
  have tt z (hz : z ∈ U) : TendsCAt 1 atTop t s z := by
    have e : (fun x => B x ((f x • C x) (s x))) = s := by
      funext x
      by_cases hs : s x = 0
      · simp [hs]
      · have hx := subset_tsupport s hs
        rw [(on.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, one_smul]
        exact hi x (ins.2 hx) _
    rw [← e]
    exact (hb z hz).tendsCAt.clm_apply ((tm z trivial).clm_apply
      (cs.contDiffAt.of_le (by decide)).tendsCAt)
  have hk : IsCompact (tsupport s) := ins.1
  have ev : ∀ᶠ i in atTop, ∀ z ∈ tsupport s, ‖D g (t i) z - v z‖ ≤ ε := by
    refine hk.eventually_all fun z hz => ?_
    have hx := ins.2 hz
    have td := tend_div ((hg.1 z hx).of_le (by decide)) (hg.2 z hx) (tt z hx)
    exact (td.tendsto.sub ((hv.tendsto z).comp tendsto_snd)).norm.eventually_le_const
      ((es z).trans_lt (half_lt_self hε))
  obtain ⟨i, ei⟩ := ev.exists
  refine ⟨q i, (cm i).clm_apply cs, ins.post (fun x hx => by simp [q, hx]), fun x => ?_⟩
  by_cases hx : x ∈ tsupport s
  · exact ei x hx
  · have hs := notMem_tsupport_iff_eventuallyEq.mp hx
    have ht : t i =ᶠ[𝓝 x] 0 := hs.mono fun y hy => by simp [t, q, hy]
    change ‖D g (t i) x - v x‖ ≤ _
    rw [D_zero_at ht, ← D_zero_at (g := g) hs]
    exact (es x).trans (half_le_self hε.le)

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Weak
