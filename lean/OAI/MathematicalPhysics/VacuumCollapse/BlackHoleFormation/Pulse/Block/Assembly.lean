module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Suture
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Export
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Relay
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FamilyNearTends
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Block assembly

## Export a cell as a Tank run

Just domain restriction and time translation. The requested small
domain margins fit because cell roofs are strictly spacelike and
we have actual solver margins all along.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

public section
noncomputable section
section
namespace Pulse.Block

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Cell

variable {c : Cell Param} {d : Cue Param} {x y : Param → Face} {i : Inlet} {k : ℕ}
variable {a Z δ : ℝ} {p : Param}

private lemma load
    (ha : a < Z) (hle : Z - a ≤ d.T) (hr : 0 ≤ δ)
    (hsmall : c.Small d) (hh : c.Height d δ) (hc : c.Collar k d p δ)
    (hs : (d.problem p 1 (x p)).Solves k ((c.box d).grow δ) (c.u p))
    (hl : Live d.L (d.S p) univ)
    (hS : ∀ z : Sky, z.2 ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry d.S) (p, z))
    (hi : (x p).psi = i.left ∧ (x p).bill = i.bill)
    (hq : ∀ᶠ p in 𝓝 p, ∀ v, 0.01 ≤ v → ∀ q, q ≠ 0 → d.S p (v - a, q) = 0) :
    (c.tank d a).LoadAt k i (c.chest d a) (((c.tank d a).box Z).grow δ) p := by
  let T := c.tank d a
  let B := (T.box Z).grow δ
  let C := c.chest d a
  change T.LoadAt k i C B p
  have sub {v} (hv : v ∈ Icc B.lo B.hi) : v - a ∈ Icc 0 (d.T + δ) := by
    change v ∈ Icc a (Z + δ) at hv
    exact ⟨sub_nonneg.mpr hv.1, by linarith only [hv.2, hle]⟩
  have hm {z : Pt} (hz : z ∈ B.set) : z.shift (-a) ∈ ((c.box d).grow δ).set :=
    ⟨sub hz.1, hz.2⟩
  have ct : ContDiff ℝ ∞ (fun v : ℝ => v - a) := contDiff_id.sub contDiff_const
  have cg : ContDiff ℝ ∞ (fun z : Sky => (z.1 - a, z.2)) :=
    (ct.comp contDiff_fst).prodMk contDiff_snd
  have good : B.Good := by
    refine ⟨ha.trans_le (le_add_of_nonneg_right hr),
      fun _ hv => add_pos_of_pos_of_nonneg (hr.trans_lt (hh.pos _ (sub hv))) hr,
      fun _ _ => Eventually.of_forall fun _ => contDiffAt_const, ?_⟩
    intro v hv
    filter_upwards [ct.continuous.continuousAt.eventually (hh.cd _ (sub hv))] with w hw
    exact (hw.comp w ct.contDiffAt).add contDiffAt_const
  have live : Live T.L (C p).S (Ici B.lo) :=
    ⟨fun {v} _ => (hl.cdL (mem_univ (v - a))).comp v (f := fun v => v - a) (g := d.L) ct.contDiffAt,
      fun {v} _ => hl.pos (mem_univ (v - a)),
      fun {v} _ u hu => (hl.cdS (mem_univ (v - a)) u hu).comp (v, u)
        (f := fun z => (z.1 - a, z.2)) (g := d.S p) cg.contDiffAt,
      fun v => hl.spin (v - a)⟩
  have tail_joint {z : Sky} (hz : z.1 ∈ Icc 0 1) (hu : z.2 ≠ 0) :
      ContDiffAt ℝ ∞ (fun y : Param × Sky => tail (C y.1).S y.2) (p, z) := by
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually hq,
      continuousAt_snd.snd.eventually_ne hu,
      continuousAt_snd.fst.eventually (eventually_lt_nhds (hz.2.trans_lt (by norm_num : (1 : ℝ) < 2)))]
      with y hq hu hv
    exact Chest.tail_zero hv fun v hv => hq v (le_trans (by norm_num) hv) _ hu
  have bot {z : Pt} (hz : z ∈ B.base) :
      (C p).u z = broadcast 1 T.L (C p).S T.a i.bill (z.v, z.u) := by
    rw [← hi.2]
    have hb := (trace_shift (-a) 1 d.L (d.S p) a (x p).bill z.v z.u).2
    rw [add_neg_cancel] at hb
    exact ((hs.onSet _ (hm hz.1)).bot hz.2).trans hb.symm
  have slab : (C p).OnBox k B T.L := by
    refine ⟨?_, fun _ hz => (hs.onSet _ (hm hz)).full.shift,
      fun z hz => ?_, live, ?_, ?_⟩
    · exact fun z hz => hs.equiv (z.shift (-a)) hz
    · exact ((hs.cd _ (hm hz)).comp z (f := Pt.shift (-a)) (cd_shift _ _).contDiffAt).eventually (by simp)
    · intro v u hv hu
      have hz : ((v, 0), u) ∈ B.base := ⟨⟨hv, ⟨le_rfl, (good.depth _ hv).le⟩, hu⟩, rfl⟩
      exact ⟨_, bot hz⟩
    · intro z hz hu
      exact (tail_joint hz hu).comp z (f := fun z => (p, z)) (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨good, slab, fun hv => hh.tiny hsmall _ (sub hv), ?_, ?_, ?_, tail_joint, ?_, bot⟩
  · intro z hz hw
    let f (v) := c.top v + δ
    change deriv (fun v => f (v - a)) z.v < _
    rw [deriv_comp_sub_const]
    exact hc.slope.clear_grow hr _ (hm hz) hw
  · intro z hz
    exact (hc.cd _ (hm hz)).comp (p, z) (f := fun y => (y.1, y.2.shift (-a)))
      (contDiffAt_fst.prodMk ((cd_shift _ _).comp_contDiffAt _ contDiffAt_snd))
  · intro z _ hu
    exact (hS (z.1 - a, z.2) hu).comp (p, z) (f := fun y => (y.1, y.2.1 - a, y.2.2))
      (contDiffAt_fst.prodMk (cg.comp_contDiffAt _ contDiffAt_snd))
  · intro z hz
    rw [← hi.1]
    exact (hs.onSet _ (hm hz.1)).left (sub_eq_zero.mpr hz.2)

private lemma height_shrink {r} (h : c.Height d δ) (hr : r ≤ δ) : c.Height d r :=
  have sub : Icc 0 (d.T + r) ⊆ Icc 0 (d.T + δ) := Icc_subset_Icc le_rfl (by gcongr)
  ⟨fun _ hv => h.cd _ (sub hv),
    fun _ hv => hr.trans_lt (h.pos _ (sub hv)),
    fun hs _ hv => lt_of_le_of_lt (add_le_add le_rfl hr) (h.tiny hs _ (sub hv))⟩

end Cell

open Cell in
theorem provideExport : ExportAPI where
  send := by
    intro k d x y c a Z i h ha hp hle hsmall hstart hend hw hi hq
    refine ⟨ha, ?_, fun v hv => hend v hv, fun hv => hw _ hv, ?_⟩
    · obtain ⟨ε, hε, he, _, _⟩ := h.good.ends
      change ∀ᶠ v in 𝓝 a, d.L (v - a) = (1, 0)
      filter_upwards [eventually_le_nhds (lt_add_of_pos_left a hε)] with v hv
      exact (he _ (sub_le_iff_le_add.mpr hv)).trans hstart
    · obtain ⟨δ, hδ, hh, col, hg⟩ := (small_pos.and ((height h.box).and
        ((h.collar isCompact_params).and h.grown))).exists
      refine ⟨δ, hδ, fun r hr => ?_⟩
      filter_upwards [col, hg, h.good.live, h.good.cdS, hi, hq.eventually_nhdsSet] with p hc hs hl hS hi hq
      exact load (ha.trans ((by norm_num : (0 : ℝ) < 0.01).trans hp)) hle hr.1 hsmall
        (height_shrink hh hr.2) (hc.shrink hr.2) (hs.solves.shrink hr.2) hl hS hi hq

end Pulse.Block
end

namespace Assembly.Main
open Pulse.Block
attribute [scoped instance] provideSupport provideEvolution provideTwin provideJoin provideExport
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
