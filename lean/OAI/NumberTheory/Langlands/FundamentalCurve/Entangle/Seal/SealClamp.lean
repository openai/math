module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal
public import OAI.Topology.Langlands.Ceiling
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart.ChartOps
public import OAI.Optimization.Langlands.CellProfit
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import OAI.NumberTheory.Langlands.FuelProfit

/-! # Sealing intervals -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal

open Optimization.Langlands Topology.Langlands

open Filter _root_.Topology
open scoped Matrix.Norms.Elementwise RankMetric

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {ι : Type} [Fintype ι]
    {f : Filter ℕ} {c d : Chart L ι}
    (h : Seal f c d) {a b : L} (le : a ≤ b) (ha : c.reg a) (hb : c.reg b)

include h ha hb

omit [CutOK L] in
private lemma clamp (x : RankIcc le) (g : d.reg x.val) :
    ∃ v : ℕ → RankIcc le, (∀ i, c.reg (v i).val) ∧
      Tendsto (fun i => rdist (v i).val x.val) f (𝓝 0) ∧
      ∀ X ∈ tests ι, Ceiling (fun i => -(c.d X (v i).val)) f
        (-d.d X x.val + (d.d X a - c.d X a) + (d.d X b - c.d X b)) := by
  let := Ranked.metricSpace L
  obtain ⟨u,hu,p,r⟩ := h.get _ g
  have t : Tendsto u f (𝓝 x.val) := tendsto_iff_dist_tendsto_zero.mpr p
  have ti : Tendsto (fun i => u i ⊓ b) f (𝓝 x.val) := by
    simpa [inf_eq_left.mpr x.upper] using t.inf_nhds (tendsto_const_nhds (x := b))
  refine ⟨fun i => .cut le (u i),fun i => c.reg_sup (c.reg_inf (hu i) hb) ha,?_,fun X hx => ?_⟩
  · change Tendsto (fun i => dist (u i ⊓ b ⊔ a) x.val) _ _
    refine tendsto_iff_dist_tendsto_zero.mp ?_
    simpa [sup_eq_left.mpr x.lower] using ti.sup_nhds (tendsto_const_nhds (x := a))
  have high : Ceiling (fun i => c.d X (u i ⊔ b)) f (d.d X b) := by
    apply h.upper X hx b (h.reg hb) _ (fun i => c.reg_sup (hu i) hb)
    change Tendsto (fun i => dist (u i ⊔ b) b) _ _
    refine tendsto_iff_dist_tendsto_zero.mp ?_
    simpa [sup_eq_right.mpr x.upper] using t.sup_nhds (tendsto_const_nhds (x := b))
  have low : Ceiling (fun i => c.d X (u i ⊓ b ⊓ a)) f (d.d X a) := by
    apply h.upper X hx a (h.reg ha) _ (fun i => c.reg_inf (c.reg_inf (hu i) hb) ha)
    change Tendsto (fun i => dist (u i ⊓ b ⊓ a) a) _ _
    refine tendsto_iff_dist_tendsto_zero.mp ?_
    simpa [inf_eq_right.mpr x.lower] using ti.inf_nhds (tendsto_const_nhds (x := a))
  refine (((ceiling_of_tendsto (r X).neg).add (low.sub tendsto_const_nhds)).add
    (high.sub tendsto_const_nhds)).mono (.of_forall fun i => ?_)
  simp only [RankIcc.val_cut,Chart.d]
  linarith [c.supermod X hx (hu i) hb,
    c.supermod X hx (c.reg_inf (hu i) hb) ha]

omit [CutOK L] in
public lemma get_between (ga : c.deg a = d.deg a) (gb : c.deg b = d.deg b)
    (x : RankIcc le) (g : d.reg x.val) :
    ∃ v : ℕ → RankIcc le, (∀ i, c.reg (v i).val) ∧
      Tendsto (fun i => rdist (v i).val x.val) f (𝓝 0) ∧
      ∀ X, Tendsto (fun i => c.d X (v i).val) f (𝓝 (d.d X x.val)) := by
  obtain ⟨v,hv,t,k⟩ := h.clamp le ha hb x g
  have r X (hx : X ∈ tests ι) :
      Tendsto (fun i => c.d X (v i).val) f (𝓝 (d.d X x.val)) :=
    Ceiling.tendsto (h.upper X hx _ g _ hv t) (by
      simpa [Chart.d, ga,gb] using k X hx)
  refine ⟨v,hv,t,fun X => ?_⟩
  obtain ⟨Y,hy,Z,hz,rfl⟩ := (tests_cone ι).exists_sub X
  simpa [Chart.d] using (r Y hy).sub (r Z hz)

public lemma slice (ga : c.deg a = d.deg a) (gb : c.deg b = d.deg b) :
    Seal f (c.slice le ha hb) (d.slice le (h.reg ha) (h.reg hb)) where
  reg g := h.reg g
  total := by
    change c.deg b - c.deg a = _
    rw [ga,gb]; rfl
  upper X hx x g v hv t := by
    simp only [RankIcc.rdist_eq_val] at t
    exact Ceiling.sub (h.upper X hx x.val g _ hv t)
      (show Tendsto (fun _ => c.d X a) f (𝓝 (d.d X a)) by simp [Chart.d,ga,tendsto_const_nhds])
  get x g := by
    obtain ⟨v,hv,t,r⟩ := h.get_between le ha hb ga gb x g
    exact ⟨v,hv,by simpa [RankIcc.rdist_eq_val],fun X =>
      (r X).sub (show Tendsto (fun _ => c.d X a) f (𝓝 (d.d X a)) by simp [Chart.d,ga,tendsto_const_nhds])⟩

public lemma cell_bounds [f.NeBot] {X} (hx : X ∈ tests ι) (t : ℝ) :
    cellProfit d.reg (d.d X) le t - cellProfit c.reg (c.d X) le t ∈
      Set.Icc (c.d X a - d.d X a) (d.d X b - c.d X b) := by
  have c' := (c.slice le ha hb).raw hx
  have d' := (d.slice le (h.reg ha) (h.reg hb)).raw hx
  constructor
  · rw [le_sub_comm]
    apply c'.profit_le
    intro x g
    have i : d.d X x.val - d.d X a - t*rk x ≤ cellProfit d.reg (d.d X) le t :=
      d'.net_le (h.reg (x := x.val) g) t
    change c.d X x.val - c.d X a - _ ≤ _
    linarith [h.le hx (x := x.val) g]
  · rw [sub_le_iff_le_add]
    apply d'.profit_le
    intro x g
    obtain ⟨v,hv,u,r⟩ := h.clamp le ha hb x g
    have lim : Tendsto v f (𝓝 x) :=
      tendsto_iff_dist_tendsto_zero.mpr (by simpa [dist_eq_rdist,RankIcc.rdist_eq_val])
    have b := (r X hx).le
      ((tendsto_const_nhds (x := -c.d X a)).sub
        (((continuous_rk.tendsto _).comp lim).const_mul t) |>.sub_const
        (cellProfit c.reg (c.d X) le t))
      (.of_forall fun i => by
        dsimp
        have j : c.d X (v i).val - c.d X a - t*rk (v i) ≤ cellProfit c.reg (c.d X) le t :=
          c'.net_le (hv i) t
        linarith)
    change d.d X x.val - d.d X a - _ ≤ _
    linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal
