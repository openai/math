module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.License
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Cell
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Safe
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

open Stabilization

/-! # Tighten the footprint -/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Hb SmoothBranching.Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise
open Stabilization.Branching.Cal SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Cyl Stabilization.Branching.Cyl SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable [SiteCore] [HeaderFace] [MarkAPI] [CellAPI]

lemma tighten {φ : Farm} {s : Site} {r} (h : Header φ r s.shell)
    (hs : s.program.source = s.shell.red 0)
    {k : MarkKit} {j : Job} {m z} (hm : 1 ≤ m)
    (hb : k.Built j m (aperture s.shell) s.i z s.program)
    {δ : Hy ℝ} (ht : Near (𝓝 0) δ) (hp : Ev (0 < δ))
    {g : Hy Met} (hg : TendsMetric j (1 + j.loss) enclosure uf @g s.i)
    (hd : TendsCOn (↑(1 + j.loss) : ℕ∞ω) uf (fun _ => δ⁻¹ • (g - s.i)) 0 enclosure)
    {u : Hy (Knob → ℝ)} (ha : Ev (k.Accepts j enclosure g u 0)) :
    Ev (k.Accepts j (enclosure ∩ {y | s.shell.sheet.gap y < δ}) g u 0) := by
  have hw := hb.works.of_le hm
  have hb₀ : k.Accepts j enclosure s.i z 0 := hb.mounted.accepts
  have := j.loss_bound
  obtain ⟨G,hz,he,hpnt⟩ := plotted (by omega) hg hp hd

  -- Safety for the source.
  have hq t : s.shell.sheet.gap (Frame.point s.i k.seed t) = 0 := by
    rw [hb.seed,hs]
    exact red_gap h t
  have hf := source_safe hw hb₀ (hb.mounted.represents.source.trans hb.seed.symm) hq
    (fun t => (h.setting.valid.radGraph_reg.cd_gap_zero trivial (hq t)).of_le (by norm_num))
    hz (hpnt.mono interior_subset) ht hp

  -- Persistence on the fixed strict footprint.
  have hr : Ev (∀ x ∈ j.c.sockets,
      (k.reader x).within (k.socketCell j (G δ) x) j.P (G δ) x.side (vault s.shell)) := by
    have hx := MarkAPI.detune_plot (g₀ := fun _ => s.i) hw hb₀.bridges
      (fun _ hy => (hpnt.plot _ (interior_subset hy)).of_le (by norm_cast; omega))
    refine (Finset.eventually_all _).mpr fun x hx' => ?_
    have hn := hw.job.valid.socket_bridge hx'
    exact (tendsto_id.prodMk ht).eventually
      ((hx.cell _ hn).readerPlot (U := vault s.shell) (G₀ := fun _ => s.i)
        (by omega) (hb₀.valid.cell _ hn)
        (fun y hy => (hpnt.plot y hy.1).of_le (by norm_cast; omega))
        (hb₀.reader _ hx') (hb.guard _ hx')).within

  filter_upwards [hp,he,hf,hr,ha] with _ hp he hf hr ha
  rw [he] at hf hr
  have hv : vault s.shell ⊆ interior (enclosure ∩ {y | s.shell.sheet.gap y < δ}) :=
    fun _ hy => by
      refine interior_mono ?_ (vault_mem h hy.2)
      exact fun _ h => ⟨h.1,h.2.trans hp⟩
  refine ⟨⟨ha.bridges.pass, fun n hn => (hb.keep n hn).trans hv⟩, fun f hd => ?_,
    ha.reader, fun x hx y hy => ?_, ha.valid⟩
  · obtain ⟨ht,hw⟩ := hf f hd
    rw [interior_inter]
    exact ⟨⟨ht.lives, fun t h => ⟨(ha.safe f hd).1.mem t h,ht.mem t h⟩⟩, hw⟩
  · have ht := hr x hx y hy
    exact ⟨ht.lives, fun t h => hv (ht.mem t h)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass
