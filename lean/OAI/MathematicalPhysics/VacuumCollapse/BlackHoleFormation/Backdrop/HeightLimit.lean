module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.BackdropLimit
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KerrHorizonAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusParams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.VIBackdropCompare
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Late translates of the height function
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop

set_option autoImplicit false

open Filter Topology

open SmoothBranching
open Kerr

variable {ι : Type*} {l : Filter ι} {d : ι → Backdrop} {C δ : ℝ} {k : ℕ}
variable (hd : ∀ᶠ i in l, (d i).Valid k δ)
variable (hg : ∀ᶠ i in l, (d i).h.Good (d i).g (d i).m C)
variable {p : V 4} (hp : ‖p‖ < 1/100)
variable (hf : Tendsto (fun i => (d i).m.final) l (𝓝 p))
variable {u : ι → ℝ × V 3} (ht : Tendsto (fun i => (u i).1) l atTop)
include hd hg hp hf ht

/-- Even allowing arbitrary angular translations (the height is extended). -/
public lemma limit_height (x : ℝ × V 3) :
    TendsCAt 30 l (fun i y => (d i).h (y + u i)) (fun _ => Model.xPlus p) x := by
  let L := l ×ˢ 𝓝 x
  let t := fun z : ι × (ℝ × V 3) => (z.2 + u z.1).1
  have hs : Tendsto t L atTop :=
    (continuous_fst.continuousAt.tendsto.comp tendsto_snd).add_atTop (ht.comp tendsto_fst)
  have hD : ∀ᶠ z in L, (d z.1).Valid k δ := tendsto_fst.eventually hd
  have he : Tendsto (fun z => C * (d z.1).m.env (t z)) L (𝓝 0) := by
    simpa only [mul_zero] using ((limit_env hD hs).const_mul C)
  let a := fun z : ι × (ℝ × V 3) => Model.xPlus ((d z.1).m.path (t z))
  have ha : Tendsto a L (𝓝 (Model.xPlus p)) :=
    (Model.contDiffAt_xPlus hp).continuousAt.tendsto.comp
      (limit_path hD hs (hf.comp tendsto_fst))
  refine TendsCAt.of_compare (k := 30) (tendsCAt_const ha) he ?_
  filter_upwards [hs.eventually (eventually_gt_atTop (-0.01)), tendsto_fst.eventually hg]
    with z hz h
  exact ⟨(h.cd hz).comp (f := fun y => y + u z.1) z.2 (contDiffAt_id.add contDiffAt_const),
    (jnorm_comp_add_right _ (fun y => (d z.1).h y - a z) _ _).trans_le (h.jet hz)⟩

public lemma tendsto_height :
    Tendsto (fun i => (d i).h (u i)) l (𝓝 (Model.xPlus p)) := by
  simpa only [zero_add] using (limit_height hd hg hp hf ht 0).tendsto_apply tendsto_const_nhds

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop
