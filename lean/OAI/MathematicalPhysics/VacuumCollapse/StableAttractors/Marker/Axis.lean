module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Inlet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Smoothness of restrictions to the axis
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker

open scoped Accelerate

noncomputable section

set_option autoImplicit false

open Set Filter Topology Cyl Wedge PBH

/-- A continuous wedge-smooth function has smooth restriction to the
axis. For each finite order choose a regular part; equality on the
axis follows by continuity from equality in the inlet. -/
public theorem axis_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Drum} {I : Set ℝ} {w : ℋ (ℝ → ℝ)} {b : ℝ} {f : X 4 → E}
    (hd : D.Sound)
    (hf : Tail.WSmooth ordinary D I w b f)
    (hc : ∀ t ∈ I, ContinuousAt f (D.axis t)) {t : ℝ} (ht : I ∈ 𝓝 t) :
    CAt ⊤ (fun s => f (D.axis s)) t := by
  obtain ⟨a, ha⟩ := hf.split
  have d s := cove_near hd s hd.tail_pos
  refine contDiffAt_infty.mpr fun n => ?_
  have r : Ev (∀ s ∈ I, CAt n a (D.axis s)) :=
    Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hs =>
      (ha.regular _ (hs.mono fun h => ⟨h, (d s).self_of_nhds⟩)).uc n le_top
  obtain ⟨cur, hr, hb⟩ := (r.and ha.pure.below).exists
  have da : CAt n (fun s => a (D.axis s)) t :=
    (hr t (mem_of_mem_nhds ht)).chain (by unfold Drum.axis CAt; fun_prop)
  apply da.congr
  filter_upwards [eventually_eventually_nhds.mpr ht] with s hs
  have si := hs.self_of_nhds
  refine tendsto_nhds_unique ((hc s si).tendsto.mono_left (inlet_nhds (D := D)))
    (((hr s si).continuousAt.tendsto.mono_left inlet_nhds).congr' ?_)
  have time : ∀ᶠ x in 𝓝 (D.axis s), x 0 ∈ I :=
    ((continuous_apply 0).tendsto _).eventually hs
  unfold inlet
  filter_upwards [nhdsWithin_le_nhds ((d s).and time), self_mem_nhdsWithin] with x hx bay
  exact (sub_eq_zero.mp (hb x hx.2 hx.1 (bay_punct bay) (le_of_lt bay))).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker
