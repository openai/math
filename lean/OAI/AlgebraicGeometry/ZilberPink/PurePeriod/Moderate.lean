module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FrameCover
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Atlas
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SectorApproach

/-!
# Moderate growth in semialgebraic families
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG Geo
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}
variable {Y : Type} [SACoord Y] {k : Y → s.D}
  {u : Ultrafilter Y} {r : Y → ℝ} {U : Set C.T}
variable [TopologicalSpace Y] [SASpace univ Y]
variable {e : C.T → Matrix s.n s.n ℂ}
private lemma sweep_frame (br : HasHeckeForms V) (h : C.projModel.Sweep U (C.p ∘ k) r)
    (inter : U ⊆ range C.u) (ck : Continuous k)
    (he : ∀ x ∈ U, C.AF e x) (u : Ultrafilter Y) :
    Soft u r (fun y => C.mark e (k y)) ∧ Soft u r (fun y => (C.mark e (k y))⁻¹) := by
  let q y := C.p (k y)
  let x := (u.map q).lim
  have t : Tendsto q u (𝓝 x) := (u.map q).le_nhds_lim
  have : NeBot (comap q (𝓝 x)) := NeBot.mono inferInstance t.le_comap
  have a : Tendsto k u (C.above x) := C.tendsto_iff.mpr t
  have b := sweep_radius h inter ck t
  obtain ⟨f,hf⟩ := C.af br x
  change C.projModel.Sweep U q r at h
  have tow : Soft u r (fun y => (f (q y))⁻¹ * e (q y)) :=
    .matrix fun i j => (h.approach (hf.eventually.mono fun _ k hy =>
      (k.ratio (he _ hy)).entry i j)).1.mono t.le_comap
  have fr : Soft u r (fun y => (e (q y))⁻¹ * f (q y)) :=
    .matrix fun i j => (h.approach (hf.eventually.mono fun _ k hy =>
      ((he _ hy).ratio k).entry i j)).1.mono t.le_comap
  have ev := t.eventually (hf.eventually.filter_mono nhds_le_znhds)
  constructor
  · refine ((hf.frame.boundaryFrame.soft.pull a b).mul tow).congr ?_
    filter_upwards [ev] with y g
    rw [mark, mul_assoc, mir g.unit, mark]
  · refine (fr.mul (hf.frame.boundaryFrame.soft_inv.pull a b)).congr ?_
    filter_upwards [ev] with y g
    rw [mark,Matrix.mul_inv_rev,mul_assoc,mir g.unit,mark,Matrix.mul_inv_rev]

lemma moderate (br : HasHeckeForms V) (o : ZO U)
    (chart : ∃ i, ∀ x ∈ U, C.projModel.v x i ≠ 0)
    (h : ∀ x ∈ U, C.AF e x) :
    C.Moderate U (C.mark e) := by
  intro Y _ _ _ k ck mem r ge reg
  obtain ⟨i,hi⟩ := chart
  have w : C.projModel.Sweep (U ∩ range C.u) (C.p ∘ k) r :=
    ⟨o.inter C.openImm.zo_range,⟨i,fun _ hx => hi _ hx.1⟩,
      fun y => ⟨mem y,C.p_mem _⟩,
      fun m => ⟨(reg _ m).1,(Soft.top_iff ge).mpr (reg _ m).2⟩⟩
  have p := sweep_frame br w inter_subset_right ck (fun _ hx => h _ hx.1)
  obtain ⟨N,b⟩ := Soft.both (l := ⊤) (.ultra fun u _ => (p u).1)
    (.ultra fun u _ => (p u).2)
  exact ⟨N,fun y => by simpa only [Soft.cap_of_ge (ge y)] using eventually_top.mp b y⟩

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
