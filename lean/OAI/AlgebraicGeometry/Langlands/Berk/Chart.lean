module

public import OAI.AlgebraicGeometry.Langlands.Berk.Curves
import OAI.NumberTheory.Langlands.Study.Transition.Study
import OAI.AlgebraicGeometry.Langlands.Berk.Levels
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Every chart has admissible study

Given the curves theorem, a good chart exists at each point (interior).
Transport across the transition. In particular one may use a larger chart
if available: the homeomorphism need only respect harmonic and classical
structure.
-/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.AlgebraicGeometry.Langlands.Berk.Chart

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A]
variable (c d : Chart K A)

private theorem map_shift {a} (ha : BLine.pt a ∈ c.e.source)
    (had : c.e (BLine.pt a) ∈ d.e.target) :
    BLine.pt (d.coord (c.point a)) = d.e.symm (c.e (BLine.pt a)) := by
  rw [c.map_pt ha] at had ⊢
  exact (d.symm_pt had).symm

variable [IsAlgClosed K]

private theorem reg_coord {x : BLine K} (hx : x ∈ c.e.source) {f : K → K}
    (hf : f ∈ c.study.germ x) : RegAt (c.e x) (f ∘ c.coord) :=
  (c.reg_iff hx).mpr (c.study.germ_congr hx hf <|
    (c.source_cn hx).mono fun _ ha => congrArg f (c.coord_point ha).symm)

/-- The spot condition holds in the first chart when it holds in the
second. -/
theorem spot_of {x} (hx : x ∈ c.e.source) (hd : c.e x ∈ d.e.target)
    (hs : d.study.Spot (d.e.symm (c.e x))) : c.study.Spot x := by
  let t : c.study.Transition d.study := {
    e := c.e.trans d.e.symm
    source := by rw [c.e.trans_source]; exact inter_subset_left
    target := by rw [c.e.trans_target]; exact inter_subset_left
    shift := d.coord ∘ c.point
    back := c.coord ∘ d.point
    pt_shift := by rw [c.e.trans_source]; exact fun h => map_shift c d h.1 h.2
    pt_back := by rw [c.e.trans_target]; exact fun h => map_shift d c h.1 h.2
    harm := by
      intro y u hy hu
      rw [c.e.trans_target] at hy
      apply (d.harm_iff (u := u ∘ c.coord) hy.1).mp
      have hc : d.e y ∈ c.e.target := hy.2
      apply (c.harm_iff' hc).mpr
      exact hu.congr ((c.source_cn (c.e.map_target hc)).mono fun _ ha =>
        congrArg u (c.coord_point ha).symm)
    reg := by
      intro y f hy hf
      rw [c.e.trans_source] at hy
      have h : c.e y ∈ d.e.target := hy.2
      apply (d.reg_iff (f := f ∘ c.coord) (d.e.map_target h)).mp
      rw [d.e.right_inv h]
      exact reg_coord c hy.1 hf
    reg_back := by
      intro y f hy hf
      rw [c.e.trans_source] at hy
      have h : c.e y ∈ d.e.target := hy.2
      apply (c.reg_iff (f := f ∘ d.coord) hy.1).mp
      rw [← d.e.right_inv h]
      exact reg_coord d (d.e.map_target h) hf }
  refine t.spot ?_ hs
  change x ∈ (c.e.trans d.e.symm).source
  rw [c.e.trans_source]
  exact ⟨hx, hd⟩

/-- Admissibility is automatic for any chart on a curve if good
charts exist locally as in the curves theorem. -/
theorem admissible [Curves K] (hA : IsCurve A) : c.study.Admissible := by
  intro x hx
  have hi : c.e x ∈ inner K A := Covered.mem_inner ⟨c, c.e.map_source hx⟩
  obtain ⟨d, hd, hs⟩ := Curves.chart hA hi
  exact c.spot_of d hx hd (hs _ (d.e.map_target hd))

end OAI.AlgebraicGeometry.Langlands.Berk.Chart
