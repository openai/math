module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.KID
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintRadial

/-!
# Openness of splice witnesses

As in the convergence argument for the centers (`GaugeProof`), the annular
witness persists under C² perturbations. Hence we may also keep one in a
Wide neighborhood.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch

set_option autoImplicit false
public section
open SmoothBranching.Extensions

open _root_.Filter Set Constraint
open scoped Matrix.Norms.Elementwise Topology

theorem SpliceWitness.stable [KID_API] {ι : Type} {l : Filter ι} {d : Data} {v : ι → Data}
    (h : SpliceWitness d) (hd : d.SmoothVac) (hv : ∀ᶠ i in l, (v i).SmoothVac)
    (ht : ∀ x, TendsCAt 2 l v d x) :
    ∀ᶠ i in l, SpliceWitness (v i) := by
  obtain ⟨W, hn, ho, hw, h⟩ := h
  let U : Set (V 3) := rad ⁻¹' Ioo 0.131 0.132
  have hs : W ⊆ U := fun x => hw x
  have hc : IsPreconnected U := isPreconnected_Ioo.preimage_rad (by decide)
  have ho' : IsOpen U := isOpen_Ioo.preimage continuous_rad
  have hs' := KID_API.stable ho' hc
    (fun x _ => ⟨(ht x).contDiffAt, (hd.vac x).pos⟩) ho hn hs h tendsto_const_nhds
    (fun x _ => ht x) (hv.mono fun i hi x _ =>
      ⟨hi.cd.contDiffAt.of_le (by decide), (hi.vac x).pos⟩)
  exact hs'.mono (fun i hi => ⟨U, hn.mono hs, ho', fun _ => id, hi⟩)

theorem witness_open [KID_API] [WideAPI] {j : ℕ} (hj : 6 ≤ j) :
    WideOpen j {d | Wide j d ∧ SpliceWitness d} where
  wide _ hd := hd.1
  isOpen d hd := by
    obtain ⟨hw,h⟩ := hd
    obtain ⟨ε, _, he, ht⟩ :=
      exists_seq_strictAnti_tendsto' (show (0 : ENNReal) < 1 from zero_lt_one)
    by_contra! hn
    choose v hv close bad using fun n => hn (ε n) (he n).1
    have tends : ∀ x, TendsCAt 2 atTop v d x := by
      apply WideAPI.tends (k := 2) (c := fun _ => d)
      · exact fun _ => (hw.contDiff 2).contDiffAt.tendsCAt
      · exact .of_forall fun n => ((hv n).contDiff _).sub (hw.contDiff _)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
          (fun _ => zero_le) (fun n => (WideAPI.mono hj _).trans (close n).le)
    obtain ⟨n, hn⟩ := (h.stable hw.toSmoothVac
      (.of_forall fun n => (hv n).toSmoothVac) tends).exists
    exact bad n ⟨hv n, hn⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch
