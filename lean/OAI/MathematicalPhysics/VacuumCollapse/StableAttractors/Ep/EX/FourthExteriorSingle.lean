module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyNoTop

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Quiet

/-!
# Local wave operator: periods and support propagation

For EXBand and the slow solver, using `Fourth.Twin.single` notation.

Besides translation equivariance, we formulate support descent
for second-order wave solutions that are homogeneous in a neighborhood
(or bottom one-sided neighborhood). In both settings we use finite speed
arguments expelling support minima of a temporal height.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX

set_option autoImplicit false

open Wave Fourth.Twin Set Filter
open scoped Topology

abbrev Field4 (ι : Type) := X 4 → ι → ℝ

variable {ι : Type} [Fintype ι]

/-- The operator commutes with translation by a period. -/
theorem single_translate {L : LinearEq ι} {v : X 4} (hp : Function.Periodic L v)
    (u : Field4 ι) (x : X 4) :
    single L (fun y => u (y + v)) x = single L u (x + v) := by
  unfold single Coeff.acc Coeff.vel WP.vel jet
  simp only [pds_comp_add_right, pd_comp_add_right, hp x]

theorem single_period {L : LinearEq ι} {u : Field4 ι} {v : X 4}
    (hL : Function.Periodic L v) (hu : Function.Periodic u v) :
    Function.Periodic (single L u) v := by
  intro x
  rw [← single_translate hL, funext hu]

/-- Regular hyperbolicity at a point. -/
@[expose] def Hyper (L : LinearEq ι) (x : X 4) : Prop :=
  CAt 1 L x ∧ (L x).p.Good

/-- Homogeneous solution. -/
@[expose] def Hom (L : LinearEq ι) (u : Field4 ι) (x : X 4) : Prop :=
  Hyper L x ∧ CAt 2 u x ∧ single L u x = 0

variable {L : LinearEq ι} {u : Field4 ι} {x : X 4}

private lemma quiet {D : Set (X 4)} (he : ∀ y ∈ D, Hom L u y) :
    Energy.Quiet L.prin u (pd 0 u) D :=
  Energy.Quiet.of_linear (A := L)
    ⟨fun y hy => (he y hy).1.1.fst, fun y hy => (he y hy).1.2⟩
    (fun y hy => (he y hy).1.1.snd.continuousAt.continuousWithinAt)
    (fun y hy => (he y hy).2.1)
    (fun y hy => sub_eq_zero.mp (he y hy).2.2)

/-- Where the equation is homogeneous, one can go backwards in the support. -/
lemma descends (hx : x ∈ tsupport u)
    (he : ∀ᶠ y in 𝓝 x, Hom L u y) :
    Descends (L x).p.metric (tsupport u) x := by
  refine Energy.descends_wave (p := L.prin) (mem_univ x)
    (.of_mem univ_mem) ⟨{y | Hom L u y}, mem_nhdsWithin_of_mem_nhds he,
      quiet fun _ => id⟩ ?_ ?_
  · rw [nhdsWithin_univ]
    intro h
    apply (show x ∉ tsupport u from ?_) hx
    rw [notMem_tsupport_iff_eventuallyEq]
    exact h.mono fun y hy => congrFun hy none
  · refine Eventually.of_forall fun y hy => ?_
    have e := notMem_tsupport_iff_eventuallyEq.mp hy
    exact ⟨e.eq_of_nhds, (pd_congr _ e).trans (pd_const _ _)⟩

/-- At a bottom point with zero-data neighborhood on the slice, no
future support even accumulates. -/
lemma off_bottom
    (he : ∀ᶠ y in 𝓝 x, x 0 ≤ y 0 → Hom L u y)
    (hz : ∀ᶠ y in 𝓝 x, y 0 = x 0 → Wave.jet u (pd 0 u) y = 0) :
    x ∉ closure {y : X 4 | x 0 < y 0 ∧ y ∈ tsupport u} := by
  let D := {y : X 4 | x 0 ≤ y 0}
  have e : ∀ᶠ y in 𝓝[D] x, Hom L u y :=
    eventually_nhdsWithin_iff.mpr he
  have h := Energy.bottom_wave (p := L.prin) (show x ∈ D from le_refl (x 0))
    ⟨univ, .of_mem univ_mem, Eventually.of_forall fun y =>
      ⟨fun h => ⟨trivial, h⟩, And.right⟩⟩
    ⟨{y | Hom L u y}, e, quiet fun _ => id⟩ (hz.filter_mono nhdsWithin_le_nhds)
  apply mem_closure_iff_frequently.not.mpr
  apply not_frequently.mpr
  filter_upwards [(eventually_nhdsWithin_iff.mp h).eventually_nhds] with y hy
  rintro ⟨ht, hs⟩
  have : y ∉ tsupport u := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hy, (continuous_apply 0).continuousAt.eventually (lt_mem_nhds ht)]
      with z hz ht'
    exact congrFun (hz (le_of_lt ht')) none
  exact this hs

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX
