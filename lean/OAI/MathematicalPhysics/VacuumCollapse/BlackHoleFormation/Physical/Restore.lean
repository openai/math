module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Retain
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Tip
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Place

/-!
# Restoring the early + late computed region to the full development
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
public section

open SmoothBranching

open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

namespace Scene
variable (S : Scene)

structure Restore (f : News) : Prop extends S.Retain, S.Morning where
  vacuum : S.g.RicciFlat 40 S.R
  sourced : Sourced S.g S.dawn f

structure Restored (p : Place S.N) (f : News) : Prop
    extends S.Restore f, p.Good S.g S.R f where
  ghD : S.h.GH S.D
  ghR : S.g.GH S.R
  canvas : ∃ C ⊆ p.e '' S.dawn, p.g.Cauchy univ C
  after : ∀ x, ∃ y ∈ S.dawn, p.g.Causal univ (p.e y) x

lemma dawnR : S.dawn ⊆ S.R := fun _ hx => ⟨S.E0D hx.1.1, hx.2⟩

variable {S}

lemma Shape.openDawn (h : S.Shape) : IsOpen S.dawn := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hxA := h.E0A hx.1.1
  filter_upwards [h.regular.isOpen.mem_nhds (show x ∈ S.A ∩ S.W from ⟨hxA, hx.2⟩),
    h.nhds_notL hxA hx.1.2, eventually_nhdsWithin_iff.mp (h.nhdsE0 _ hx.1.1)] with _ hy hn he
  exact ⟨⟨he (hy.1.resolve_right hn), hn⟩, hy.2⟩

/-- Every boundary point inside the larger computation has a predecessor on
the early edge, so in particular can be signaled by all the pulses. -/
lemma Shape.reaches_frontier [PathTheory] [PushAPI] (h : S.Shape)
    {y} (hy : y ∈ (closure S.D ∩ S.A) \ S.D) :
    ∃ z ∈ S.CH, S.h.Causal S.A z y := by
  obtain ⟨z, ⟨hze, hzn⟩, hzy⟩ : ∃ z ∈ S.E \ S.E0, S.h.Causal S.A z y := by
    rcases hy.1.2 with he | hl
    · exact ⟨y, ⟨he, fun h0 => hy.2 (S.E0D h0)⟩, .refl (S.EA he)⟩
    · obtain ⟨z, hz, hzy⟩ := not_not.mp ((h.D_late hl).not.mp hy.2)
      exact ⟨z, ⟨hz.1.1, hz.2⟩, hzy.mono S.LA⟩
  -- Step slightly to the past at z to see that it too is on the boundary.
  refine ⟨z, ⟨⟨mem_closure_iff_frequently.mpr ?_, hze⟩, hzn⟩, hzy⟩
  refine (h.outflow.frequent (S.EA hze)).mono fun x hxz => ?_
  obtain ⟨_, hyD, hxy⟩ := ((mem_closure_iff_frequently.mp hy.1.1).and_eventually
    (eventually_nhdsWithin_iff.mp (h.outflow.eventually_right
      (h.outflow.pushUp.left hxz hzy)))).exists
  exact (S.D_early (h.pastE (hxz.causal h.goodOn) hze)).mp
    (h.pastD ((hxy (h.DA hyD)).causal h.goodOn) hyD)

end Scene

class RetainAPI : Prop where
  restore {S : Scene} {f : News} : S.Restore f → ∃ p : Place S.N, S.Restored p f

namespace Place.Good

variable {N : Mfd 4} {g : Lor N} {R : Set N} {f : News}
variable {p : Place N} (h : p.Good g R f)
include h

lemma regularM : p.g.Regular ∞ univ :=
  h.mg.choose_spec.toRegular

lemma goodM : p.g.GoodOn univ :=
  h.regularM.toGoodOn

lemma ghM [PathTheory] [LimitAPI] : p.g.GH univ :=
  h.mg.choose_spec.cauchy.gh h.goodM isOpen_univ

end Place.Good

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
