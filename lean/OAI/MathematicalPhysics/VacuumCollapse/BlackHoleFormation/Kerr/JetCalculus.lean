module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetBasic

/-!
# Differentiating fields

Since zones are closures of open sets, agreement of smooth representatives locally
on the zone implies agreement of derivatives there. So derivatives can be taken via
any representative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {z : Zone} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Zone

variable [UIdx]

lemma fderiv_unique (x : z.Loc) {f g : V 4 → E} (hf : ContinuousAt (fderiv ℝ f) x.val)
    (hg : ContinuousAt (fderiv ℝ g) x.val) (h : f =ᶠ[𝓝[z.set] x.val] g) :
    fderiv ℝ f x.val = fderiv ℝ g x.val := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (z.dense x.property)
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[interior z.set] x.val)
    hf.continuousWithinAt hg.continuousWithinAt ?_
  have e : ∀ᶠ y in 𝓝 x.val, y ∈ (z.set : Set (V 4)) → f y = g y :=
    eventually_nhdsWithin_iff.mp h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr e)]
    with y hy ey
  apply EventuallyEq.fderiv_eq
  filter_upwards [mem_interior_iff_mem_nhds.mp hy, ey] with w hw he
  exact he hw

lemma Represents.eq_jac {f : Jet z E} {g : V 4 → E}
    (h : Represents f.run g) (x : z.Loc) :
    f.jac x = fderiv ℝ g x.val := by
  refine fderiv_unique x ((f.cd x).continuousAt_fderiv (by simp))
    ((h.cd x).continuousAt_fderiv (by simp)) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (f.rep_val ⟨y,hy⟩).trans (h.eq _).symm

lemma Represents.eq_D {f : Jet z E} {g : V 4 → E}
    (h : Represents f.run g) (Z : Jet z (V 4)) (x : z.Loc) :
    Jet.D Z f x = fderiv ℝ g x.val (Z x) :=
  DFunLike.congr_fun (h.eq_jac x) _

lemma Represents.jac {f : Jet z E} {g : V 4 → E} (h : Represents f.run g) :
    Represents f.jac.run (fderiv ℝ g) :=
  ⟨fun x => (h.cd x).fderiv_right_succ, fun x => (h.eq_jac x).symm⟩

lemma Represents.D {f : Jet z E} {g : V 4 → E}
    {Z : Jet z (V 4)} {X : V 4 → V 4} (h : Represents f.run g) (k : Represents Z.run X) :
    Represents (Jet.D Z f).run (fun y => fderiv ℝ g y (X y)) :=
  ⟨fun x => (h.jac.cd x).clm_apply (k.cd x), fun x => by rw [h.eq_D, k.eq]⟩

lemma Represents.P {f : Jet z E} {g : V 4 → E} (h : Represents f.run g) (i : Fin 4) :
    Represents (Jet.P i f).run (pd i g) :=
  h.D ⟨fun _ => contDiffAt_const, fun _ => rfl⟩

lemma Represents.Ps {f : Jet z E} {g : V 4 → E} (h : Represents f.run g) (l : List (Fin 4)) :
    Represents (Jet.Ps l f).run (pds l g) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.P i

end Zone

namespace Jet

variable [UIdx]

lemma represents_of {g : Hy (V 4 → E)} (h) : Zone.Represents (of z g h).run g :=
  ⟨h, fun _ => rfl⟩

lemma run_P (i : Fin 4) (f : Jet z E) (x : z.Loc) :
    P i f x = pd i f.rep x.val := rfl

lemma run_Ps (l : List (Fin 4)) (f : Jet z E) (x : z.Loc) :
    Ps l f x = pds l f.rep x.val :=
  ((f.represents.Ps l).eq x).symm

lemma continuous (f : Jet z E) : Continuous f.run :=
  f.continuousOn.domRestrict.congr (fun x => f.out_val x)

end Jet
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
