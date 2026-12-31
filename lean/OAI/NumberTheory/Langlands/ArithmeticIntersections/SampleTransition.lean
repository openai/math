module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Transition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SampleProjection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeSampleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSparse

/-!
# Compatibility of germs under straight transitions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

open ArithmeticIntersections

open Function TimeGroup Topology

variable {R : Arith} {P : PrimePlaces R}
  {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {s : Sample P G} {t : Sample P H}
  {A : R.Bundle} {X : A.Cut}
variable [CompactSpace G] [CompactSpace H] [T2Space H]
  {m : PrimeMotion P G} {n : PrimeMotion P H} {f : G →ₜ* H}

open Filter

theorem ReturnGerm.tendsto_cosparse (γ : ReturnGerm P) :
    Tendsto (fun i => i.2.1) γ.filter cosparse := by
  intro u hu
  show ∀ᶠ i in γ.filter, i.2.1 ∈ u
  exact (γ.avoid_sparse (mem_cosparse.mp hu)).mono fun _ => not_not.mp

theorem ReturnGerm.theta_map (γ : ReturnGerm P)
    (h : ∀ᶠ p in cosparse, ∀ e, f (s.h p e) = t.h p e) :
    TimeGroup.map f (γ.theta s) = γ.theta t := by
  refine tendsto_nhds_unique ?_ (γ.tendsto_theta t)
  refine (((map_continuous _).tendsto _).comp (γ.tendsto_theta s)).congr' ?_
  filter_upwards [γ.tendsto_cosparse.eventually h] with i hi
  exact Prod.ext rfl (hi _)

namespace PrimeMotion.Transition

omit [CompactSpace G] [CompactSpace H] [T2Space H] in
theorem event_map (h : m.Transition n (TimeGroup.map f)) :
    ∀ᶠ p in cosparse, ∀ e, f (m.h p e) = n.h p e := by
  filter_upwards [h.event] with p hp e
  have := congrArg Prod.snd (hp e)
  exact this

theorem theta_map (h : m.Transition n (TimeGroup.map f)) (γ : ReturnGerm P) :
    TimeGroup.map f (γ.theta m.sample) = γ.theta n.sample :=
  γ.theta_map h.event_map

theorem projects (h : m.Transition n (TimeGroup.map f)) (hf : Surjective f)
    (hm : m.retained ∈ cosparse) (hn : n.retained ∈ cosparse) :
    m.sample.Projects n.sample f where
  surjective := hf
  selected γ := iff_of_true (m.selected_of_sparse hm γ) (n.selected_of_sparse hn γ)
  theta := h.theta_map

end PrimeMotion.Transition
end OAI.NumberTheory.Langlands.ArithmeticIntersections
