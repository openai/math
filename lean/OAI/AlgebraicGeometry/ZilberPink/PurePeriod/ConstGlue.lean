module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DeckAction
import Mathlib.Tactic.Abel

/-!
# Gluing up to constants

On a simply connected space. Directly via the prior Čech dictionary
(see credits there including prior voltage adaptation).
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open Set Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds SurfaceEnergy.MetricVelocity

lemma const_glue {X A : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [T2Space X] [SimplyConnectedSpace X] [AddCommGroup A] (P : (X → A) → X → Prop)
    (shift : ∀ f g x c, P f x → (∀ᶠ y in 𝓝 x, g y = f y + c) → P g x)
    (agree : ∀ f g x, (∀ᶠ y in 𝓝 x, P f y ∧ P g y) →
      ∀ᶠ y in 𝓝 x, f y - g y = f x - g x)
    (exists_local : ∀ x, ∃ f, ∀ᶠ y in 𝓝 x, P f y) :
    ∃ f, ∀ x, P f x := by
  choose F hF using exists_local
  let U i := interior {y | P (F i) y}
  have mem i : i ∈ U i := mem_interior_iff_mem_nhds.mpr (hF i)
  have ok i x (h : x ∈ U i) : ∀ᶠ y in 𝓝 x, P (F i) y := mem_interior_iff_mem_nhds.mp h
  let θ i j x := Multiplicative.ofAdd (F i x - F j x)
  have coc : Cech.Cocycle U θ := {
    op _ := isOpen_interior
    cov x := ⟨x,mem x⟩
    self := by simp [θ]
    trans := fun i j k x _ _ _ => congrArg Multiplicative.ofAdd
      (by show (F j x - F k x) + (F i x - F j x) = F i x - F k x; abel)
    lc := fun i j x a b =>
      (agree _ _ x ((ok i x a).and (ok j x b))).mono fun _ => congrArg Multiplicative.ofAdd
  }
  have reg : SurfaceMetric.Reg (@id X) := {
    connected := inferInstance
    surj := Function.surjective_id
    cover := fun x => ((Homeomorph.refl X).isClosedMap).isEvenlyCovered_of_openPartialHomeomorph
      (finite_singleton x) (fun _ _ => ⟨.refl X,trivial,rfl⟩)
    transitive := fun _ _ e => ⟨1,e⟩
  }
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨_,b,c,_⟩ := (Cech.dictionary reg).align coc (x₀ := x₀) (mem x₀)
  refine ⟨fun x => F x x + Multiplicative.toAdd (b x x), fun x =>
    shift (F x) _ x (Multiplicative.toAdd (b x x)) (hF x).self_of_nhds ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (mem x), c.lc (x := x) (mem x)] with y h e
  rw [← c.change (x := y) h (mem y),e]
  change F y y + (F x y - F y y + Multiplicative.toAdd (b x x)) = _
  abel

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
