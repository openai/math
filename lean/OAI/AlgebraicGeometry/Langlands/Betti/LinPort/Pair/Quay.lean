module

public import OAI.AlgebraicGeometry.Langlands.Betti.LinPort.Linear
public import Mathlib.Topology.Separation.Hausdorff
import OAI.AlgebraicGeometry.Langlands.Betti.LinPort.Pier
import OAI.AlgebraicGeometry.Langlands.Betti.Port.Compact

/-! Compact MV criterion for external products. -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.LinPort.Pair

open EtaleTheory TopologicalSpace

variable {X K : Type} [TopologicalSpace X] [Field K]
  {P Q : LinPort X K} {R : LinCx K} (p : P.Pair Q R)

section

open Single FCx

lemma square {U V} (h : V ≤ U) :
    (route (Q.res h)).comp (meet (p.app U)).desc =
      (meet (p.app V)).desc.comp (P.prodRes R h) := by
  apply FCx.eq_tensor
  intro n i j e x y
  rw [Hom.comp,Hom.comp,LinearMap.comp_apply,LinearMap.comp_apply,
    FCx.Pair.desc_pure, prodRes, tensor_pure, FCx.Pair.desc_pure]
  exact p.nat h e x y

def stitch : (P.tensor R).Hom Q.port where
  app U := (meet (p.app U)).desc.cx
  nat h i x := by
    have e := congrArg (fun m => Hom.f m i x) (p.square h).symm
    simp only [Hom.comp] at e
    exact e

lemma stitch_iff (U) : (p.stitch.app U).QI ↔ GMod.Kunneth (p.app U).H := by
  rw [Single.meet_iff]; rfl

end

public lemma compact [T2Space X] [CompactSpace X]
    (g : P.port.Good) (h : Q.port.Good)
    (loc : ∀ U : Opens X, ∀ x ∈ U, ∃ V ≤ U, x ∈ V ∧ GMod.Kunneth (p.app V).H) :
    GMod.Kunneth (p.app ⊤).H := by
  rw [← stitch_iff]
  refine p.stitch.qi_compact (P.tensor_good R g) h fun x =>
    p.stitch.qiNear_of_basis fun U hx => ?_
  obtain ⟨V,a,b,c⟩ := loc U x (hx rfl)
  exact ⟨V,a,Set.singleton_subset_iff.mpr b,(p.stitch_iff V).mpr c⟩

end OAI.AlgebraicGeometry.Langlands.Betti.LinPort.Pair
