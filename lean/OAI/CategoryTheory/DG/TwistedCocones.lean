import OAI.CategoryTheory.DG.ExactModuleFunctors
import OAI.CategoryTheory.DG.Transposition

/-!
Regrading the algebra and module diagrams transports the derived equivalence induced by a module
cocone.
-/

/-! ## Twisted coaction -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open CofiberCalculus StableAbelian

variable {V : Type} {B : AlgebraDiagram V DG.DGCat} {K : AlgebraRep B}
  {F : ModuleDiagram B} {Z : DG.DGCat}
  {C : ModuleCocone K F Z}

theorem DGModule.shiftQ_exactCocontinuous (A : DG.DGCat) (s : ℤ) :
    ExactCocontinuous (shiftQFunctor A s) :=
  ⟨homotopical_shiftQ A s, preservesSES_of_preserves _, sums_of_preserves _⟩

theorem SegalRep.twist_exactSums {loose : Bool} (K : AlgebraRep B) (F : ModuleDiagram B loose)
    (e : V → ℤ) :
    ExactSums (twist K F e) :=
  exactSums_lift (F := ModuleRep.twisting K F e)
    (ModuleRep.exactCocontinuous_of_ev (fun x => (ModuleRep.exactCocontinuous_ev K F x).comp
          (DGModule.shiftQ_exactCocontinuous _ (e x.initial)))) _

namespace CofiberCalculus

variable {R : Type*} {S : Type*} {T : Type*} [Category* R] [Category* S] [Category* T]
    [_root_.CategoryTheory.Preadditive R] [_root_.CategoryTheory.Preadditive S]
      [_root_.CategoryTheory.Preadditive T]
    [CofiberCalculus R] [CofiberCalculus S] [CofiberCalculus T]

structure ExactEquivalence (H : R ⥤ S) : Prop where
  exactSums : ExactSums H
  equivalence : H.IsEquivalence

namespace ExactEquivalence
variable {H H' : R ⥤ S} {G : S ⥤ T}

theorem comp (h : ExactEquivalence H) (g : ExactEquivalence G) :
    ExactEquivalence (H ⋙ G) :=
  ⟨h.exactSums.comp g.exactSums, by
    have := h.equivalence; have := g.equivalence
    infer_instance⟩

theorem iso (h : ExactEquivalence H) (e : H ≅ H') : ExactEquivalence H' :=
  have := h.equivalence
  ⟨h.exactSums.iso e, Functor.isEquivalence_of_iso e⟩

theorem iso_iff (e : H ≅ H') : ExactEquivalence H ↔ ExactEquivalence H' :=
  ⟨(·.iso e), (·.iso e.symm)⟩

theorem comp_iff [UniqueCofibers T] (g : ExactEquivalence G) :
    ExactEquivalence (H ⋙ G) ↔ ExactEquivalence H := by
  have := g.equivalence
  refine ⟨fun h => ?_, (·.comp g)⟩
  have := h.equivalence
  exact ⟨g.exactSums.cancel h.exactSums, Functor.isEquivalence_of_comp_right H G⟩

end ExactEquivalence

end CofiberCalculus

theorem ModuleCocone.IsDerivedEquivalence.twistedLift_equivalence (h : C.IsDerivedEquivalence)
    (e : V → ℤ) :
    ExactEquivalence (h.toLiftsToSegalRep.twistedLift e) :=
  ExactEquivalence.comp ⟨h.toLiftsToSegalRep.exactSums, h.equivalence⟩
    ⟨SegalRep.twist_exactSums K F e, by infer_instance⟩

open TotalRepOver

theorem AlgebraRep.segal_weakEq {L : AlgebraRep B} {w : K ⟶ L} (hw : WeakEq w) :
    K.Segal ↔ L.Segal := by
  refine ⟨fun h => ?_, fun h => h.of_quasi (c := w) hw⟩
  have q := (AlgebraRep.Map.quasi_iff w).mp hw
  rw [AlgebraRep.segal_iff] at h ⊢
  intro x l r p
  have g : FiberQuasi (w.total.app x ≫ L.total.split p) := by
    rw [w.total.maps.split p]
    exact (h p).comp ((q l).tensor (q r))
  exact (WeakEq.right (hw x)).mp g

theorem AlgebraRep.Segal.along {L : AlgebraRep B} (h : K.Segal) (p : WeakZigzag K L) : L.Segal := by
  induction p with
  | refl => exact h
  | fwd _ w ih => exact (segal_weakEq w).mp ih
  | bwd _ w ih => exact (segal_weakEq w).mpr ih

end

end OAI.CategoryTheory.DG
