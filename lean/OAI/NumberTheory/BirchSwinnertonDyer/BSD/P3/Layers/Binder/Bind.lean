module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Binder.Stencil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Stage

/-!
# Binding stages to the Laurent diagram

Each panel and corresponding side comes from a stencil.
Compact/local evaluation factor through the same maps on all finite
representations.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Binder
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

open SharedCat BSDSpec.Laurent Impact BSDSpec.Laurent.Layers Common Raw Spec.Hub
open _root_.CochainComplex CochainComplex mappingFiber

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} (A : Atlas K S)

def sea : Stencil A (ModuleCat ℤ) where
  glob := select _ (CRep.ambientFunctor ℤ (ContinuousMonoidHom.id _))
  here v := select _ (CRep.ambientFunctor ℤ (A.ref.loc v))
  home := fun h => h.strict.ambient _ (fun _ _ h => h)
  there v := fun h => h.strict.ambient _ (A.ref.loc_injective v)
  total := select _ (CRep.ambientLocalFunctor ℤ S A.ref)
  places := A.ambientParts
  natural f := piComplex.map_π (fun v : SPlace K S => (f.hom.loc A.ref v).ambient (A.ref.loc v))
  localize := {
    app := fun M => M.obj.ambientLocMap A.ref
    naturality := fun _ _ f => CRep.ambientLocMap_naturality A.ref f.hom }
  atPlace M v := M.obj.ambientLocAt A.ref v
  projection _ := piComplex.lift_π _

variable {C : P4.Context} (D : Sheet C) (J : Finset ℝ)

def tree : Stencil A (Formal.PIP C) where
  glob := A.meroFunctorC .f D J
  here v := A.anyFunctorC .f D J v
  home := fun h => A.mero_isSESC .f D J h
  there v := fun h => A.any_isSESC .f D J v h
  total := A.placesFunctorC .f D J
  places := parts D A J
  natural f v := by
    dsimp only [parts, changeParts, Pages.Wide.leg]
    rw [A.placesMap_πC_assoc, A.toAny_naturalityC, Category.assoc]
  localize := {
    app := A.locC .f D J
    naturality := fun _ _ f => A.loc_naturalityC .f D J f }
  atPlace M v := expand D A J M v
  projection := expand_π D A J

-- The main defeq cost (compact coordinates), between the two sides:
-- Stencil.side versus the sides of Pages.Formal.eval. Comparing the *panel*
-- and *side* as bundles at this level avoids repeating these checks
-- on maps/components in all fields of Back.
def binding : Binding (diagram D A J) :=
  via (X := (sea A).side) (Y := (tree A D J).side)
    (diagram D A J) (sea A).back (tree A D J).back (Pages.Formal.eval A D J)
    (Stencil.merge (D.PWC .f) (sea A) (tree A D J) (Pages.Formal.eval A D J)
      (A.evalC .f D J) (fun v => A.anyEvalC .f D J v)
      (fun _ => rfl) (fun _ _ => rfl))

lemma grow (two : Provision.HasTwo S) (cmp : A.FComparison D J) :
    Layered (tableau two A.ref) (diagram D A J) J.card :=
  ⟨binding A D J, fun d hd hle =>
    (Pages.Formal.focus A D J cmp d (by omega) hle).stage two hd⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Binder
