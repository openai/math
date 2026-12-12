import OAI.CategoryTheory.BigradedDG.KernelAdjunctions
import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction

/-!
Fully faithful restriction gives a counit equivalence and a commuting square of derived kernels.
-/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

namespace RestrictionSquare
variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {f : I → J}

set_option backward.isDefEq.lazyProjDelta false in
def counitAtImage (F : Morita.QuasiFunctor A B f)
    (ff : F.FullyFaithful) (r : Morita.RightAdjoint F) (i j) (e : f i = j)
      (u : Morita.PointedLeftModule B j) :
    Morita.PointedEquivalence ((Morita.pointedEndInclusion B j).comp
          ((r.atEq i j e).comp
            ((F.pointedOfEq i j e).comp u))) ((Morita.pointedEndInclusion B j).comp u) := by
    subst j
    let z : Morita.PointedMap ((r.atPt i).comp ((F.pointedAt i).comp u)) u :=
      ⟨r.applyCounitLeft u.bimodule, r.applyCounitLeft_h u.point⟩
    exact (z.prepend (Morita.pointedEndInclusion B (f i))).upgrade
      (fun _ k => (r.applyCounitLeft u.bimodule).prepend_bijective (Morita.endInclusion B (f i)) () k
        (r.applyCounitLeft_bij ff u.bimodule i k))

def cornerRestriction (F : Morita.QuasiFunctor A B f)
    (i j) (e : f i = j) (u : Morita.PointedLeftModule B j) :
    Morita.PointedEquivalence ((Morita.pointedEndInclusion A i).comp ((F.pointedOfEq i j e).comp u))
       ((((F.sub _ _ id fun _ => e) : Morita.AlgebraMorphism (A.endAlgebra i)
               (B.endAlgebra j))).pointedBimodule.comp (Morita.atEndLeft u)) := by
    subst j
    have h : F.pointedOfEq i (f i) rfl = F.pointedAt i := rfl
    rw [h]
    exact ⟨F.partLeft (fun _ => i) u.bimodule,
      F.partLeft_h (fun _ => i) (k := ()) (l := ()) u.point⟩

end RestrictionSquare

def restrictionSquare : Morita.EndAlgebraReduction where
  adjoint_bijective r := fun _ M => r.enter_bij M _ _
  inclusion_bijective A i := by
    have ff : (Morita.endInclusion A i).FullyFaithful := by
      intro j k
      rw [funext (A.inclusion_apply (fun _ => i) (i := j) (k := k))]
      exact Function.bijective_id
    intro M
    exact (ff.corep ()).barPairing_bij M ()
  fullyFaithful_cancellation := RestrictionSquare.counitAtImage
  restrictAction := RestrictionSquare.cornerRestriction

end

end OAI.CategoryTheory.BigradedDG
