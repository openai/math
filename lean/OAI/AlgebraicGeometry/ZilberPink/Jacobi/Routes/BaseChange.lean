module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.Injectivity
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence Analytic _root_.AlgebraicGeometry CategoryTheory MorphismProperty AG Fieldlet

variable (X : Type) [Var X] [QForm X] {k : Fieldlet}

public abbrev fpqc : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact

public lemma fpqc_field {K L : Type} [Field K] [Field L] (f : Sp K ⟶ Sp L) : fpqc f :=
  ⟨⟨⟨fun _ => ⟨Classical.ofNonempty,Subsingleton.elim ..⟩⟩, inferInstance⟩, inferInstance⟩

public lemma smooth_qmodel [Smooth (model X).π] : Smooth (qmodel X).π :=
  of_isPullback_of_descendsAlong (P := @Smooth) (qcart X).pb.flip (fpqc_field _) inferInstance

@[expose] public section

def qhomeo : X ≃ₜ (qmodel X).pt pinTop :=
  (pointsHomeo X).trans
    { toEquiv := (qcart X).ratEquiv
      continuous_toFun := continuous_iff_continuousAt.mpr fun _ =>
        (holAt_ratEquiv ..).continuousAt
      continuous_invFun := continuous_iff_continuousAt.mpr fun _ =>
        (holAt_ratEquiv_symm ..).continuousAt }

namespace Model
variable {X} (M : Model (qmodel X) k)

def spot : C(X,M.V.X.pt ℂ) :=
  M.ar.comp (qhomeo X : C(X,_))

lemma spot_over (x : X) : M.V.π.pt (M.spot x) = k.pin := M.ar_over _

lemma spot_injective : Function.Injective M.spot :=
  M.ar_injective.comp (qhomeo X).injective

lemma exact_spot [PathConnectedSpace X] [Smooth (model X).π] :
    Route.Exact M.spot M.base := by
  have := smooth_qmodel X
  have := (qhomeo X).surjective.pathConnectedSpace (qhomeo X).continuous
  exact M.exact_routes.comp _

end Model

end

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
