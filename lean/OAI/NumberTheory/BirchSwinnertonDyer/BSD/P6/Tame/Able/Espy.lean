module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Eye

/-!
# Function field embeddings as evaluations after base change
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able

open Common CategoryTheory
open Filter hiding principal

open Sch Cartier

attribute [local instance] integral_curve proper_curve smooth_dim_curve
variable {K : Type} [Field K] {X : Sch K} [X.IsCurve]

variable {F : Type} [Field F] (a : K →+* F)

open AlgebraicGeometry

lemma generic_bc : X.Generic (f := (algebraMap F _).comp a) (X.bc a).eta := by
  have : Surjective (spMap a) := ⟨fun _ => ⟨Classical.ofNonempty,Subsingleton.elim ..⟩⟩
  have : Surjective (X.bcProj a) := MorphismProperty.of_isPullback (X.isPullback_bc a).flip this
  intro p
  rw [← probe_bc a _ (X.bc a).eta,Scheme.Hom.comp_apply,(X.bc a).generic_eta _]
  exact (dominant_iff_generic _).mp inferInstance

def inject : X.ff →+* (X.bc a).ff := (generic_bc a).exists_map_eta.choose

def load (f : X.ffˣ) : (X.bc a).ffˣ :=
  Units.map (inject a).toMonoidHom f

lemma reads_load (x : (X.bc a).pts F) (i : X.ff →+* F)
    (hi : i.comp (algebraMap K _) = a) (e : X.map i hi X.eta = x) (f : X.ffˣ) :
    Reads (load a f) x (i f) := by
  let Y := X.bc a
  let s := (algebraMap F (Port x)).comp a
  let p : X.pt s := Y.localPt (Y.support x)
  have hs : (down x).comp s = a := by unfold s; rw [←RingHom.comp_assoc,down_comp]; rfl
  have sx : X.map (down x) hs p = x := map_down x
  have g : X.Generic p := by
    intro t
    refine Inseparable.eq <| Specializes.antisymm ?_ (genericPoint_specializes (X.probe p t))
    suffices X.support p = genericPoint _ by
      rw [← this]
      exact (IsLocalRing.specializes_closedPoint _).map (X.probe p).continuous
    rw [← support_map (down x) hs, sx, ← e]
    exact (X.generic_eta.map i hi) _

  obtain ⟨j,hj,k⟩ := g.exists_map_eta
  refine ⟨j f, ?_, ?_⟩
  · have hs' : (up x).toRingHom.comp s = (algebraMap F _).comp a := by
      ext; exact (up x).commutes _
    have su : X.map _ hs' p = Y.eta := Y.map_stalkFF _
    rw [← k,Sch.map_map] at su
    have ej := X.eta_inj (su.trans (generic_bc a).exists_map_eta.choose_spec.choose_spec.symm)
    exact DFunLike.congr_fun ej f.val
  · rw [← k,Sch.map_map] at sx
    exact DFunLike.congr_fun (X.eta_inj (sx.trans e.symm)) f.val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able
