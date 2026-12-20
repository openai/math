module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Dlog
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.ADer
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Horizontal point lifting
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace PulseAux

open AGp DualNumber Limits
open OAI.AlgebraicGeometry.FunctionFieldBSD (ADer)

variable {X Y : Scheme.{0}} {R : Type} [CommRing R]

private lemma ff_inj {S : Type} [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (i : R →+* S) (f : Flat (Sp.map i))
    (c : (Sp.pt i).support = IsLocalRing.closedPoint R) :
    Function.Injective i := by
  let := i.toAlgebra
  have hi : i.Flat := (HasRingHomProperty.Spec_iff (P := @Flat)).mp f
  have : Module.Flat R S := hi
  have : IsLocalHom (algebraMap R S) :=
    ((IsLocalRing.local_hom_TFAE i).out 5 1).mp (congrArg PrimeSpectrum.asIdeal c)
  have hi : i.FaithfullyFlat := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact hi.injective

private lemma stalk_inj [IsLocalRing R] (g : X ⟶ Sp R) [Flat g]
    (x : X) (hx : g x = IsLocalRing.closedPoint R) :
    Function.Injective (g.pt (X.ptOs x)).toRingHom := by
  apply ff_inj
  · rw [← Sp.hom_pt, Sp.pt_toRingHom]
    change Flat (X.fromSpecStalk x ≫ g)
    infer_instance
  · rw [Sp.pt_toRingHom, Scheme.pt.support_pt, Scheme.pt.support_ptOs, hx]

private lemma stalk_der (x : X) (z : X.pt ((X.Os x)[ε]))
    (redz : z.map (red _) = X.ptOs x) :
    ∃ D : ADer (X.Os x), (X.ptOs x).map D.edge = z := by
  have m := z.ptOs_map_evalOs' x (by rw [← z.support_map (red _), redz]; simp)
  generalize z.evalOs' x _ = i at m
  rw [← m, Scheme.pt.map_map] at redz
  obtain ⟨D,e⟩ := Derivation.exists_edge i fun a =>
    DFunLike.congr_fun (X.ptOs_map_injective x (redz.trans ((X.ptOs x).map_id).symm)) a
  exact ⟨D,by rw [e,m]⟩

lemma horizontal [IsLocalRing R] (D : ADer R) (f : X ⟶ Y) [Flat f] [Surjective f]
    (y : Y.pt R) (dy : D.Fixed y) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (i : R →+* S) (E : ADer S),
      Function.Injective i ∧ (∀ a, E (i a) = i (D a)) ∧
      ∃ x : X.pt S, E.Fixed x ∧ f.pt x = y.map i := by
  let Z := pullback f y.hom
  let g : Z ⟶ Sp R := pullback.snd _ _
  let h : Z ⟶ X := pullback.fst _ _
  have P : IsPullback h g f y.hom := IsPullback.of_hasPullback ..
  obtain ⟨z,hz⟩ := Surjective.surj (f := g) (IsLocalRing.closedPoint R)
  let S := Z.Os z
  let t := Z.ptOs z
  let i : R →+* S := (g.pt t).toRingHom
  have G : g.pt t = Sp.pt i := (Sp.pt_toRingHom _).symm
  have x : f.pt (h.pt t) = y.map i := by
    rw [← Scheme.pt.pt_comp, P.w, Scheme.pt.pt_comp, G, Scheme.pt.pt_hom]
  let j := (mapCoeff i).comp D.edge
  let t' := P.ptLift (thick (h.pt t)) (Sp.pt j) (by
    rw [thick, Scheme.pt.pt_map, x, Scheme.pt.map_map, Scheme.pt.pt_hom]
    unfold j
    rw [← Scheme.pt.map_map _ D.edge, dy, thick, Scheme.pt.map_map, mapCoeff_comp_algebraMap])
  have ht : h.pt t' = thick (h.pt t) := P.ptLift_fst ..
  have gt : g.pt t' = Sp.pt j := P.ptLift_snd ..
  obtain ⟨E,e⟩ := stalk_der z t' (show t'.map (red _) = t by
    apply P.pt_ext
    · rw [Scheme.pt.pt_map, ht, thick_red]
    · rw [Scheme.pt.pt_map, gt, Sp.pt_map, G]; rfl)
  change t.map E.edge = t' at e
  rw [← e, Scheme.pt.pt_map] at ht gt
  refine ⟨S, _, inferInstance, i, E,stalk_inj g z hz,fun a => ?_,h.pt t,ht,x⟩
  rw [G, Sp.pt_map] at gt
  apply_fun Scheme.pt.toRingHom at gt
  rw [Sp.toRingHom_pt, Sp.toRingHom_pt] at gt
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun gt a)

end PulseAux

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
