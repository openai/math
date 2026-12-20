module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.MilnorNear
/-!
# Milnor square with surjective legs

`glue` and `ext`: two points on closed affine patches of an affine
scheme, agreeing on the intersection, glue uniquely provided that
the patches form a schematic cover (`ker f ⊓ ker g = ⊥`).

Proof: near each prime of the source, both points land in a common affine
neighborhood; the Milnor square property is preserved by localization.

-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Milnor

open RingHom Ideal.Quotient
open Ideal.Quotient renaming mk → qmk

variable {R A B T T' : Type u} [CommRing R] [CommRing A] [CommRing B]
  [CommRing T] [CommRing T'] {X : Scheme.{u}}
  {f : R →+* A} {g : R →+* B} {x : X.pt A} {y : X.pt B}

section

variable (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ker f ⊓ ker g = ⊥)
    (e : Agree f x g y)

include hf hg h e

private lemma exists_atPrime (P : PrimeSpectrum R) :
    ∃ z, Glue f x g y (algebraMap R (Localization.AtPrime P.asIdeal)) z := by
  obtain ⟨a,ha,z,hz⟩ := glue_near hf hg h e P
  have u := IsLocalization.map_units (Localization.AtPrime P.asIdeal)
    (⟨a,ha⟩ : P.asIdeal.primeCompl)
  exact ⟨_,hz.map (IsLocalization.Away.lift a u)
    (RingHom.ext fun _ => by rw [comp_apply,IsLocalization.Away.lift_eq])⟩

private def value [IsLocalRing T] (r : R →+* T) : X.pt T :=
  (exists_atPrime hf hg h e (supportOfLocal r)).choose.map (factors_support r).choose

private lemma glue_value [IsLocalRing T] (r : R →+* T) :
    Glue f x g y r (value hf hg h e r) :=
  (exists_atPrime hf hg h e _).choose_spec.map _ (factors_support r).choose_spec

private lemma value_away [IsLocalRing T]
    (a : R) {z} (hz : Glue f x g y (algebraMap R (Localization.Away a)) z)
    (r : R →+* T) (k : Localization.Away a →+* T)
    (ek : k.comp (algebraMap R _) = r) :
    z.map k = value hf hg h e r := by
  let P := (supportOfLocal r).asIdeal
  have pa : a ∉ P := not_not.mpr (show IsUnit (r a) by
    rw [← ek]
    exact (IsLocalization.Away.algebraMap_isUnit a).map k)
  obtain ⟨j,ej⟩ : ∃ j : Localization.Away a →+* Localization.AtPrime P,
      j.comp (algebraMap R _) = algebraMap R _ :=
    ⟨IsLocalization.Away.lift a (IsLocalization.map_units (Localization.AtPrime P)
      (⟨a,pa⟩ : P.primeCompl)),
      RingHom.ext fun _ => by rw [comp_apply,IsLocalization.Away.lift_eq]⟩
  have k_eq : k = (factors_support r).choose.comp j :=
    IsLocalization.ringHom_ext (Submonoid.powers a) (by
      rw [ek,comp_assoc,ej]
      exact (factors_support r).choose_spec.symm)
  rw [k_eq, ← pt.map_map, Glue.unique_atPrime hf hg h _ (hz.map j ej)
    (exists_atPrime hf hg h e _).choose_spec]
  rfl

lemma glue : ∃ z : X.pt R, z.map f = x ∧ z.map g = y := by
  choose a ha hza using glue_near hf hg h e
  let 𝒰 : (Sp R).OpenCover := Cover.mkOfCovers (PrimeSpectrum R)
    (fun P => Sp (Localization.Away (a P)))
    (fun _ => Sp.map (algebraMap R _))
    (fun P => ⟨P, (PrimeSpectrum.localization_away_comap_range _ (a P)).ge (ha P)⟩)
    (fun P => IsOpenImmersion.of_isLocalization (a P))
  obtain ⟨z,hz⟩ := exists_localPt_of_cover
    (fun t => value hf hg h e t.toRingHom) 𝒰 (by
      intro P
      obtain ⟨za,hza⟩ := hza P
      refine ⟨za.hom, ?_⟩
      intro C _ _ t
      change (Sp (Localization.Away (a P))).pt C at t
      obtain ⟨k,rfl⟩ : ∃ k, Sp.pt k = t := ⟨_,Sp.pt_toRingHom t⟩
      refine value_away hf hg h e (a P) hza _ k ?_
      change _ = ((Sp.pt (algebraMap R _)).map k).toRingHom
      rw [Sp.pt_map, Sp.toRingHom_pt])
  have aux {C : Type u} [CommRing C] [IsLocalRing C] (r : R →+* C) :
      Glue f x g y r ((⟨z⟩ : X.pt R).map r) := by
    change Glue _ _ _ _ _ (z.pt (Sp.pt r))
    rw [hz, Sp.toRingHom_pt]
    exact glue_value hf hg h e r
  refine ⟨⟨z⟩,pt.ext_local ?_,pt.ext_local ?_⟩
  · intro C _ _ k
    rw [pt.map_map, ← pt.map_id ((⟨z⟩ : X.pt R).map _)]
    exact (aux _).1 _ k (id_comp _)
  · intro C _ _ k
    rw [pt.map_map, ← pt.map_id ((⟨z⟩ : X.pt R).map _)]
    exact (aux _).2 _ k (id_comp _)

end

end AlgebraicGeometry.Scheme.Milnor
