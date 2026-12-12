module

public import OAI.NumberTheory.EffectiveVojta.AffinePatchCover
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-! # Pairs of patches

Given a morphism over the base and a point lying in the
source patch and mapping into the target patch, we have coordinates obtained
by concatenation (target first). The overlap where this takes place is
itself affine and these concatenated coordinates present it as a patch, as
long as the target scheme is separated over the base.

One way to see generation here: `AChart.gen_of_descends` reduces it to
descending through injective ring maps when the coordinates descend. Do
this twice, individually into each patch; separatedness ensures the two
descents agree on the target. (Equivalently use that a fibre product of
affines over a separated scheme is closed in the ambient product.)
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Patch

variable {X Y : Scheme.{0}} {R : Type} [CommRing R] {π : X ⟶ Sp R} {ρ : Y ⟶ Sp R}
  (P : Patch π) (Q : Patch ρ) (f : Y ⟶ X)

local notation "zz" => Fin.append (fun j => f.rawMap (P.z j)) Q.z

lemma reg_overlap (j : Fin (P.n + Q.n)) : Y.RegOn ((Q.U ⊓ f ⁻¹ᵁ P.U) : Y.Opens) (zz j) := by
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact fun _ h => (P.reg j _ h.2).map _ _
  | right j =>
    rw [Fin.append_right]
    exact fun _ h => Q.reg j _ h.1

variable [IsSeparated π] (hf : f ≫ π = ρ)

lemma aff_overlap : IsAffineOpen (Q.U ⊓ f ⁻¹ᵁ P.U) := by
  have : IsAffine Q.U := Q.aff
  have : IsAffineHom (Q.U.ι ≫ f) := IsAffineHom.of_comp _ π
  have a := P.aff.preimage (Q.U.ι ≫ f)
  rw [Scheme.Hom.comp_preimage, ← Q.U.ι.isAffineOpen_iff_of_isOpenImmersion,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at a
  exact a

include hf in
lemma overlap_descends : AChart.Descends ρ zz (Q.U ⊓ f ⁻¹ᵁ P.U) := by
  intro A B _ _ i hi r a x hp
  obtain ⟨s, hs, es⟩ := Q.chart.lift i hi r (a ∘ Fin.natAdd P.n) x
    { mem := fun y => (hp.mem y).1
      base := hp.base
      reads := fun j => by
        simpa only [Fin.append_right, Function.comp_apply] using hp.reads (Fin.natAdd P.n j) }
  obtain ⟨t, ht, et⟩ := P.chart.lift i hi r (a ∘ Fin.castAdd Q.n) (f.pt x)
    { mem := fun y => (hp.mem y).2
      base := by rw [← Scheme.pt.pt_comp, hf]; exact hp.base
      reads := fun j => (x.reads_pt_iff ..).mpr (by
        simpa only [Fin.append_left, Function.comp_apply] using hp.reads (Fin.castAdd Q.n j)) }

  have compat : π.pt (f.pt s) = π.pt t := by
    rw [← Scheme.pt.pt_comp, hf]
    exact Sp.ptEquiv.injective (hs.base.trans ht.base.symm)
  have hi' : (f.pt s).map i = t.map i := by
    rw [← Scheme.pt.pt_map, es, et]
  have : IsSchemeTheoreticallyDominant (Sp.map i) := dense_specMap _ hi
  have he : f.pt s = t := Scheme.pt.ext <| ext_of_dense π
    (congrArg Scheme.pt.hom compat) (Sp.map i) (congrArg Scheme.pt.hom hi')
  subst t
  exact ⟨s, fun y => ⟨hs.mem y, ht.mem y⟩, es⟩

/-- The overlap patch. -/
@[expose] def overlap : Patch ρ where
  U := Q.U ⊓ f ⁻¹ᵁ P.U
  aff := aff_overlap P Q f
  n := P.n + Q.n
  z := zz
  reg := reg_overlap P Q f
  gen := AChart.gen_of_descends _ (aff_overlap P Q f) _ (reg_overlap P Q f)
    (overlap_descends P Q f hf)

lemma overlap_coord {F : Type} [CommRing F] [IsLocalRing F] (y : Y.pt F) :
    (P.overlap Q f hf).coord y = P.coord (f.pt y) ++ Q.coord y := by
  have e : (fun j => y.eval (zz j)) = Fin.append (P.ev (f.pt y)) (Q.ev y) := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left]
      exact (y.eval_pt ..).symm
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      rfl
  exact (congrArg List.ofFn e).trans (List.ofFn_fin_append _ _)

end OAI.NumberTheory.EffectiveVojta.Patch
