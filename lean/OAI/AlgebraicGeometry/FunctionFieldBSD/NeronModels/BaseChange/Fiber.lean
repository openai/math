module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.VolumeTransfer
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.BaseChange.Split
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.BaseChange.Lie
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import Mathlib.RingTheory.Artinian.Ring


@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {B C : Base}

def BaseCover.lowerV (f : BaseCover B C) (u : B.V) : C.V :=
  ⟨f.hom u.x, by simpa using f.hom.isClosedMap _ u.closed⟩

lemma OverCover.mem_ends {f : BaseCover B C} {s : Window B} {t : Window C}
    (g : OverCover f s t) (u : B.V) :
    u ∈ s.ends ↔ f.lowerV u ∈ t.ends := by
  have e : Set.range s.j = f.hom ⁻¹' Set.range t.j := by
    rw [← Scheme.Pullback.range_fst, ← g.cart.isoPullback_inv_fst]
    exact (g.cart.isoPullback.inv.surjective.range_comp _).symm
  rw [Window.mem_ends,Window.mem_ends,e]
  rfl


private lemma localVolume_density (B : Base) (G : AGp B.X) (v : B.V) :
    B.localVolume G v = G.density v.pt := by
  rw [Base.localVolume,AGp.density,Nat.card_congr (G.lieTan v.pt).toEquiv]

private lemma density_stalk {R : Type} [CommRing R] [Finite R]
    (G : AGp B.X) [Smooth G.alg.π] (y : B.X.pt R)
    [IsClosedImmersion y.hom] (z : Sp R) (u : B.V) (e : y.hom z = u.x) :
    G.density (y.atStalk z) = B.localVolume G u := by
  let p : PrimeSpectrum R := z
  have : Finite (Localization.AtPrime p.asIdeal) := Finite.of_surjective _
    (IsArtinianRing.localization_surjective p.asIdeal.primeCompl _)
  have : Finite ((Sp R).Os z) := Finite.of_injective _ (Sp.osEquiv p).injective
  rw [localVolume_density,← y.pt_ptOs_eq]
  trans G.density (y.hom.pt ((Sp R).ptRes z))
  · apply G.density_nil ((Sp R).res z) (Scheme.res_surjective z)
    · rw [Ring.KrullDimLE.nilradical_eq_maximalIdeal]
      exact IsLocalRing.ker_residue.le
    · rw [← Scheme.pt.pt_map]
      rfl
  · symm
    have : Finite (B.X.residueField u.x) := inferInstanceAs (Finite u.k)
    apply G.density_nil (y.hom.mapRes' z _ e) (y.hom.bijective_mapRes' z _ e).2
    · rw [(RingHom.injective_iff_ker_eq_bot _).mp (y.hom.bijective_mapRes' z _ e).1]
      exact bot_le
    · exact (y.hom.pt_ptRes' z _ e).symm

variable {f : BaseCover B C} {G : AGp B.X} {H : AGp C.X}

include f in
open Limits in
private lemma fiber (v : C.V) :
    ∃ (R : Type) (_ : CommRing R) (y : B.X.pt R) (φ : v.k →+* R),
      IsPullback (Sp.map φ) y.hom v.pt.hom f.hom := by
  -- cf. Flag.SplitLocal.affine_square
  let P := pullback v.pt.hom f.hom
  have : IsAffine P := isAffine_of_isAffineHom (pullback.fst v.pt.hom f.hom)
  refine ⟨_,_,⟨P.isoSpec.inv ≫ pullback.snd _ _⟩, Sp.pre (P.isoSpec.inv ≫ pullback.fst _ _), ?_⟩
  rw [Sp.map_pre]
  exact .of_iso_pullback ⟨by simp [pullback.condition]⟩ P.isoSpec.symm rfl rfl

lemma WeilRes.localVolume [Smooth G.alg.π] (w : WeilRes f.hom H G)
    (v : C.V) (S : Finset B.V) (hS : ∀ u, u ∈ S ↔ f.lowerV u = v) :
    C.localVolume H v = ∏ u ∈ S, B.localVolume G u := by
  obtain ⟨R,_,y,φ,pb⟩ := fiber (f := f) v
  have : IsClosedImmersion v.pt.hom :=
    isClosed_singleton_iff_isClosedImmersion.mp v.closed
  have : IsFinite (Sp.map φ) := MorphismProperty.of_isPullback pb.flip inferInstance
  have : IsClosedImmersion y.hom := MorphismProperty.of_isPullback pb inferInstance

  let := φ.toAlgebra
  have : Module.Finite v.k R := (IsFinite.SpecMap_iff (CommRingCat.ofHom φ)).mp ‹IsFinite (Sp.map φ)›
  have : Finite R := Module.finite_of_finite v.k

  have := (Sp.map φ).discrete_of_isFinite_field
  have := (Sp.map φ).finite_of_isFinite_field
  let := Fintype.ofFinite (Sp R)

  rw [localVolume_density]
  trans G.density y
  · rw [AGp.density,AGp.density,
      Nat.card_congr (Equiv.ofBijective _ (w.bijective_pt pb)),
      Nat.card_congr (Equiv.ofBijective _ (w.tan_bijective _ pb))]
  rw [AGp.density_split]
  have pt (q : Sp v.k) : v.pt.hom q = v.x := Scheme.fromSpecResidueField_apply ..
  let t (z : Sp R) : B.V := ⟨y.hom z,
    by simpa using y.hom.isClosedMap _ (isClosed_singleton (X := Sp R) (x := z))⟩
  apply Finset.prod_bij (fun z _ => t z)
  · intro z _
    rw [hS]
    apply Base.V.ext
    change f.hom (y.hom z) = v.x
    rw [← Scheme.Hom.comp_apply, ← pb.w, Scheme.Hom.comp_apply,pt]
  · intro z _ z' _ e
    exact y.hom.isClosedEmbedding.injective (congrArg Base.V.x e)
  · intro u hu
    obtain ⟨z,-,hz⟩ := Scheme.exists_preimage_of_isPullback pb (genericPoint _) u.x
      ((pt _).trans (congrArg Base.V.x ((hS u).mp hu).symm))
    exact ⟨z, Finset.mem_univ _,Base.V.ext hz⟩
  · intro z _
    exact density_stalk G y z (t z) rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD
