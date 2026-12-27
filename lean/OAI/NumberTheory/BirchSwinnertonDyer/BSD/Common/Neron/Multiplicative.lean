module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeutralImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BarsottiWeil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Adjoint.BlochPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TorusDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AffineGroupsDecomposition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open CategoryTheory AlgebraicGeometry IsLocalRing
open GS

section Special
variable {k : Type} [Field k] [Finite k]
  {D G B : GS k} {i : D ⟶ G} {p : G ⟶ B}

private lemma torus_extension [D.IsTorus] [B.IsTorus] (h : SmoothExact i p) :
    G.IsTorus := by
  have := h.fpqc.smooth_extension
  have := h.fpqc.finite_extension
  have := h.fpqc.connected_extension
  have := h.fpqc.extension (@IsAffineHom) (IsTorus.affine D) (IsTorus.affine B)
  have height := h.fpqc.finiteHeight (IsTorus.finiteHeight D) (IsTorus.finiteHeight B)
  have pos : 0 < ringChar k := (CharP.char_is_prime k _).pos
  obtain ⟨T,U,_,_,_,_,_,⟨m,hm⟩,⟨e⟩⟩ :=
    G.exists_torus_prod pos (isAffine_of_isAffineHom G.scheme.hom)
  have := (height.of_iso e).hom_torsionFree U
  have z : prodSnd T U = 0 := by
    apply IsAddTorsionFree.nsmul_right_injective (pow_ne_zero m pos.ne')
    simpa using congrArg (prodSnd T U ≫ ·) hm
  let f : T.prod U ≅ T :=
    ⟨prodFst T U, prodInl T U, by simpa [z] using prod_total T U, rfl⟩
  exact IsTorus.of_iso (e ≪≫ f)

private lemma semi_extension [D.IsTorus] [s : B.IsSemiAV] (h : SmoothExact i p) :
    G.IsSemiAV := by
  obtain ⟨T,A,j,q,_,hj⟩ := s.exists_extension
  have := torus_extension (h.pullback j)
  have k : FpqcExact (fiberFst p j) (p ≫ q) :=
    .of_square (ptPullback_of (by
      simpa using (isPullback_fiber p j).paste_vert hj.fpqc.square.isPullback))
      (FpqcEpi.compose h.fpqc.fpqcEpi hj.fpqc.fpqcEpi)
  exact k.smooth.isSemiAV

end Special

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
local notation "O" => LocalInt F
local notation "a" => algebraMap (LocalInt F) F


private lemma extend_bloch
    (X Y : GS O) [X.IsSmooth] [X.FiniteType] [X.GeomConnected] [Y.IsSmooth] [Y.FiniteType]
    {A B : GS F} [A.IsAV] [B.IsAV]
    (u : X.bc a ⟶ A) (v : Y.bc a ⟶ B) [IsIso u] [IsIso v]
    (P : Biext A B)
    {ι : Type} [Finite ι] {q : ι → B.pts F} {r : ι → Y.pts O}
    (h : ∀ i, v.app (algebraMap F F) (Y.map a rfl (r i)) = q i) :
    ∃ N : Biext X Y, Nonempty ((N.bloch r).bc a ≅ P.bloch q) := by
  have := IsAV.of_iso (asIso u)
  have := IsAV.of_iso (asIso v)
  obtain ⟨M,⟨V⟩⟩ := P.exists_pull (𝟙 A) v
  obtain ⟨L,⟨U⟩⟩ := M.flip.exists_pull (𝟙 _) u
  obtain ⟨N,hN⟩ := ModelExtension.extend F Y X L
  obtain ⟨W⟩ := Biext.morphism_iff.mpr (hN.trans U.line_cl)
  let s : ι → (Y.bc a).pts F := fun i => Y.map a rfl (r i)
  refine ⟨N.flip,⟨N.flip.blochBC r a ≪≫ ?_⟩⟩
  exact asIso (W.flip.adjoint.blochPull (q := s) (r := s) (fun _ => rfl)) ≪≫
    (asIso (V.flip.adjoint.flip.blochPull h)).symm

public theorem exists_model_split {D G : GS F} (A : AV F)
    {i : D ⟶ G} {p : G ⟶ A.toGS} (h : SmoothExact i p) (hs : D.Split) :
    ∃ M : GroupModel O G, M.scheme.IsSmooth ∧ M.scheme.FiniteType ∧
      M.scheme.Separated ∧ IsIso M.generic ∧
      (A.special.neutral.IsSemiAV → (M.scheme.bc (residue _)).IsSemiAV) := by
  obtain ⟨n,⟨e⟩⟩ := hs
  have s : SmoothExact (e.inv ≫ i) p := h.of_iso e (.refl _) (.refl _) (by simp) (by simp)
  obtain ⟨q,z,_⟩ := A.exists_bloch s
  let H := A.localNeron.scheme
  let X := H.identitySub.obj
  let Y := A.dual.localNeron.scheme
  let u : X.bc a ⟶ A.toGS := H.identitySub.ι.bc a ≫ A.localNeron.generic
  let v : Y.bc a ⟶ A.dual.toGS := A.dual.localNeron.generic
  have := identitySub_ft _ F H
  have := H.identitySub_iso _ (nonlocal_fraction _ F)
  have := IsAV.of_iso (asIso u)
  have : (X.bc (residue _)).GeomConnected := by
    rw [H.identityObj_bc]
    infer_instance
  have := geom_dvr F X
  choose r hr using fun i => A.dual.localNeron_spec.bijective_points.2 (q i)
  obtain ⟨N,⟨b⟩⟩ := extend_bloch X Y u v A.poincare (r := r) (q := q) hr

  have g := N.smoothExact r
  let f := b ≪≫ z.symm
  refine ⟨⟨N.bloch r, f.hom⟩, g.fpqc.smooth_extension, g.fpqc.finite_extension,
    g.fpqc.separated_extension, inferInstanceAs (IsIso f.hom), fun _ => ?_⟩
  have : (X.bc (residue _)).IsSemiAV := by
    rw [H.identityObj_bc]
    obtain ⟨d,_⟩ := (Impl.isNeutral A.special).isoComponent
    exact IsSemiAV.of_iso d.symm
  have : ((splitTorus O (Fin n)).bc (residue _)).IsTorus :=
    inferInstanceAs (splitTorus (LocalRes F) (Fin n)).IsTorus
  exact semi_extension (g.bc (residue _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
