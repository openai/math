module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Van
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.NumberTheory.Langlands.AG.QcqsMap
public import OAI.NumberTheory.Langlands.AG.SpreadAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Unit
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.ClosedPB
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh.Rigid
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictCompare
import OAI.NumberTheory.Langlands.AG.Affine
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # From vanishing to geometric base change -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function Site NumberTheory.Langlands.AG Space IsLocalRing

variable {X Y Y' : Spc} {R : Type} [CommRing R] [IsLocalRing R]
  [StrictLocal R] {ℓ : ℕ} {K : Type} [Field K] [IntegralBC]

public lemma Here.algebraic [IsScheme X]
    {f : X ⟶ spec R} (h : Here ℓ f) (A : Sh etale X) (k : A.Killed ℓ)
    (z : R →+* K) [IsLocalHom z] (iz : z.IsIntegral)
    {v : Y ⟶ X} {g : Y ⟶ spec K} (sq : IsPullback v g f (sp z)) :
    ∀ i, Bijective (A.pullH v i) := by
  have hv := (integral_sp z iz).base sq.flip
  have inj := pb_inj z iz sq
  apply (A.pullH_iff_cutAway hv inj).mpr
  apply h _ (k.of_injective (A.cutAway v).injective)
  intro p hp
  obtain ⟨q,rfl⟩ := pb_lift z iz sq p hp
  exact A.cutAway_zero hv inj q

namespace Van

variable {n : ℕ} {f : X ⟶ Y} (hf : QcqsMap f) (v : Van ℓ f)
  (A : Sh etale X) (k : A.Killed (ℓ^n))
include hf v k

private lemma algebraic (z : R →+* K) [IsLocalHom z] (iz : z.IsIntegral)
    (w : spec R ⟶ Y) (unit : IsUnit (ℓ : R)) (i) :
    Bijective ((A.preImage f i).r w (sp z)) := by
  have sq : IsPullback (Coeff.pushMap f w (sp z)) (pb.snd _ _) (pb.snd _ _) (sp z) :=
    .of_right (pb.isPullback f (sp z ≫ w)) rfl (pb.isPullback f w)
  have : QcqsScheme (spec R) := IsAffine.qcqs (.spec _)
  have := (hf.pb_snd w).scheme
  exact ((v (pb.isPullback f w) unit).pow n).algebraic _ (k.pull _) z iz sq i

private lemma rigid (inv : InvertibleOn Y ℓ) (i) : (A.preImage f i).Rigid :=
  fun z _ sur w => (algebraic hf v A k z (RingHom.isIntegral_of_surjective _ sur)
    w (InvertibleOn.spec_iff.mp (inv.pull w)) i).1

variable [Concrete] [AffineSpreadLaw]

private lemma strict_r [IsAlgClosed K] (z : R →+* K) [IsLocalHom z]
    (w : spec R ⟶ Y) (inv : InvertibleOn Y ℓ) (i) :
    Bijective ((A.preImage f i).r w (sp z)) := by
  let k₀ := ResidueField R
  let F := AlgebraicClosure k₀
  let y := (algebraMap k₀ F).comp (residue R)
  have iy : y.IsIntegral := .trans _ _
    (RingHom.isIntegral_of_surjective _ residue_surjective)
    (algebraMap_isIntegral_iff.mpr inferInstance)
  have := (inferInstance : IsLocalHom y)
  let : Algebra k₀ K := (ResidueField.lift z).toAlgebra
  let j : F →ₐ[k₀] K := IsAlgClosed.lift
  let := j.toRingHom.toAlgebra
  have e : z = (algebraMap F K).comp y :=
    (RingHom.ext fun r => j.commutes ((residue R) r)).symm
  rw [e, sp_comp]
  let P := A.preImage f i
  have a := algebraic hf v A k y iy w (InvertibleOn.spec_iff.mp (inv.pull w)) i
  have b := P.algClosed (Ω := K) (A.continuous_preImage f hf i)
    (rigid hf v A k inv i) (sp y ≫ w)
  exact (congrArg Bijective (funext (P.r_r w _ _))).mp (b.comp a)

public theorem fiber [IsScheme Y]
    (p : etale.Pt Y) (nz : (ℓ : p.F) ≠ 0) (i) :
    Bijective (A.fiber f p i) := by
  obtain ⟨L⟩ := StrictLocalization.exists_model (K := p.F) p.x
  have sq := pb.isPullback f L.u
  apply L.fiber p A hf sq _
  have inv : InvertibleOn (spec L.R) ℓ := InvertibleOn.spec_iff.mpr
    ((isUnit_map_iff L.q _).mp (by rw [map_natCast]; exact isUnit_iff_ne_zero.mpr nz))
  have h := strict_r (hf.pb_snd L.u) (v.base sq) _ (k.pull (pb.fst _ _)) L.q (𝟙 _) inv i
  let B := A.pull (pb.fst f L.u)
  exact (congrArg Bijective (funext (B.r_toPre (pb.snd f L.u) (sp L.q) i))).mp
    (h.comp (B.toPre_bijective _ i))

end Van
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
