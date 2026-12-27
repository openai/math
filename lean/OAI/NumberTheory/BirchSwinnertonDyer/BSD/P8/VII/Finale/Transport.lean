module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Finale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Ground
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Transport of translations
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale

open Common BSDSpec BSDSpec.Abelian BSDSpec.Conductor BSDSpec.P8.VII
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {A : AV K} {B : AV F}
  (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
  (e : (A.bc (algebraMap K F)).toGS ≅ B.toGS)
  (p : Nat.Primes)

@[expose] def embed (x : A.pts K) : B.pts F := e.hom.onPts F (A.extend K F x)

structure Transport where
  iso : A.Short p.val ≃ₗ[ZMod p.val] B.Short p.val
  equivariance (σ x) : iso (A.ρₙ p.val (GalAbs.restrict i σ) x) = B.ρₙ p.val σ (iso x)
  commute [CharZero K] [CharZero F] (σ h h' x) :
    iso (A.translation p.val ⟨GalAbs.restrict i σ,h⟩ (Modn.mk _ x)) =
      B.translation p.val ⟨σ,h'⟩ (Modn.mk _ (embed e x))

lemma transport [Algebra.IsAlgebraic K F] : Nonempty (Transport i e p) := by
  let X := A.bc (algebraMap K F)
  let g : A.pts (AlgebraicClosure K) →+ X.pts (AlgebraicClosure F) := A.mapPts i
  let h := (e.hom.onPts _).comp g
  have hg : Bijective g :=
    ⟨A.galPtsRes_injective i, A.galPtsRes_surjective i (GalAbs.lift_surjective i)⟩
  have hh : Bijective (e.hom.onPts (AlgebraicClosure F)) :=
    bijective_iff_has_inverse.mpr
      ⟨e.inv.onPts _,fun x => congr($(e.hom_inv_id).onPts _ x),
        fun x => congr($(e.inv_hom_id).onPts _ x)⟩
  have hb : Bijective h := hh.comp hg
  have eq (σ : GalAbs F) (x) : h (GalAbs.restrict i σ • x) = σ • h x := by
    have w : g (GalAbs.restrict i σ • x) = σ • g x := A.mapPts_galRestrict i σ x
    rw [show h _ = e.hom.onPts _ (g _) from rfl, w]
    exact e.hom.onPts_smul σ _
  have move (x : A.pts K) : h (A.extend K _ x) = B.extend F _ (embed e x) := by
    have w : g (A.extend K _ x) = X.extend F _ (A.extend K F x) := A.galPtsRes_galPoint i x
    exact (congrArg (e.hom.onPts _) w).trans (e.hom.onGalPts_galPoint _)
  let f := (ntors.map p.val h).toZModLinearMap p.val
  have bij : Bijective f := by
    refine ⟨fun x y e => Subtype.ext (hb.1 (congrArg Subtype.val e)), fun y => ?_⟩
    obtain ⟨x,ex⟩ := hb.2 y.val
    refine ⟨⟨x,ntors.mem_iff.mpr (hb.1 ?_)⟩, Subtype.ext ex⟩
    rw [map_nsmul,map_zero,ex,ntors.mem_iff.mp y.prop]
  refine ⟨LinearEquiv.ofBijective f bij, fun σ x => Subtype.ext (eq σ x.val), ?_⟩
  intro _ _ σ a b x
  obtain ⟨z,hz⟩ := A.exists_part p.val x
  have w : p.val • h z = B.extend F _ (embed e x) := by rw [← map_nsmul,hz,move]
  apply Subtype.ext
  change h (A.translation _ _ _).val = _
  rw [A.translation_mk _ _ hz, B.translation_mk _ _ w,map_sub]
  exact congrArg (· - h z) (eq σ z)

namespace Transport

variable {i e p} (T : Transport i e p)
variable (σ : GalAbs F)

include T

lemma scalar (c : ZMod p.val) :
    (∀ x, A.ρₙ p.val (GalAbs.restrict i σ) x = c • x) ↔
      (∀ y, B.ρₙ p.val σ y = c • y) := by
  rw [T.iso.surjective.forall]
  simp only [← T.equivariance, ← map_smul, T.iso.injective.eq_iff]

lemma ker :
    GalAbs.restrict i σ ∈ (A.ρₙ p.val).ker ↔ σ ∈ (B.ρₙ p.val).ker := by
  have h := T.scalar σ 1
  simp only [one_smul] at h
  simp only [MonoidHom.mem_ker, DFunLike.ext_iff]
  exact h

lemma dim :
    Module.finrank (ZMod p.val) (A.invSpace p.val (A.ρₙ p.val (GalAbs.restrict i σ))) =
      Module.finrank (ZMod p.val) (B.invSpace p.val (B.ρₙ p.val σ)) := by
  refine (T.iso.ofSubmodules _ _ ?_).finrank_eq
  ext y
  rw [Submodule.mem_map]
  obtain ⟨x,rfl⟩ := T.iso.surjective y
  simp only [LinearEquiv.coe_coe,T.iso.injective.eq_iff,exists_eq_right,
    AV.invSpace,LinearMap.mem_ker,LinearMap.sub_apply, Module.End.one_apply,
    sub_eq_zero, ← T.equivariance]

end Transport

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Finale
