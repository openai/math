module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Reduction
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Completion
import OAI.NumberTheory.Transcendence.Deep.Et.Hensel
import Mathlib.RingTheory.Etale.Field

/-!
# Model the local factor on the special fiber

Néron's DVR property followed by reduction.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly

variable {B : Base} (v : B.V)

lemma unram_place : Nonempty (Unram v.K v.cres) := by
  let := (ZMod.castHom (dvd_refl B.p) v.k).toAlgebra
  let := (ZMod.castHom (dvd_refl B.p) v.Ô).toAlgebra
  have : Algebra.FormallyEtale (ZMod B.p) v.k := .of_isSeparable ..
  have : Algebra.Smooth (ZMod B.p) v.k :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have : HenselianLocalRing v.Ô :=
    ⟨fun _ hf _ hx hd => HenselianRing.is_henselian _ hf _ hx (hd.map _)⟩
  let f : v.k →ₐ[ZMod B.p] (IsLocalRing.ResidueField v.Ô) :=
    ⟨v.resEquiv.toRingHom, DFunLike.congr_fun (Subsingleton.elim
      (v.resEquiv.toRingHom.comp (algebraMap _ _)) (algebraMap (ZMod B.p) _))⟩
  obtain ⟨g,hg⟩ := Hensel.smooth_lift f
  let := g.toRingHom.toAlgebra
  let r : v.Ô →ₐ[v.k] v.k := ⟨v.cres, fun x => v.resEquiv.symm_apply_eq.mpr (hg x)⟩
  exact unram_nonempty _ r

local instance locAlg : Algebra B.K v.K := v.loc.toAlgebra

abbrev specialPt := Sp.pt (algebraMap v.k (AlgebraicClosure v.k))

namespace Unram

variable {v} (u : Unram v.K v.cres)

lemma fr_pt : (specialPt v).map u.fr = specialPt v := by
  rw [specialPt, Sp.pt_map]
  exact congrArg _ (RingHom.ext u.fr.commutes)

private abbrev pR := v.localPt.map (u.i.comp v.completion)

private lemma pR_generic :
    u.pR.map (algebraMap u.R u.F) = B.η.hom.pt (u.gen B.K) := by
  rw [pR, Scheme.pt.map_map, ← RingHom.comp_assoc, u.iF, RingHom.comp_assoc]
  change v.localPt.map ((algebraMap _ _).comp (v.cincl.comp v.completion)) = _
  rw [← v.loc_incl, ← RingHom.comp_assoc, ← Scheme.pt.map_map, v.localPt_incl]
  rfl

private lemma pR_special : u.pR.map u.res = v.pt.hom.pt (specialPt v) := by
  rw [pR, Scheme.pt.map_map, ← RingHom.comp_assoc, u.res_i,
    RingHom.comp_assoc, v.cres_completion, ← Scheme.pt.map_map]
  rfl

variable [AGp.DualTheory] [Neron] {A : AGp (Sp B.K)}

lemma special_model (a : A.AbVar) (N : NeronModel B.η.hom A)
    {G : AGp (Sp v.k)} (c : AGp.Cart v.pt.hom G N.G)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : B.K) ≠ 0) :
    Models A v.K v.q ℓ (G.map _ u.fr_pt) := by
  have := N.smooth
  let sF := B.η.hom.pt (u.gen B.K)
  let sC := v.pt.hom.pt (specialPt v)
  have F : sF.map u.τ = sF := by unfold sF; rw [← Scheme.pt.pt_map, u.gen_map]
  have C : sC.map u.fr = sC := by unfold sC; rw [← Scheme.pt.pt_map, u.fr_pt]
  have R : u.pR.map u.φ = u.pR := by
    rw [pR, Scheme.pt.map_map, ← RingHom.comp_assoc, u.φi]
  have mF : Models A v.K v.q ℓ (N.G.map _ F) :=
    (transfer (N.cart.pt rfl).toAddMonoidHom
      (Tate.map_bijective _ (N.cart.pt rfl).bijective)
      (N.cart.pt_map rfl rfl _ u.gen_map F)).mp (u.model a hℓ)
  have dvr := Neron.dvr B a N v (u.i.comp v.completion)
    (by rw [← Ideal.map_map, ← v.completion_maximal, u.max]) rfl u.pR_generic
  have mR : Models A v.K v.q ℓ (N.G.map _ R) := by
    refine (transfer _ (Tate.map_bijective ℓ dvr) ?_).mpr mF
    intro x
    rw [AGp.map_map, AGp.map_map]
    exact DFunLike.congr_fun (AGp.map_congr u.τφ.symm) x
  have mC : Models A v.K v.q ℓ (N.G.map _ C) := by
    let f : B.k →+* Γ(B.X, ⊤) := ((Scheme.ΓSpecIso (.of B.k)).inv ≫ B.π.appTop).hom
    have hb : IsUnit (ℓ : B.k) := isUnit_iff_ne_zero.mpr ((map_ne_zero B.const).mp
      (by rw [map_natCast]; exact hℓ))
    have h : IsUnit (ℓ : Γ(B.X, ⊤)) := by rw [← map_natCast f]; exact hb.map f
    refine (transfer _ (reduction h _ u.surj u.pR_special) ?_).mp mR
    intro x
    rw [AGp.map_map, AGp.map_map]
    exact DFunLike.congr_fun (AGp.map_congr u.fr_res.symm) x
  exact (transfer (c.pt rfl).toAddMonoidHom (Tate.map_bijective _ (c.pt rfl).bijective)
    (c.pt_map rfl rfl _ u.fr_pt C)).mpr mC

end Unram
end OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly
