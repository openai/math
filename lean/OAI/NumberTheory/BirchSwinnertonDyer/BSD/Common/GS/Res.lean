module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Exact

/-!
# Tate modules and base change
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct RepNotation
namespace BSD.Common.GS

variable {K L M : Type} [Field K] [Field L] [Field M]
  (G : GS K) [G.FiniteType] [G.IsSmooth]

section

variable [IsAlgClosed L] {a : K →+* L} {b : K →+* M}
  (p : Nat.Primes) [NeZero (p.val : K)]

lemma bijective_tate_map (i : L →+* M) (h : i.comp a = b) :
    Function.Bijective (Tate.map (p := p) (G.map i h)) := by
  let := a.toAlgebra
  have := NeZero.of_faithfulSMul K L p.val
  apply Tate.map_bijective
  intro n
  have : NeZero ((p.val ^ n : ℕ) : L) := by rw [Nat.cast_pow]; infer_instance
  exact G.bijective_ntors_map _ _ _

end

section Tate

variable [Algebra K L]
  {H : GS K} [H.FiniteType] [H.IsSmooth]
  (p : Nat.Primes) [NeZero (p.val : K)]
  (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

/-- Base change of Tate representations along a prolongation. -/
def resTp :
    (G.ρT p).pull (GalAbs.restrict i).toMonoidHom ≃ᵣ (G.bc (algebraMap K L)).ρT p :=
  .ofLinearEquiv
    (LinearEquiv.ofBijective (Tate.map (G.mapPts i)) (G.bijective_tate_map p _ _))
    (fun _ _ => Tate.ext fun _ => mapPts_galRestrict i G _ _)

lemma resTp_apply (x : G.Tp p) (n : ℕ) :
    G.resTp p i x n = G.mapPts i (x n) := rfl

lemma resTp_natural (f : G ⟶ H) (x : G.Tp p) :
    H.resTp p i (f.onTp p x) =
      (f.bc (algebraMap K L)).onTp p (G.resTp p i x) :=
  Tate.ext fun _ => (f.onPts_mapPts i _).symm

def resVp :
    (G.ρV p).pull (GalAbs.restrict i).toMonoidHom ≃ᵣ (G.bc (algebraMap K L)).ρV p :=
  .ofLinearEquiv ((G.resTp p i).toLinearEquiv.baseChange _ _ _ _) (fun σ x => by
    induction x using _root_.TensorProduct.inductionOn with
    | add => simp_all
    | tmul a x =>
      exact congrArg (TensorProduct.tmul _ a) ((G.resTp p i).comm σ x))

lemma resVp_tmul (a : ℚ_[p]) (x : G.Tp p) :
    G.resVp p i (a ⊗ₜ x) = a ⊗ₜ G.resTp p i x := rfl

lemma resVp_natural (f : G ⟶ H) (x : G.Vp p) :
    H.resVp p i (f.onVp p x) =
      (f.bc (algebraMap K L)).onVp p (G.resVp p i x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add => simp_all
  | tmul => rw [onVp_tmul, resVp_tmul, resVp_tmul, onVp_tmul, resTp_natural]

def resTpRep : (G.TpRep p).res (GalAbs.restrict i) ≅
    (G.bc (algebraMap K L)).TpRep p :=
  have := NeZero.of_faithfulSMul K L p.val
  CRep.isoOfRepEquiv (G.resTp p i)

lemma resTpRep_hom (x : G.Tp p) :
    (G.resTpRep p i).hom x = G.resTp p i x := rfl

open scoped BSD.ModuleTop in
def resVpRep [NeZero (p.val : L)] :
    (G.VpRep p).res (GalAbs.restrict i) ≅ (G.bc (algebraMap K L)).VpRep p :=
  CRep.isoOfRepEquiv (G.resVp p i)

lemma resVpRep_hom [NeZero (p.val : L)] (x : G.Vp p) :
    (G.resVpRep p i).hom x = G.resVp p i x := rfl

variable [Algebra ℚ_[p] ℂ]

def resVpC :
    (G.ρVC p).pull (GalAbs.restrict i).toMonoidHom ≃ᵣ (G.bc (algebraMap K L)).ρVC p :=
  .ofLinearEquiv ((G.resVp p i).toLinearEquiv.baseChange _ _ _ _) (fun σ x => by
    induction x using _root_.TensorProduct.inductionOn with
    | add => simp_all
    | tmul a x =>
      exact congrArg (TensorProduct.tmul _ a) ((G.resVp p i).comm σ x))

lemma resVpC_tmul (a : ℂ) (x : G.Vp p) :
    G.resVpC p i (a ⊗ₜ x) = a ⊗ₜ G.resVp p i x := rfl

lemma resVpC_natural (f : G ⟶ H) (x : G.VpC p) :
    H.resVpC p i (f.onVpC p x) =
      (f.bc (algebraMap K L)).onVpC p (G.resVpC p i x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add => simp_all
  | tmul => rw [onVpC_tmul, resVpC_tmul, resVpC_tmul, onVpC_tmul, resVp_natural]

end Tate

def discreteTargetIso {R D : Type} [CommRing R] [Group D] [TopologicalSpace D]
    {X Y : CRep R D} [DiscreteTopology Y] (f : X ⟶ Y) (hf : Function.Bijective f) :
    X ≅ Y :=
  let e := LinearEquiv.ofBijective f.hom hf
  { hom := f
    inv := ⟨e.symm.toLinearMap, fun g y => by
      change e.symm _ = X.ρ g (e.symm y)
      apply e.injective
      rw [e.apply_symm_apply]
      change _ = f _
      rw [f.comm]
      exact congrArg (Y.ρ g) (e.apply_symm_apply y).symm, continuous_of_discreteTopology⟩
    hom_inv_id := CRep.hom_ext e.symm_apply_apply
    inv_hom_id := CRep.hom_ext e.apply_symm_apply }

section Tors

variable [Algebra K L]

def resCtors (n : ℕ) [NeZero (n : K)] (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    (G.galPts.ctors n).res (GalAbs.restrict i) ≅
      (G.bc (algebraMap K L)).galPts.ctors n :=
  have := NeZero.of_faithfulSMul K (AlgebraicClosure K) n
  discreteTargetIso ((G.galPtsRes i).ctors n) (G.bijective_ntors_map _ _ n)

lemma resCtors_hom_val (n : ℕ) [NeZero (n : K)] (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (x : G.galPts.ctors n) :
    ((G.resCtors n i).hom x).val = G.galPtsRes i x.val := rfl

variable (p : Nat.Primes) [NeZero (p.val : K)] (n : ℕ)
  (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

def resCtorsP :
    (G.galPts.ctorsP p n).res (GalAbs.restrict i) ≅
      (G.bc (algebraMap K L)).galPts.ctorsP p n :=
  have := NeZero.of_faithfulSMul K (AlgebraicClosure K) p.val
  have : NeZero ((p.val ^ n : ℕ) : AlgebraicClosure K) := by rw [Nat.cast_pow]; infer_instance
  discreteTargetIso ((G.galPtsRes i).ctorsP p n) (G.bijective_ntors_map _ _ _)

lemma resCtorsP_hom_val (x : G.galPts.ctorsP p n) :
    ((G.resCtorsP p n i).hom x).val = G.galPtsRes i x.val := rfl

lemma res_galProj :
    (G.galProj p n).res (GalAbs.restrict i) ≫ (G.resCtorsP p n i).hom =
      (G.resTpRep p i).hom ≫ (G.bc (algebraMap K L)).galProj p n := rfl

end Tors

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
