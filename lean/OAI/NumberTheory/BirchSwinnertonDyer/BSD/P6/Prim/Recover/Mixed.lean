module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Places
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res

/-!
# Mixed trace calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Recover

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common
open Nat (Primes)

attribute [local instance 2000] AlgebraicClosure.instAlgebra
variable [Palette]

open scoped TensorProduct

abbrev AK := refE.bc (algebraMap ℚ gField)

variable (p : Primes)

def toT : Gauss ℤ_[p] ≃ₗ[ℤ_[p]] AK.Tp p :=
  (alpha ℤ_[p]).symm.trans ((refE.tateCofEquiv p).trans
    (refE.resTp p gaussEmb).toLinearEquiv)

theorem act_toT (σ : GalAbs gField) (z : Gauss ℤ_[p]) :
    AK.ρT p σ (toT p z) = toT p ((beta p (gaussGal σ)).val * z) := by
  refine ((refE.resTp p gaussEmb).comm σ _).symm.trans (congrArg _ ?_)
  change refE.ρT p (gaussGal σ) (refE.tateCofEquiv p ((alpha ℤ_[p]).symm z)) =
    refE.tateCofEquiv p ((alpha ℤ_[p]).symm _)
  rw [← GS.tateCofEquiv_act]
  refine congrArg _ ((alpha ℤ_[p]).injective ?_)
  rw [alpha_act, skew_pos (gaussGal_mem σ)]
  simp

theorem toT_apply (z : Gauss ℤ_[p]) (n) :
    toT p z n = refE.mapPts gaussEmb (tor _ (gRed p n z)) := by
  change refE.resTp p gaussEmb (refE.tateCofEquiv p ((alpha ℤ_[p]).symm z)) n = _
  rw [GS.resTp_apply, tate_eval, LinearEquiv.apply_symm_apply]

theorem cm_toT (a : Gauss ℤ) (z : Gauss ℤ_[p]) :
    (cmEnd a).onTp p (toT p z) = toT p (gCast _ a * z) := by
  ext n
  change (cmEnd a).app _ (toT p z n) = toT p (gCast _ a * z) n
  rw [toT_apply,toT_apply,map_mul,gRed_cast,←cm_tor]
  exact (cmEnd a).naturality _ gaussClosure.toAlgHom.comp_algebraMap _

theorem tr_mul (x : Gauss ℤ_[p]) :
    LinearMap.trace ℤ_[p] _ (LinearMap.mulLeft ℤ_[p] x) = gTrace x := by
  let Q := QuadraticAlgebra.basis (paramA : ℤ_[p]) paramB
  have q0 : Q 0 = 1 := by
    apply Q.repr.injective
    ext i; rw [Module.Basis.repr_self]
    fin_cases i <;> simp [Q, QuadraticAlgebra.basis_repr_apply]
  have q1 : Q 1 = gI := by
    apply Q.repr.injective
    ext i; rw [Module.Basis.repr_self]
    fin_cases i <;> simp [Q, QuadraticAlgebra.basis_repr_apply]
  rw [LinearMap.trace_eq_matrix_trace _ Q, Matrix.trace_fin_two,
    LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,q0,q1]
  simp [Q, QuadraticAlgebra.basis_repr_apply,gTrace_apply,two_mul,add_assoc]

theorem tr_V (a : Gauss ℤ) (σ : GalAbs gField) :
    LinearMap.trace ℚ_[p] _ ((cmEnd a).onVp p * AK.ρV p σ) =
      algebraMap ℤ_[p] ℚ_[p] (gTrace (gCast _ a * (beta p (gaussGal σ)).val)) := by
  let b := (QuadraticAlgebra.basis (paramA : ℤ_[p]) paramB).map (toT p)
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  rw [← tr_mul, ← LinearMap.trace_conj' _ (toT p), ← LinearMap.trace_baseChange]
  congr 1
  have eq : (toT p).conj
      (LinearMap.mulLeft ℤ_[p] (gCast _ a * (beta p (gaussGal σ)).val)) =
      (cmEnd a).onTp p * AK.ρT p σ := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (toT p).surjective x
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,
      LinearMap.mulLeft_apply, Module.End.mul_apply, act_toT, mul_assoc]
    exact (cm_toT p a _).symm
  rw [eq, LinearMap.baseChange_mul]; rfl

variable {p q : Primes} {w : FPlace gField}

theorem full (hq : Sound q) (hp : p ≠ q) (hw : w.p = q) :
    inertiaSpace (AK.ρV p) w.inertia = ⊤ := by
  refine top_unique fun x _ => (mem_inertiaSpace ..).mpr fun g hg => ?_
  obtain ⟨t,h⟩ := exists_shadow q w hw
  have b : beta p (gaussGal g) = 1 := by
    have e := beta_inertia hq hp ((h.inertia g).mpr hg)
    rwa [beta_conjugate p t (gaussGal_mem g), EmbeddingLike.map_eq_one_iff] at e
  have k : AK.ρT p g = 1 := by
    apply LinearMap.ext
    intro y
    obtain ⟨y,rfl⟩ := (toT p).surjective y
    rw [act_toT,b]; simp
  change (AK.ρT p g).baseChange ℚ_[p] x = x
  rw [k,LinearMap.baseChange_one]; rfl

theorem tr_I (a : Gauss ℤ) (hq : Sound q) (hp : p ≠ q) (hw : w.p = q) :
    AK.traceVpI p w 1 ((1 : ℚ_[p]) ⊗ₜ cmEnd a) =
      algebraMap ℤ_[p] ℚ_[p]
        (gTrace (gCast _ a * (beta p (gaussGal w.arithFrob⁻¹)).val)) := by
  let M := inertiaSpace (AK.ρV p) w.inertia
  let e : M ≃ₗ[ℚ_[p]] AK.Vp p := LinearEquiv.ofBijective M.subtype ⟨Subtype.val_injective,
    fun x => ⟨⟨x, by unfold M; rw [full hq hp hw]; trivial⟩,rfl⟩⟩
  rw [GS.traceVpI_apply,pow_one, ← LinearMap.trace_conj' _ e, ← tr_V]
  congr 1
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Module.End.mul_apply,
    Module.End.mul_apply]
  change (AK.actVp p (1 ⊗ₜ cmEnd a) (frobOp true _ _ x).val) = _
  rw [GS.actVp_tmul,one_smul,frobOp_apply]
  rfl

theorem mixed (a : Gauss ℤ) (hq : Sound q) (hw : w.p = q) :
    ∃ r : ℚ, ∀ p : Primes, p ≠ q →
      algebraMap ℤ_[p] ℚ_[p]
        (gTrace (gCast _ a * (beta p (gaussGal w.arithFrob⁻¹)).val)) = r := by
  obtain ⟨r,hr⟩ := AK.eulerCompatible.mixed_rat w 1 (cmEnd a)
  refine ⟨r,fun p hp => ?_⟩
  let := padicComplex p
  apply (algebraMap ℚ_[p] ℂ).injective
  rw [map_ratCast, ← hr, AK.eulerCompatible.mixed_eq_map w p (hw.symm ▸ hp),tr_I _ hq hp hw]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Recover
