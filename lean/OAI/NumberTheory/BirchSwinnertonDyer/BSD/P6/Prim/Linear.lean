module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Skew
public import Mathlib.LinearAlgebra.Trace

/-!
# Quadratic coordinates and semilinear operators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Plate]

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R S : Type*} [CommRing R] [CommRing S]

open Classical in
theorem semilinear (e : (ι → R) ≃ₗ[R] Gauss R)
    (g : GalAbs ℚ) (A : Matrix ι ι R) (b : Gauss R)
    (h : ∀ v, e (A *ᵥ v) = b * skew g (e v)) :
    A.det = (gChar g).val * b.norm ∧
    A.trace = if g ∈ gSub then gTrace b else 0 := by
  let Q := QuadraticAlgebra.basis (paramA : R) paramB
  have q0 : Q 0 = 1 := by
    apply Q.repr.injective
    ext i; rw [Module.Basis.repr_self]
    fin_cases i <;> simp [Q, QuadraticAlgebra.basis_repr_apply]
  have q1 : Q 1 = gI := by
    apply Q.repr.injective
    ext i; rw [Module.Basis.repr_self]
    fin_cases i <;> simp [Q, QuadraticAlgebra.basis_repr_apply]
  let B := Q.map e.symm
  have eqn (i j : Fin 2) :
      LinearMap.toMatrix B B (toLin' A) i j =
      ![(b * skew g (Q j)).re, (b * skew g (Q j)).im] i := by
    rw [LinearMap.toMatrix_apply]
    simp only [B, Module.Basis.map_repr, Module.Basis.map_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm, toLin'_apply, h, LinearEquiv.apply_symm_apply]
    exact congrFun (QuadraticAlgebra.basis_repr_apply ..) i
  have et : LinearMap.trace R _ (toLin' A) = A.trace := by
    rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R ι)]
    simp
  rw [← LinearMap.det_toLin', ← et, ← LinearMap.det_toMatrix B,
    LinearMap.trace_eq_matrix_trace R B, det_fin_two, trace_fin_two]
  by_cases hg : g ∈ gSub
  · simp [eqn, q0, q1, hg, gN_formula, gTrace_apply, skew_pos hg, (gChar_eq_one g).mpr hg]
    constructor <;> ring
  · simp [eqn, q0, q1, hg, gN_formula, skew_neg hg, (gChar_eq_neg g).mpr hg]
    constructor <;> ring

variable (e : (ι → ℤ) ≃ₗ[ℤ] Gauss ℤ)

private def forward : (ι → R) →ₗ[R] Gauss R :=
  (Pi.basisFun R ι).constr R (fun i => gCast _ (e (Pi.single i 1)))

private def back : Gauss R →ₗ[R] (ι → R) where
  toFun z i := z.re * e.symm 1 i + z.im * e.symm gI i
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

private theorem forward_apply (v : ι → R) :
    forward e v = ∑ i, v i • gCast _ (e (Pi.single i 1)) := by
  rw [forward, Module.Basis.constr_apply_fintype]
  simp

private theorem forward_int (v : ι → ℤ) :
    forward e (fun i => (v i : R)) = gCast _ (e v) := by
  have h : ∑ i, v i • Pi.single i (1 : ℤ) = v := by
    ext; simp [Pi.single_apply]
  rw [forward_apply]
  conv_rhs => rw [← h]
  simp only [map_sum, map_zsmul]
  simp [Algebra.smul_def]

omit [Fintype ι] [DecidableEq ι] in
private theorem back_int (z : Gauss ℤ) :
    back e (gCast R z) = (fun i => (e.symm z i : R)) := by
  ext i
  simp only [back, LinearMap.coe_mk, AddHom.coe_mk, re_gCast, im_gCast]
  conv_rhs => rw [← re_add_im_gI z]
  simp only [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul]

omit [Plate] in
theorem pi_int_ext {M : Type*} [AddCommMonoid M] [Module R M]
    (f g : (ι → R) →ₗ[R] M)
    (h : ∀ v : ι → ℤ, f (fun i => (v i : R)) = g (fun i => (v i : R))) :
    f = g := by
  apply (Pi.basisFun R ι).ext
  intro i
  rw [show Pi.basisFun R ι i = (fun j => (((Pi.single i 1 : ι → ℤ) j) : R)) by
    ext; simp [Pi.single_apply]]
  exact h _

theorem gauss_int_ext {M : Type*} [AddCommMonoid M] [Module R M]
    (f g : Gauss R →ₗ[R] M) (h : ∀ z, f (gCast R z) = g (gCast R z)) :
    f = g := by
  apply LinearMap.ext
  intro z
  rw [← re_add_im_gI z, ← gCast_gI, ← map_one (gCast R)]
  simp only [map_add, map_smul, h]

variable (R) in
@[no_expose] def extendGauss : (ι → R) ≃ₗ[R] Gauss R :=
  _root_.LinearEquiv.ofLinearMap (forward e) (back e)
    (gauss_int_ext _ _ fun z => by
      rw [LinearMap.comp_apply, back_int, forward_int, LinearEquiv.apply_symm_apply]
      rfl)
    (pi_int_ext _ _ fun v => by
      rw [LinearMap.comp_apply, forward_int, back_int, LinearEquiv.symm_apply_apply]
      rfl)

theorem extendGauss_int : extendGauss ℤ e = e :=
  LinearEquiv.ext fun v => by
    have hc (z : Gauss ℤ) : gCast ℤ z = z := by ext <;> simp
    change forward e v = _
    simpa [hc] using forward_int (R := ℤ) e v

theorem extendGauss_map (f : R →+* S) (v : ι → R) :
    extendGauss S e (f ∘ v) = gMap f (extendGauss R e v) := by
  change forward e _ = gMap f (forward e _)
  simp [forward_apply]

omit [Plate] in
theorem pi_int_induction {P : (ι → R) → Prop} (w : ι → R)
    (cast : ∀ v : ι → ℤ, P (fun i => (v i : R)))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : R) x, P x → P (r • x)) :
    P w := by
  let v (i : ι) : ι → ℤ := Pi.single i 1
  have h : w = ∑ i, w i • (fun j => (v i j : R)) := by ext; simp [v, Pi.single_apply]
  rw [h]
  exact Finset.sum_induction _ P (fun x y => add x y)
    (by simpa [show (fun _ : ι => (0 : R)) = 0 from rfl] using cast 0)
    (fun _ _ => smul _ _ (cast _))

theorem gauss_int_induction {P : Gauss R → Prop} (z : Gauss R)
    (cast : ∀ a, P (gCast R a))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : R) x, P x → P (r • x)) :
    P z := by
  rw [← re_add_im_gI z, ← gCast_gI, ← map_one (gCast R)]
  exact add _ _ (smul _ _ (cast _)) (smul _ _ (cast _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
