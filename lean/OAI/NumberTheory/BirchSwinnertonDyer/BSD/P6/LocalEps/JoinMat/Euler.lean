module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.JoinDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Codo
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Volume.Volume

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Module
open scoped TensorProduct

namespace JoinMat
open Gear Coord

variable {K : Base p} {X Y : Word K} (M : JoinMat X Y)

open Polynomial
open scoped BSD.ModuleTop

variable {R : Type} [NormedField R] [NormedAlgebra ℚ_[p] R]

def snowBlock (ρ : K →ₐ[ℚ_[p]] R) (i j) :
    R ⊗[ℚ_[p]] Cris (base p) (X.V i) →ₗ[R]
    R ⊗[ℚ_[p]] Cris (base p) (Y.V j) :=
  ∑ m, ρ (letter K m) • ((M.fly i j).snow m).baseChange R

lemma snowBlock_tmul (ρ : K →ₐ[ℚ_[p]] R) (i j r x) :
    M.snowBlock ρ i j (r ⊗ₜ x) =
      ∑ m, ρ (letter K m) • (r ⊗ₜ (M.fly i j).snow m x) := by
  simp [snowBlock,LinearMap.sum_apply]

lemma snowBlock_inv (ρ : K →ₐ[ℚ_[p]] R) :
    Function.LeftInverse (roll (M.symm.snowBlock ρ)) (roll (M.snowBlock ρ)) :=
  M.snow_law.tensor ρ _ _ (M.snowBlock_tmul ρ) (M.symm.snowBlock_tmul ρ)

def poler (X : Word K) (ρ : K →ₐ[ℚ_[p]] R) (a : R) (i : X.ι) :
    End R (R ⊗[ℚ_[p]] Cris (base p) (X.V i)) :=
  1 - X.factor ρ a i • (Cris.phi (base p) (X.V i)).baseChange R

lemma snowBlock_poler (ρ : K →ₐ[ℚ_[p]] R) (a : R) (i j x) :
    poler Y ρ a j (M.snowBlock ρ i j x) = M.snowBlock ρ i j (poler X ρ a i x) := by
  induction x with
  | add _ _ hx hy => simp [hx, hy]
  | tmul r x =>
    simp only [poler,LinearMap.sub_apply,End.one_apply,LinearMap.smul_apply,
      map_sub, sub_right_inj, map_smul,Word.factor]
    rw [mul_comm _ a,mul_comm _ a,mul_smul,mul_smul]
    apply congrArg (a • ·)
    simp only [LinearMap.baseChange_tmul,snowBlock_tmul, map_sum, map_smul,
      Finset.smul_sum, ← mul_smul, ← map_mul]
    simp_rw [mul_comm _ (letter K _)]
    exact shuffle ρ (TensorProduct.mk _ _ _ r) ((M.fly i j).snow_phi · x)

lemma poler_det (X : Word K) (ρ : K →ₐ[ℚ_[p]] R) (a : R) :
    LinearMap.det (LinearMap.piMap (poler X ρ a)) =
      ∏ i, aeval (X.factor ρ a i) (euler (X.V i)) := by
  simp_rw [aeval_euler]
  exact BSDSpec.Abelian.Volume.det_pi (poler X ρ a)

include M in
lemma prod_euler_impl (ρ : K →ₐ[ℚ_[p]] R) (a : R) :
    ∏ i, aeval (X.factor ρ a i) (euler (X.V i)) =
      ∏ i, aeval (Y.factor ρ a i) (euler (Y.V i)) := by
  rw [← poler_det, ← poler_det]
  let e : _ ≃ₗ[R] _ := _root_.LinearEquiv.ofLinearMap (roll (M.snowBlock ρ)) (roll (M.symm.snowBlock ρ))
    (LinearMap.ext (M.symm.snowBlock_inv ρ)) (LinearMap.ext (M.snowBlock_inv ρ))
  rw [← LinearMap.det_conj _ e]
  congr 1
  apply LinearMap.ext; intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.coe_coe,e.symm_apply_apply]
  change roll (M.snowBlock ρ) _ = LinearMap.piMap (poler Y ρ a) (roll (M.snowBlock ρ) x)
  funext j
  rw [roll_apply]
  change _ = poler Y ρ a j (roll (M.snowBlock ρ) x j)
  rw [roll_apply,map_sum]
  simp_rw [snowBlock_poler]; rfl


def contra (X : Word K) : Word K where
  ι := X.ι
  V i := (X.V i).tateDual p
  b i := (X.b i).codo
  c i := (X.c i)⁻¹

lemma join_gal_cancel (g : Gp p) (x) :
    JoinRing.gal K g (JoinRing.gal K g⁻¹ x) = x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ hx hy => simp [hx,hy]
  | tmul => simp

lemma transpose_join {m : X.Mat Y} (h : IsJoin m) :
    IsJoin (X := contra Y) (Y := contra X) (Matrix.transpose m) where
  gal g j i b a := by
    have h' := congrArg (JoinRing.gal K g) (h.gal g⁻¹ i j a b)
    have lin (a : ℚ_[p]) (x) : JoinRing.gal K g (a • x) = a • JoinRing.gal K g x :=
      map_smul ((JoinRing.gal K g).restrictScalars ℚ_[p]) a x
    simp_rw [map_sum, lin, join_gal_cancel] at h'
    change (∑ k, (Y.b j).codo.ρ g b k • JoinRing.gal K g (m ⟨i,a⟩ ⟨j,k⟩)) =
      ∑ k, (X.b i).codo.ρ g k a • m ⟨i,k⟩ ⟨j,b⟩
    simp_rw [ρ_codo, mul_smul, ← Finset.smul_sum]
    exact congrArg (_ • ·) h'.symm
  phi j i := by
    change (((Y.c j.1)⁻¹ : Kˣ) : K) • JoinRing.phi K (m i j) = ((((X.c i.1)⁻¹) : Kˣ) : K) • m i j
    simp only [Units.val_inv_eq_inv_val]
    rw [inv_smul_eq_iff₀ (Y.c j.1).ne_zero, smul_comm,
      eq_inv_smul_iff₀ (X.c i.1).ne_zero]
    exact h.phi i j

def mirrored : JoinMat (contra X) (contra Y) where
  mat := Matrix.transpose M.inv
  inv := Matrix.transpose M.mat
  mat_mul_inv := by
    change Matrix.transpose M.inv * Matrix.transpose M.mat = 1
    rw [← Matrix.transpose_mul, M.mat_mul_inv, Matrix.transpose_one]
  inv_mul_mat := by
    change Matrix.transpose M.mat * Matrix.transpose M.inv = 1
    rw [← Matrix.transpose_mul, M.inv_mul_mat, Matrix.transpose_one]
  mat_join := transpose_join M.inv_join
  inv_join := transpose_join M.mat_join

include M in
lemma prod_euler_dual_impl (ρ : K →ₐ[ℚ_[p]] R) (a : R) :
    ∏ i, aeval (X.factor ρ a i)⁻¹ (euler ((X.V i).tateDual p)) =
      ∏ i, aeval (Y.factor ρ a i)⁻¹ (euler ((Y.V i).tateDual p)) := by
  have hh (Z : Word K) (i : Z.ι) :
      (Z.factor ρ a i)⁻¹ = (contra Z).factor ρ a⁻¹ i := by
    simp [contra,Word.factor,mul_comm]
  simp_rw [hh]
  exact M.mirrored.prod_euler_impl ρ a⁻¹

include M in
lemma sum_rank_impl :
    ∑ i, Module.finrank ℚ_[p] (X.V i) = ∑ i, Module.finrank ℚ_[p] (Y.V i) := by
  have hr (Z : Word K) :
      (∑ i, finrank ℚ_[p] (Z.V i)) = finrank (JoinRing K) (Z.IX → JoinRing K) := by
    rw [finrank_fintype_fun_eq_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ => finrank_eq_card_basis (Z.b i).b
  rw [hr X, hr Y]
  exact LinearEquiv.finrank_eq (_root_.LinearEquiv.ofLinearMap
    (Matrix.toLin' M.inv) (Matrix.toLin' M.mat)
    (by rw [← Matrix.toLin'_mul,M.inv_mul_mat,Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul,M.mat_mul_inv,Matrix.toLin'_one]))
end JoinMat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
