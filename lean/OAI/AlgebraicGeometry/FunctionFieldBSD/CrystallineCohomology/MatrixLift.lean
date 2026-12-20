module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.LinearBasics
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
/-!
# Lifting matrix factorizations of projectors
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]
  {ρ : T →+* S} {I J : Type}

lemma Reduction.matrix_surj (r : Reduction p ρ) (A : Matrix J I S) :
    ∃ B : Matrix J I T, B.map ρ = A := by
  choose b hb using fun j i => r.surjective (A j i)
  exact ⟨Matrix.of b,Matrix.ext hb⟩

lemma mmap_one [DecidableEq I] (φ : T →+* S) : (1 : Matrix I I T).map φ = 1 :=
  Matrix.map_one _ (map_zero φ) (map_one φ)

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

lemma matrix_unit (g : WC p T) (r : Reduction p ρ) {A : Matrix I I T}
    (e : A.map ρ = 1) : IsUnit A := by
  have : ρ A.det = 1 := (ρ.map_det A).trans (by
    change (A.map ρ).det = 1
    rw [e,Matrix.det_one])
  obtain ⟨x,hx⟩ := r.eq_iff.mp (this.trans (map_one ρ).symm)
  rw [Matrix.isUnit_iff_isUnit_det,sub_eq_iff_eq_add.mp hx]
  exact Ideal.mem_jacobson_bot.mp g.mem_jacobson x

lemma lift_matrix_factorization (g : WC p T) (r : Reduction p ρ)
    (e : Matrix J J T) (ee : e * e = e)
    (a : Matrix J I S) (b : Matrix I J S) (ba : b * a = 1) (ab : a * b = e.map ρ) :
    ∃ (i : Matrix J I T) (j : Matrix I J T),
      i.map ρ = a ∧ j.map ρ = b ∧ j * i = 1 ∧ i * j = e := by
  obtain ⟨A,hA⟩ := r.matrix_surj a
  obtain ⟨B,hB⟩ := r.matrix_surj b
  let i := e * A
  have ei : e * i = i := by rw [← Matrix.mul_assoc,ee]
  have hi : i.map ρ = a := by rw [Matrix.map_mul,hA,← ab,Matrix.mul_assoc,ba,Matrix.mul_one]
  have h : (B * i).map ρ = 1 := by rw [Matrix.map_mul,hB,hi,ba]
  obtain ⟨d,hd⟩ := (matrix_unit g r h).exists_left_inv
  have d1 : d.map ρ = 1 := by
    rw [← Matrix.mul_one (d.map ρ),← h,← Matrix.map_mul,hd,mmap_one,h]
  let j := d * (B * e)
  have hj : j.map ρ = b := by
    rw [Matrix.map_mul,Matrix.map_mul,hB,d1,← ab,← Matrix.mul_assoc b,ba,
      Matrix.one_mul,Matrix.one_mul]
  have je : j * e = j := by rw [Matrix.mul_assoc,Matrix.mul_assoc,ee]
  have ji : j * i = 1 := by rw [Matrix.mul_assoc,Matrix.mul_assoc,ei,hd]
  refine ⟨i,j,hi,hj,ji,?_⟩
  have u : IsUnit (1 - (e - i * j)) := matrix_unit g r (by
    rw [Matrix.map_sub _ (map_sub ρ),mmap_one,Matrix.map_sub _ (map_sub ρ),
      Matrix.map_mul,hi,hj,ab,sub_self,sub_zero])
  apply u.mul_left_cancel
  rw [← Matrix.mul_assoc _ i j,Matrix.sub_mul,Matrix.one_mul,
    Matrix.sub_mul e (i * j),ei,
    Matrix.mul_assoc i j,ji,Matrix.mul_one,sub_self,sub_zero]
  rw [sub_mul,one_mul,sub_mul,ee,Matrix.mul_assoc i j,je]
  abel

omit [Fintype J] [DecidableEq J]

omit [Fintype I] in
lemma map_single_one (φ : T →+* S) (i : I) :
    φ ∘ Pi.single i (1 : T) = Pi.single i 1 := by
  funext j; by_cases e : j = i <;> simp [e]

lemma map_matrix_of_comm (φ : T →+* S) {f : (I → T) →ₗ[T] (J → T)}
    {g : (I → S) →ₗ[S] (J → S)} (h : ∀ v, φ ∘ f v = g (φ ∘ v)) :
    f.toMatrix'.map φ = g.toMatrix' := by
  ext j i
  rw [Matrix.map_apply,LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply,
    ← map_single_one φ,← h]
  rfl

lemma map_toLin_map (A : Matrix J I D) {s : D →+* T} {t : D →+* S}
    (φ : T →+* S) (e : φ.comp s = t) (v : I → T) :
    φ ∘ (A.map s).toLin' v = (A.map t).toLin' (φ ∘ v) := by
  subst t
  exact funext (φ.map_mulVec (A.map s) v)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
