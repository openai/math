module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Kit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ShiftGauge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Projection
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Scalar
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CoordinateExists

/-!
# Tensor invariant theory by natural endomorphisms

For a tensor kit, the orthogonal projection onto its Hom spaces respects
postcomposition by morphisms in the kit. Applying the projection at a fixed
domain and reading a single input and output column therefore gives a natural
endomorphism. Hence it's induced by a functional on the coordinate ring,
so it commutes with every intertwiner! Thus the projection respects postcomposition
by arbitrary intertwiners. Since the category has identities, the conclusion
is that *all* intertwiners were already present.

Prove a bit more: any f commuting with all (commutative) ring-valued
points centralizing the kit belongs to the kit. This stronger version is
for evaluation on a closed orbit.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step

noncomputable section

variable {n : ℕ} {E : Type} [NeZero n] {F : Family n E}
variable (K : TensorKit F) {A B C : Word n E}

@[expose] public def CommutesCentralizer (F : Family n E) (f : Mat A B ℂ) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra ℂ R] (x : D n E R),
    Centralizes F x → rho B x * extend R f = extend R f * rho A x

private lemma natural_strong (K : TensorKit F)
    (Q : naturals F) {f : Mat A B ℂ} (hf : CommutesCentralizer F f) :
    Q.val B * f = f * Q.val A := by
  obtain ⟨_, _, _, x, hx, ℓ, h⟩ := natural_universal K Q
  have e (W) : Q.val W = (rho W x).map ℓ := Matrix.ext (h W)
  rw [e, e, ← functional_mul_extend, ← functional_extend_mul, hf x hx]

private def column (K : TensorKit F) (i j : Idxs C) (W : Word n E) : Mat W W ℂ :=
  Matrix.of fun a b => K.proj (Matrix.single b j 1) a i

private lemma column_mul (i j : Idxs C) (f : Mat A B ℂ) (b a) :
    (column K i j B * f) b a = K.proj (f * Matrix.single a j (1 : ℂ)) b i := by
  have e : f * Matrix.single a j (1 : ℂ) =
      ∑ u, f u a • Matrix.single u j (1 : ℂ) := by
    ext x y
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single, ite_and]
  rw [e, map_sum, Matrix.sum_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

private lemma column_natural (i j : Idxs C) : Natural F (column K i j) := by
  intro A B f hf
  ext b a
  rw [column_mul, K.proj_mul_left hf]
  rfl

private lemma proj_post (f : Mat A B ℂ) (hf : CommutesCentralizer F f)
    (a : Idxs A) (j : Idxs C) :
    K.proj (f * Matrix.single a j (1 : ℂ)) = f * K.proj (Matrix.single a j (1 : ℂ)) := by
  ext b i
  have h : column K i j B * f = f * column K i j A :=
    natural_strong K ⟨_, column_natural K i j⟩ hf
  rw [← column_mul, h]
  rfl

public theorem mem_of_commutesCentralizer (K : TensorKit F) {f : Mat A B ℂ}
    (hf : CommutesCentralizer F f) : f ∈ F A B := by
  have e : K.proj (f * (1 : Mat A A ℂ)) = f * K.proj (1 : Mat A A ℂ) := by
    have one : (1 : Mat A A ℂ) = ∑ a, Matrix.single a a 1 := by
      ext i j
      simp [Matrix.one_apply, Matrix.sum_apply, Matrix.single, ite_and]
    rw [one, Matrix.mul_sum, map_sum, map_sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => proj_post K f hf _ _)
  rw [K.proj_of_mem K.one, Matrix.mul_one] at e
  exact e ▸ K.proj_mem f

end

public theorem generation : Generation := by
  intro n _ E _ F K
  obtain ⟨O⟩ := coordinateExists n E
  intro A B f hf
  change Intertwines f at hf
  exact mem_of_commutesCentralizer K (fun x _ => hf.extend O x)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
