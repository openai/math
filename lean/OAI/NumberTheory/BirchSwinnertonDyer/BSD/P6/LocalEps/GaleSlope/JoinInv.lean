module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlopeJoin

/-! # Join witness by spanning and dimension -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}

variable {K : Base p}

def galMx (X : Word K) (g : Gp p) : X.Mat X :=
  Matrix.blockDiagonal' (fun i => ((X.b i).ρ g).map (algebraMap _ _))

def cMx (X : Word K) : X.Mat X :=
  Matrix.diagonal fun i => algebraMap _ _ (X.c i.1 : K)

variable {X Y : Word K}


lemma galMx_mul (g : Gp p) (M : X.Mat Y) (i : X.ι) (a : (X.b i).ι) (j : Y.IX) :
    (galMx X g * M) ⟨i,a⟩ j = ∑ b, (X.b i).ρ g a b • M ⟨i,b⟩ j := by
  rw [Matrix.mul_apply, galMx, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [Algebra.smul_def]
  · intro k _ hk
    simp [Matrix.blockDiagonal'_apply, Ne.symm hk]
  · simp

lemma mul_galMx (g : Gp p) (M : X.Mat Y) (i : X.IX) (j : Y.ι) (b : (Y.b j).ι) :
    (M * galMx Y g) i ⟨j,b⟩ = ∑ a, (Y.b j).ρ g a b • M i ⟨j,a⟩ := by
  rw [Matrix.mul_apply, galMx, Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp [Algebra.smul_def, mul_comm]
  · intro k _ hk
    simp [Matrix.blockDiagonal'_apply, hk]
  · simp


lemma cMx_comm_iff (M : X.Mat Y) :
    cMx X * M.map (JoinRing.phi K) = M * cMx Y ↔
    ∀ i j, (X.c i.1 : K) • JoinRing.phi K (M i j) = (Y.c j.1 : K) • M i j := by
  simp only [cMx, ← Matrix.ext_iff, Matrix.diagonal_mul, Matrix.map_apply, Matrix.mul_diagonal,
    mul_comm (M _ _), Algebra.smul_def]

lemma isJoin_iff (M : X.Mat Y) :
    IsJoin M ↔
    (∀ g, galMx X g * M.map (JoinRing.gal K g) = M * galMx Y g) ∧
    cMx X * M.map (JoinRing.phi K) = M * cMx Y := by
  rw [cMx_comm_iff]
  constructor
  · intro h
    refine ⟨fun g => ?_, h.phi⟩
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [galMx_mul, mul_galMx]
    exact h.gal ..
  · rintro ⟨h,e⟩
    refine ⟨fun g i j a b => ?_, e⟩
    have u := Matrix.ext_iff.mpr (h g) ⟨i,a⟩ ⟨j,b⟩
    rw [galMx_mul, mul_galMx] at u
    exact u

private lemma invert_eq (M : X.Mat Y) (N : Y.Mat X)
    (h : M * N = 1) (h' : N * M = 1) (f : JoinRing K →ₐ[K] JoinRing K)
    (S : X.Mat X) (T : Y.Mat Y) (he : S * M.map f = M * T) :
    T * N.map f = N * S := by
  have e : T = N * (S * M.map f) := by rw [he, ← Matrix.mul_assoc, h', Matrix.one_mul]
  rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, h,
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.mul_one]

lemma isJoin_inv (M : X.Mat Y) (N : Y.Mat X) (h : M * N = 1) (h' : N * M = 1)
    (hM : IsJoin M) : IsJoin N := by
  rw [isJoin_iff] at *
  exact ⟨fun g => invert_eq M N h h' _ _ _ (hM.1 g), invert_eq M N h h' _ _ _ hM.2⟩

lemma join_of_span (M : X.Mat Y) (h : IsJoin M) (hc : Fintype.card Y.IX = Fintype.card X.IX)
    (hs : ∀ i, Pi.single i 1 ∈ Submodule.span (JoinRing K) (Set.range M.col)) :
    Nonempty (JoinMat X Y) := by
  rw [← Matrix.range_mulVecLin] at hs
  choose c e using hs
  let N : Y.Mat X := Matrix.of (fun j i => c i j)
  have a : M * N = 1 := by
    ext i j
    exact (congrFun (e j) i).trans (by simp [Pi.single_apply, Matrix.one_apply])
  have b : N * M = 1 := (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq hc)).mpr a
  exact ⟨⟨M,N,a,b,h,isJoin_inv M N a b h⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
