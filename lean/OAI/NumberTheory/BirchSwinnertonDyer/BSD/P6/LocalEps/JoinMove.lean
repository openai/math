module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlopeJoin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.JoinInv

/-! # Moving Join matrices, in particular between coordinate systems -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common Common.Hodge Module
open GaleSlope

variable {p : Nat.Primes} {K : Base p} {X Y Z : Word K}

lemma IsJoin.mul {M : X.Mat Y} {N : Y.Mat Z} (h : IsJoin M) (h' : IsJoin N) :
    IsJoin (M * N : X.Mat Z) := by
  rw [isJoin_iff] at *
  constructor
  · intro g
    rw [Matrix.map_mul, ← Matrix.mul_assoc, h.1, Matrix.mul_assoc, h'.1, Matrix.mul_assoc]
  · rw [Matrix.map_mul, ← Matrix.mul_assoc, h.2, Matrix.mul_assoc, h'.2, Matrix.mul_assoc]

def JoinMat.trans (m : JoinMat X Y) (n : JoinMat Y Z) : JoinMat X Z where
  mat := m.mat * n.mat
  inv := n.inv * m.inv
  mat_mul_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc n.mat, n.mat_mul_inv, Matrix.one_mul, m.mat_mul_inv]
  inv_mul_mat := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc m.inv, m.inv_mul_mat, Matrix.one_mul, n.inv_mul_mat]
  mat_join := m.mat_join.mul n.mat_join
  inv_join := n.inv_join.mul m.inv_join

namespace Word

abbrev Carrier (X : Word K) := ∀ i, X.V i

def action (X : Word K) : Representation ℚ_[p] (Gp p) X.Carrier :=
  Representation.pi (fun i => (X.V i).ρ)

lemma action_apply (g : Gp p) (x : X.Carrier) (i) : X.action g x i = (X.V i).ρ g (x i) := rfl


private def table (X : Word K) : Basis X.IX ℚ_[p] X.Carrier := Pi.basis fun i => (X.b i).b

private def tableMat (X Y : Word K) (e : Y.Carrier →ₗ[ℚ_[p]] X.Carrier) : X.Mat Y :=
  (LinearMap.toMatrix Y.table X.table e).map (algebraMap _ _)

private lemma tableMat_comp (X Y Z : Word K)
    (e : Y.Carrier →ₗ[ℚ_[p]] X.Carrier) (f : Z.Carrier →ₗ[ℚ_[p]] Y.Carrier) :
    X.tableMat Z (e ∘ₗ f) = X.tableMat Y e * Y.tableMat Z f := by
  unfold tableMat
  rw [LinearMap.toMatrix_comp _ Y.table, Matrix.map_mul]

private lemma tableMat_id (X : Word K) : X.tableMat X LinearMap.id = 1 := by
  unfold tableMat
  rw [LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)]

private lemma tableMat_action (X : Word K) (g : Gp p) :
    X.tableMat X (X.action g) = galMx X g := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [tableMat, Matrix.map_apply, LinearMap.toMatrix_apply,
    table, Pi.basis_repr, Pi.basis_apply, action_apply, galMx]
  by_cases h : i = j
  · subst j
    rw [Pi.single_eq_same, Matrix.blockDiagonal'_apply_eq, Matrix.map_apply, Coord.ρ,
      LinearMap.toMatrix_apply]
  · rw [Pi.single_eq_of_ne h, map_zero, map_zero, Finsupp.zero_apply, map_zero,
      Matrix.blockDiagonal'_apply_ne _ _ _ h]


private lemma tableMat_fixed (X Y : Word K) (e : Y.Carrier →ₗ[ℚ_[p]] X.Carrier)
    (f : JoinRing K →ₐ[K] JoinRing K) (i : X.IX) (j : Y.IX) :
    f (X.tableMat Y e i j) = X.tableMat Y e i j :=
  (f.restrictScalars ℚ_[p]).commutes _

lemma join_equiv (X Y : Word K) (e : Y.Carrier ≃ₗ[ℚ_[p]] X.Carrier)
    (hg : ∀ (g : Gp p) x, e (Y.action g x) = X.action g (e x))
    (hc : ∀ i j, X.c i ≠ Y.c j → ∀ y, e (Pi.single j y) i = 0) :
    Nonempty (JoinMat X Y) := by
  have h : IsJoin (X.tableMat Y e) := by
    rw [isJoin_iff, cMx_comm_iff]
    refine ⟨fun g => ?_, fun i j => ?_⟩
    · have hfix : (X.tableMat Y e).map (JoinRing.gal K g) = X.tableMat Y e :=
        Matrix.ext fun i j => tableMat_fixed X Y e (JoinRing.gal K g) i j
      rw [hfix, ← tableMat_action, ← tableMat_action, ← tableMat_comp, ← tableMat_comp]
      congr 1
      exact LinearMap.ext fun x => (hg g x).symm
    · rw [tableMat_fixed]
      by_cases h : X.c i.1 = Y.c j.1
      · rw [h]
      rw [tableMat, Matrix.map_apply, LinearMap.toMatrix_apply, table, Pi.basis_repr, table,
        Pi.basis_apply, LinearEquiv.coe_coe, hc _ _ h]
      simp

  have h₁ : X.tableMat Y e * Y.tableMat X e.symm = 1 := by
    rw [← tableMat_comp, LinearEquiv.comp_symm, tableMat_id]
  have h₂ : Y.tableMat X e.symm * X.tableMat Y e = 1 := by
    rw [← tableMat_comp, LinearEquiv.symm_comp, tableMat_id]
  exact ⟨⟨_,_,h₁,h₂,h,isJoin_inv _ _ h₁ h₂ h⟩⟩

abbrev rebase (X : Word K) (b : ∀ i, Coord (X.V i)) : Word K := { X with b := b }

lemma join_rebase (X : Word K) (b : ∀ i, Coord (X.V i)) :
    Nonempty (JoinMat (X.rebase b) X) :=
  join_equiv _ _ (LinearEquiv.refl _ _) (fun _ _ => rfl)
    (fun i j h y => by rw [LinearEquiv.refl_apply, Pi.single_eq_of_ne (fun t => h (congrArg X.c t))])

end Word

lemma JoinMat.rebase (m : JoinMat X Y) (b : ∀ i, Coord (X.V i)) (c : ∀ j, Coord (Y.V j)) :
    Nonempty (JoinMat (X.rebase b) (Y.rebase c)) := by
  obtain ⟨l⟩ := X.join_rebase b
  obtain ⟨r⟩ := Y.join_rebase c
  exact ⟨l.trans (m.trans r.symm)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
