module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.KroneckerSum
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange

/-!
# Tensoring split logarithmic data with side data
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice

open Polynomial Matrix OAI.NumberTheory.Transcendence Groups
open scoped Kronecker

variable {m n : Type} [DecidableEq m] [DecidableEq n]

variable {A ι R : Type} [CommRing A] [CommRing R]

private lemma tsumM_deg {F : Matrix m m A[X]} {G : Matrix n n A[X]}
    {d : ℤ} {δ : m → ℤ} {ε : n → ℤ}
    (hf : ∀ i j, Deg (F i j) (d + δ i - δ j))
    (hg : ∀ i j, Deg (G i j) (d + ε i - ε j)) (i j : m × n) :
    Deg (tsumM F G i j) (d + (δ i.1 + ε i.2) - (δ j.1 + ε j.2)) := by
  rw [tsumM_apply]
  apply Deg.add
  · split
    · rename_i h; rw [h]; exact (hf _ _).mono (by omega)
    · exact Deg.zero
  · split
    · rename_i h; rw [h]; exact (hg _ _).mono (by omega)
    · exact Deg.zero

namespace SplitBundle

variable [Fintype m] [Fintype n]
variable (K : SplitBundle A ι m) (L : SplitBundle A ι n)

def tensor : SplitBundle A ι (m × n) where
  δ i := K.δ i.1 + L.δ i.2
  S := glTens (K.S, L.S)
  T := glTens (K.T, L.T)
  num a := tsumM (K.num a) (L.num a)
  Q := glTens (K.Q, L.Q)

lemma tensor_δ : (K.tensor L).δ = fun i => K.δ i.1 + L.δ i.2 := rfl
lemma tensor_num (a) : (K.tensor L).num a = tsumM (K.num a) (L.num a) := rfl
lemma tensor_S : (K.tensor L).S = glTens (K.S, L.S) := rfl
lemma tensor_T : (K.tensor L).T = glTens (K.T, L.T) := rfl
lemma tensor_Q : (K.tensor L).Q = glTens (K.Q, L.Q) := rfl

lemma map_tensor (φ : A →+* R) :
    (K.tensor L).map φ = (K.map φ).tensor (L.map φ) := by
  apply SplitBundle.ext
  · rfl
  · exact map_glTens ..
  · exact map_glTens ..
  · funext a; exact tsumM_map ..
  · exact map_glTens ..

lemma tensor_transition (p : A →+* R) (z : Rˣ) :
    (K.tensor L).transition p z = glTens (K.transition p z, L.transition p z) := by
  have gd : gradeUnit (K.tensor L).δ z = glTens (gradeUnit K.δ z, gradeUnit L.δ z) := by
    apply Units.ext
    simp only [glTens_val, gradeUnit_val, diagonal_kronecker_diagonal, tensor_δ,
      _root_.zpow_add, Units.val_mul]
  rw [transition, tensor_S, tensor_T, gd, map_glTens, map_glTens, ← map_mul, ← map_mul]
  rfl

lemma tensor_topNum (g : A[X]) (r s : A) :
    (K.tensor L).topNum g (r+s) = tsumM (K.topNum g r) (L.topNum g s) := by
  have e :
      (fun i => C (((K.tensor L).δ i : A) + (r+s))) =
      (fun i => C ((K.δ i.1 : A) + r) + C ((L.δ i.2 : A) + s)) := by
    funext i
    rw [tensor_δ, Int.cast_add, add_add_add_comm, map_add]
  rw [topNum, tensor_num, e, topNum, topNum, tsumM_add, tsumM_smul, tsumM_smul, tsumM_diagonal]

variable {K L} {g h : A[X]} {dg : Option ι → A[X]} {κ : m → ℤ} {μ : n → ℤ} {c d : ℤ} {r s : A}

lemma tensor_S_one (u : K.S = 1) (v : L.S = 1) : (K.tensor L).S = 1 := by
  rw [tensor_S, u, v]
  exact map_one glTens

lemma tensor_T_one (u : K.T = 1) (v : L.T = 1) : (K.tensor L).T = 1 := by
  rw [tensor_T, u, v]
  exact map_one glTens

lemma Adapted.tensor (u : K.Adapted κ) (v : L.Adapted μ) :
    (K.tensor L).Adapted (fun i => κ i.1 + μ i.2) := by
  intro _ _ p z i j w
  rw [tensor_transition, glTens_val, kronecker_apply]
  by_cases h : κ i.1 - κ j.1 < 0
  · rw [u p z h, zero_mul]
  · rw [v p z (i := i.2) (j := j.2) (by dsimp only at w; omega), mul_zero]

lemma NumDeg.tensor (u : K.NumDeg g d r) (v : L.NumDeg g d s) :
    (K.tensor L).NumDeg g d (r+s) where
  top i j := by rw [tensor_topNum]; exact tsumM_deg u.top v.top i j
  base a i j := tsumM_deg (u.base a) (v.base a) i j

lemma QDeg.tensor (u : K.QDeg c) (v : L.QDeg d) :
    (K.tensor L).QDeg (c+d) where
  deg i j := by
    rw [tensor_Q, glTens_val, kronecker_apply, tensor_δ]
    exact ((u.deg _ _).mul (v.deg _ _)).mono (by dsimp only; omega)
  inv i j := by
    rw [tensor_Q, glTens_inv_val, kronecker_apply, tensor_δ]
    exact ((u.inv _ _).mul (v.inv _ _)).mono (by dsimp only; omega)

lemma Log.tensor {M N} (u : K.Log g dg M) (v : L.Log g dg N) :
    (K.tensor L).Log g dg (tsumM M N) := by
  intro a i j
  rw [tensor_num, ← tsumM_smul, ← tsumM_sub, tsumM_apply]
  apply dvd_add
  · split
    · exact u _ _ _
    · exact dvd_zero _
  · split
    · exact v _ _ _
    · exact dvd_zero _

lemma Regular.tensor (u : K.Regular g h dg κ) (v : L.Regular g 1 dg μ) :
    (K.tensor L).Regular g h dg (fun i => κ i.1 + μ i.2) where
  adapted := Adapted.tensor u.adapted v.adapted
  num_deg := by simpa using u.num_deg.tensor v.num_deg
  q_deg := by simpa using u.q_deg.tensor v.q_deg
  log := by
    obtain ⟨M,l,s⟩ := u.log
    obtain ⟨N,l',s'⟩ := v.log
    refine ⟨_, l.tensor l', ?_, ?_⟩
    · intro p pg ph
      rw [tsumM_map]
      exact fun z hz => s.clean p pg ph z (tsumM_spectrum (s'.other p pg (by simp)) hz)
    · intro p pg ph
      rw [tsumM_map]
      exact tsumM_nilpotent (s.other p pg ph) (s'.other p pg (by simp))

end SplitBundle

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
