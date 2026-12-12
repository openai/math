module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Regular
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange

/-!
# Dual split logarithmic data
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice

open Polynomial Matrix OAI.NumberTheory.Transcendence Groups

variable {n : Type} [DecidableEq n]

variable {A ι R : Type} [CommRing A] [CommRing R]

namespace SplitBundle

variable [Fintype n] (K : SplitBundle A ι n)

def dual : SplitBundle A ι n where
  δ := -K.δ
  S := glDual K.S
  T := glDual K.T
  num a := -(K.num a)ᵀ
  Q := glDual K.Q

lemma dual_δ : K.dual.δ = -K.δ := rfl
lemma dual_num (a) : K.dual.num a = -(K.num a)ᵀ := rfl
lemma dual_S : K.dual.S = glDual K.S := rfl
lemma dual_T : K.dual.T = glDual K.T := rfl
lemma dual_Q : K.dual.Q = glDual K.Q := rfl

lemma map_dual (φ : A →+* R) :
    K.dual.map φ = (K.map φ).dual := by
  apply SplitBundle.ext
  · rfl
  · rfl
  · rfl
  · funext a; ext i j : 1
    exact map_neg (mapRingHom φ) _
  · rfl

lemma dual_transition (p : A →+* R) (z : Rˣ) :
    K.dual.transition p z = glDual (K.transition p z) := by
  have gd : gradeUnit K.dual.δ z = glDual (gradeUnit K.δ z) := by
    apply Units.ext
    change diagonal _ = (diagonal _)ᵀ
    simp [dual_δ]
  rw [transition, transition, gd, map_mul glDual, map_mul glDual]
  rfl

lemma dual_topNum (g : A[X]) (r : A) :
    K.dual.topNum g (-r) = -(K.topNum g r)ᵀ := by
  have e :
      diagonal (fun i => C ((K.dual.δ i : A) + -r)) =
        -diagonal (fun i => C ((K.δ i : A) + r)) := by
    ext i j : 1
    simp only [Matrix.neg_apply, diagonal_apply, dual_δ, Pi.neg_apply, Int.cast_neg,
      ← neg_add, map_neg]
    split <;> simp
  rw [topNum, dual_num, e, topNum, transpose_add, transpose_smul, transpose_smul,
    diagonal_transpose, neg_add, smul_neg, smul_neg]

variable {K} {g : A[X]} {dg : Option ι → A[X]} {κ : n → ℤ} {d : ℤ} {r : A}

lemma dual_S_one (u : K.S = 1) : K.dual.S = 1 := by rw [dual_S, u, map_one]

lemma dual_T_one (u : K.T = 1) : K.dual.T = 1 := by rw [dual_T, u, map_one]

lemma Adapted.dual (u : K.Adapted κ) : K.dual.Adapted (-κ) := by
  intro _ _ p z i j w
  rw [dual_transition, glDual_val, transpose_apply]
  simp only [Pi.neg_apply] at w
  exact (u p z).inv (by omega)

lemma NumDeg.dual (u : K.NumDeg g d r) : K.dual.NumDeg g d (-r) where
  top i j := by
    rw [dual_topNum]
    exact (u.top j i).neg.mono (by simp only [dual_δ, Pi.neg_apply]; omega)
  base a i j := (u.base a j i).neg.mono (by simp only [dual_δ, Pi.neg_apply]; omega)

lemma QDeg.dual (u : K.QDeg d) : K.dual.QDeg (-d) where
  deg i j := (u.inv j i).mono (by simp only [dual_δ, Pi.neg_apply]; omega)
  inv i j := (u.deg j i).mono (by simp only [dual_δ, Pi.neg_apply]; omega)

lemma Log.dual {M} (u : K.Log g dg M) : K.dual.Log g dg (-Mᵀ) := by
  intro a i j
  rw [dual_num, smul_neg, ← neg_sub', ← transpose_smul, ← transpose_sub, Matrix.neg_apply]
  exact dvd_neg.mpr (u _ _ _)

lemma Regular.dual (u : K.Regular g 1 dg κ) : K.dual.Regular g 1 dg (-κ) where
  adapted := Adapted.dual u.adapted
  num_deg := by simpa using u.num_deg.dual
  q_deg := by simpa using u.q_deg.dual
  log := by
    obtain ⟨M,l,s⟩ := u.log
    refine ⟨_, l.dual, fun p _ e => by simp at e, ?_⟩
    intro p pg ph
    rw [show (-Mᵀ).map p = -(M.map p)ᵀ by ext; exact map_neg p _]
    apply IsNilpotent.neg
    obtain ⟨k,h⟩ := s.other p pg ph
    exact ⟨k, by rw [← transpose_pow, h, transpose_zero]⟩

end SplitBundle

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
