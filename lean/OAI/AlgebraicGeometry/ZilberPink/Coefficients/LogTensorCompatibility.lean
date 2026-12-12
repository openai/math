module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogSymCompatibility
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogTensor
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogDual
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Tensor
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Dual

/-!
# Compatibility of tensors and duals with logarithmic frames
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice

open Polynomial Matrix OAI.NumberTheory.Transcendence Groups
open scoped Kronecker

variable {m n : Type} [DecidableEq m] [DecidableEq n]

open Coefficients PeriodBounds MarkedSystems

variable [Fintype m] [Fintype n]

private lemma connT {R k : Type} [CommRing R] [CommRing k] [Algebra k R]
    {D : Derivation k R R} {g : R}
    {A S N : Matrix m m R} {B T M : Matrix n n R}
    (h : g • (A * S + S.map D) = S * N)
    (h' : g • (B * T + T.map D) = T * M) :
    g • (tsumM A B * (S ⊗ₖ T) + (S ⊗ₖ T).map D) = (S ⊗ₖ T) * tsumM N M := by
  have d : (S ⊗ₖ T).map D = S.map D ⊗ₖ T + S ⊗ₖ T.map D := by
    ext
    rw [map_apply, Matrix.add_apply, kronecker_apply, kronecker_apply, kronecker_apply,
      map_apply, map_apply, D.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  simp only [d, tsumM_eq, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one]
  rw [add_add_add_comm, ← add_kronecker, ← kronecker_add, smul_add, ← smul_kronecker,
    ← kronecker_smul, h, h']

variable {E : IntermediateField ℚ ℂ} {ι : Type} [FiniteDimensional ℚ E] [Finite ι] {P : Plain E ι}
  {s : P.Strip}

variable {K : SplitBundle P.A ι m} {L : SplitBundle P.A ι n} {h : P.A[X]}
  {V : Coeff s.total.H m} {W : Coeff s.total.H n}

namespace SplitBundle

lemma Match.tensor (u : K.Match s V h) (v : L.Match s W 1) :
    (K.tensor L).Match s (V.tensor W) h := by
  rw [match_iff] at u v ⊢
  have e (A : GL m P.A[X]) (B : GL n P.A[X]) :
      (glTens (A,B)).val.map s.ringMap =
        A.val.map s.ringMap ⊗ₖ B.val.map s.ringMap :=
    congrArg Units.val (map_glTens ..)
  rw [tensor_S, e]
  constructor
  · intro a
    rw [tensor_num, show (V.tensor W).omega = tsumM V.omega W.omega from rfl, tsumM_map,
      tsumM_map]
    exact connT (u.1 a) (v.1 a)
  · rw [tensor_Q, e, Coeff.tensor_J, glTens_val]
    have tr (A : Matrix m m s.total.A) (B : Matrix n n s.total.A) :
        (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
    rw [tr]
    dsimp only
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, u.2, v.2, map_one, one_smul, smul_kronecker]

lemma Match.dual (u : K.Match s V 1) (hs : K.S = 1) : K.dual.Match s V.dual 1 := by
  obtain ⟨conn, pair⟩ := (match_one_iff hs).mp u
  rw [match_one_iff (dual_S_one hs)]
  constructor
  · intro a
    ext i j : 1
    simp only [Coeff.dual_omega, dual_num, Matrix.smul_apply, map_apply, Matrix.neg_apply,
      transpose_apply, map_neg, smul_neg]
    exact congrArg Neg.neg (congrArg (fun M => M j i) (conn a))
  · have e : V.J = GeneralLinearGroup.map s.ringMap K.Q := Units.ext pair
    rw [Coeff.dual_J, dual_Q, e]
    rfl

end SplitBundle

lemma Done.tensor (u : Done s V h K) (v : Done s W 1 L) :
    Done s (V.tensor W) h (K.tensor L) :=
  ⟨u.1.tensor v.1, fun dg hc => (u.2 dg hc).tensor (v.2 dg hc)⟩

lemma Done.dual (u : Done s V 1 K) (hs : K.S = 1) :
    Done s V.dual 1 K.dual :=
  ⟨u.1.dual hs, fun dg hc => (u.2 dg hc).dual⟩

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
