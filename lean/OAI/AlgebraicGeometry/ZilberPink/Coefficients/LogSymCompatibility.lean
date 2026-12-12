module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Existence
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogSym
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SymmetricPower

/-!
# Compatibility of symmetric powers with logarithmic frames
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice

open Polynomial Matrix OAI.NumberTheory.Transcendence
open Coefficients BinarySym

open PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} {ι : Type} [FiniteDimensional ℚ E] [Finite ι] {P : Plain E ι}
  {s : P.Strip}

lemma SplitBundle.match_one_iff {n : Type} [DecidableEq n] [Fintype n]
    {K : SplitBundle P.A ι n} (hs : K.S = 1) {V : Coeff s.total.H n} :
    K.Match s V 1 ↔
      (∀ a, s.ringMap s.poly • V.omega.map (s.total.dx.coord a) =
        (K.num a).map s.ringMap) ∧ V.J.val = K.Q.val.map s.ringMap := by
  have hm : K.S.val.map s.ringMap = 1 := by
    rw [hs, Units.val_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hz (a) : (1 : Matrix n n _).map (s.total.partialD a) = 0 := by
    ext i j; simp [Matrix.one_apply, apply_ite]
  rw [match_iff, hm]
  simp only [hz, transpose_one, one_mul, mul_one, map_one, one_smul, add_zero]

variable {K : SplitBundle P.A ι (Fin 2)} {V : Coeff s.total.H (Fin 2)}

lemma SplitBundle.Match.sym (h : K.Match s V 1) (hs : K.S = 1) (m : ℕ) :
    (K.sym m).Match s (V.sym m) 1 := by
  obtain ⟨conn, pair⟩ := (SplitBundle.match_one_iff hs).mp h
  rw [SplitBundle.match_one_iff (SplitBundle.sym_S_one m hs)]
  constructor
  · intro a
    rw [Coeff.sym_omega, SplitBundle.sym_num, ← tangent_map, ← tangent_smul, conn, tangent_map]
  · rw [Coeff.sym_J, SplitBundle.sym_Q, form_val, form_val, pair, mass_mat_map]

lemma Done.sym (h : Done s V 1 K) (hs : K.S = 1) (m : ℕ) :
    Done s (V.sym m) 1 (K.sym m) :=
  ⟨h.1.sym hs m, fun dg hc => (h.2 dg hc).sym m⟩

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
