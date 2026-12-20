module

public import Mathlib.Data.Fintype.Basic

/-!
# Finite-axis diagrams: base parameters
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C04

@[ext]
structure GRW where
  g : ℕ
  R : ℕ
  W : ℕ
  g_pos : 0 < g
  R_pos : 0 < R
  W_pos : 0 < W

end OAI.NumberTheory.BSD.C04
