module

public import OAI.NumberTheory.Langlands.AG.Taps
public import OAI.NumberTheory.Langlands.AG.Rows
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Lifting through taps -/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

class TapLiftAPI (k : Type) [Field k] : Prop where
  lift {X Y : Space k} {f : Y ⟶ X} {z : X.Pt} (hf : QFTap f z)
    (hx : Charted X) (hn : NormalP X) (hz : IsClosed {z})
    (A : ValEnv k) [IsAlgClosed A.K] (x : X A.R) (h : A.center x ≤ z) :
    ∃ y, f.app y = x

alias QFTap.lift := TapLiftAPI.lift

end OAI.NumberTheory.Langlands.AG
