module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Sec
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.SelDefs
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Code

/-! Geometric inputs for interpolation after operator evaluation. -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp

open Sheet C11EC AG

variable {C : Sheet} [C.Linear KB] {W : C.Ob}

/-- Curve section rules. -/
structure SecLaw {I : Type} [Fintype I] (P : GaugeOp W I) : Prop where
  mono_secArr {L q} (h : IsTwist L q) (hq : 0 < q) (a w) {S : Finset Γ}
    (hS : q < S.card) :
    (P.secArr a w L q S).Mono
  sec_full {L q} (h : IsTwist L q) (hq : 0 < q) (a w) {S : Finset Γ}
    (hS : (S.card : ℤ) < q) :
    P.sec a w L q S = (W.cols S).full
  mul_sec {L q L' q'} (h : IsTwist L q) (hq : 0 < q)
    (h' : IsTwist L' q') (hq' : 0 < q')
    {u} (hu : u ∈ code (L'-L)) (a w) (S : Finset Γ) [DecidableEq (↥S)] :
    (W.mtrx (Matrix.diagonal (fun x : S => u x))).map (P.sec a w L q S) ≤ P.sec a w L' q' S
  col_sec {L q} (h : IsTwist L q) (hq : 0 < q)
    {u} (hu : u ∈ code L) (a) (S : Finset Γ) :
    (W.col (fun x : S => u x)).im ≤ P.sec a 0 L q S

/-- Surface section rules. -/
structure SurfLaw (P : GaugeOp W (Fin 2)) : Prop where
  mono_surfSecArr {L : Line surf} {B} (h : IsMat L B) (hp : BinPos B)
    {S : Finset Tor2} {S₁ S₂ : Finset Γ}
    (h₁ : B 0 0 < S₁.card) (h₂ : B 1 1 < S₂.card)
    (hS : ∀ x ∈ S₁, ∀ y ∈ S₂, ![x,y] ∈ S) :
    (P.surfSecArr L B S).Mono
  surf_path {L : Line surf} {B} (h : IsMat L B) (hp : BinPos B)
    (a : Tor2) (w : BVec) (hw : IsCoprime (w 0) (w 1))
    {S : Finset Tor2} {T : Finset Γ} (t : T → S) (ht : ∀ x : T, (t x).val = pathT a w x) :
    let U := (W.sel t).map (P.surfSec L B S)
    let V := P.sec a w (L.pull (path a w)) (qval B w) T
    U ≤ V ∧ (BinPos (B - outer (perp w)) → U = V)

class SecService : Prop where
  sec {C : Sheet} [C.Linear KB] {W : C.Ob}
    {I : Type} [Fintype I] (P : GaugeOp W I) : P.SecLaw
  surf {C : Sheet} [C.Linear KB] {W : C.Ob}
    (P : GaugeOp W (Fin 2)) : P.SurfLaw

-- Reindex/product proved privately for compatibility theorem.

end OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp
