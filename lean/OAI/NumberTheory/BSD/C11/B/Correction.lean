module

public import OAI.NumberTheory.BSD.C11.A.Slate.Blue
public import OAI.NumberTheory.BSD.C11.B.AtlasNice
public import OAI.NumberTheory.BSD.C11.B.Additive
public import OAI.NumberTheory.BSD.C11.B.Correct
public import OAI.NumberTheory.BSD.C11.B.PairBound

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11
open C10 ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR
open scoped Matrix.Norms.Frobenius

class Correction : Prop where
  pin {G : Stage} [G.Tensor] [G.TensorFlat] [G.TensorVol] [G.Full] {X : G.Obj}
    {a ε : ℝ} {β : Set.Ioc (0:ℝ) 1} {P : Patch}
    {A : Atlas X (Unit × Bool)}
    (hw : A.toScript.Warps) (hv : X.vol = 1) (hn : A.Nice) (ha : A.Width a)
    (hb : β.val = a⁻¹) (hd : A.DualRaw a P (Schedule.single Unit))
    (he : 0 ≤ ε) (hc : P.Close a ε)
    (hh : ∀ x, (A.bLaw (.one ..) x ⊥ ⊤).second ≤ 2 * ε * ‖x‖^4) :
    P.Pin a ε
  correct {G : Stage} [G.Tensor] [G.TensorFlat] [G.TensorVol] [G.Full] {X : G.Obj}
    {a ε : ℝ} {β : Set.Ioc (0:ℝ) 1} {P : Patch}
    {pos row : Type} [Fintype pos] [DecidableEq pos] {S : Schedule pos row}
    {A : Atlas X (pos × Bool)}
    (hw : A.toScript.Warps) (hv : X.vol = 1) (hn : A.Nice) (ha : A.Width a)
    (hb : β.val = a⁻¹) (hd : A.DualRaw a P S) (hp : P.Pin a ε) :
    let s := A.additive (S.correct a (10^9 * ε) P.q)
    s.Blue β ∧
      ∀ w t x {M : Type 1} [RankLat M] i (h : Degree M),
        Horizontal ((A.col w).d t) (A.W w t) x i h →
        Bridge i ((s.col w).d t).reg (((s.col w).d t).probe x) h β (s.fee w t x)

end OAI.NumberTheory.BSD.C11
