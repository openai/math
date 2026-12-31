module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.Coded.CodingBoard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Panel.CodingPanel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.BoardTensor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.RawTensor
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingTensor

/-!
# Tensor board coding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}] {α P V : Type}
variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]
variable [AddCommGroup P] [Lattice P]

namespace Panel

theorem board_coded (s : Shape) (e : s.pos ≃ α) (m : α → Panel (U.ranked C).cat P V)
    {a : α → ∀ i, Raw (C i) P} {γ : ∀ k i, Pigment V (a k i).Y}
    (h : ∀ k, (m k).Coded (a k) (γ k)) :
    (board s e m).Coded (fun i => Raw.tensor s e (fun k => a k i))
      (fun i => pigment s e (fun k => γ k i)) := by
  choose c hc using h
  refine ⟨Raw.Coding.combine s e c, fun k l p => ?_⟩
  let t := e.symm k
  let X (t) := (m (e t)).grid.obj (p (e t))
  exact (congrArg (s.column X t) (hc (e t) (p (e t)) l)).trans
    (Raw.Coding.combine_cols s e c p t (fun i => γ (e t) i l))

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
