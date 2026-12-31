module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Heads
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual
public import OAI.NumberTheory.Langlands.FundamentalCurve.Porthole

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Port.PortShows
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
import OAI.NumberTheory.Langlands.BaseAmbient

/-! Reading shorter colengths via heads. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open _root_.MeasureTheory Filter Set Topology TimeGroup

open ArithmeticIntersections Arith Tower
open scoped Ac
variable {B : Base} [B.Valid] [B.R.NeutralTensor]
  {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  {J : Type} [Finite J] {y i : J}

variable [StageCore] [HaveDiagActual]

set_option backward.isDefEq.respectTransparency.types false in
theorem diag_heads (hi : i ≠ y) (z : T.Z) : Heads (T.diagRead y i z) where
  toLines := (T.diagLaws hi).lines z
  head := by
    intro X x a s t _ ht
    obtain ⟨P, ζ, rfl⟩ := Port.exists_point T hi z
    have same (d) : (P.read ζ d).Same (T.diagRead y i (P.addr ζ) d) :=
      (P.d.evalLaws ζ).same d
    let V := (T.prod J).pred
    let r : PPTrial V ℝ X := .sup (.cut x) (.cut a)
    let q := r.sup (.mark s)
    change (T.diagRead y i (P.addr ζ) s).val (X := X) (V := V) (I := ℝ) .top id id -
      (T.diagRead y i (P.addr ζ) s).val r id id =
      (T.diagRead y i (P.addr ζ) t).val (X := X) (V := V) (I := ℝ) .top id id -
      (T.diagRead y i (P.addr ζ) t).val q id id
    simp only [← WinRead.Same.val (same s), ← WinRead.Same.val (same t)]
    have h := ζ.overlap_prefix P.v.canSpec (-t) 0 s (P.e.F.bundle X)
      (P.e.cut x) (P.e.cut a) (ht.trans (by simp [Arith.width]))
    rw [ζ.overlap_eq, gap, gap, top_inf_eq, top_inf_eq] at h
    exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Band
