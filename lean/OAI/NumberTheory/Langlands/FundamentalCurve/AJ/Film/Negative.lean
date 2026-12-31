module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Film.Grain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.SectorCell

import OAI.NumberTheory.Langlands.FundamentalCurve.SceneWire
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Good.GridBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-! # Sector mean, rational columns -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ
open _root_.MeasureTheory Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

namespace Film

open Combinatorics.Langlands

variable {P : T.Port y i} {A : T.Atlas} [A.Valid]
    {V : Profile.Cell T.K} {s : ℝ} {w : NNReal} (F : Film P A V s w)

variable [StageCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveVertical] [A.Unit]

omit [HaveVertical] [A.Unit] in
private theorem sat {x : (F.S.bundle X).Cut} (hx : (F.S.bundle X).Rational x) :
    ∀ᵐ ζ ∂P.law, P.addr ζ ∈ V →
      F.face ζ (F.Z X ⊔ (F.S.bundle X).sat x) = (P.read ζ s).sp (F.S.see x) := by
  filter_upwards [F.face_shade (V.layer s) X] with ζ h m
  have z : F.face ζ (F.Z X) = ⊥ := by
    refine (eq_of_le_of_rk_ge bot_le ?_).symm
    rw [Z,h,Profile.Cell.layer_mem' m F.hs,((P.line ζ).good s).rk_mark]
    simp [RankPP.rk_bot]
  rw [F.face_sup,z,F.face_sat _ hx,bot_sup_eq]

variable {α β : Type} (h : α → (T.prod J).pred X) (v : β → T.unary.pred X)
    (hh : ∀ a, (T.const y).mem (h a))
    (hv : ∀ b, T.d y (T.axis y (v b)) ≠ ⊥)
include hh hv

private theorem image (t : LatExpr (Grid α β)) :
    ∃ d, F.Z X ≤ d ∧ F.q w d = t.eval (A.plate i V s w h v) ∧
      ∀ᵐ ζ ∂P.law, P.addr ζ ∈ V → F.face ζ d =
        t.eval ((P.read ζ s).cell 1 h (fun b => T.axis y (v b))) := by
  induction t with
  | sup _ _ l r =>
    obtain ⟨d,hd,a,b⟩ := l
    obtain ⟨e,he,c,f⟩ := r
    refine ⟨d ⊔ e, le_sup_of_le_left hd, by rw [F.join hd he,a,c,LatExpr.eval], ?_⟩
    filter_upwards [b,f] with ζ u v m
    rw [F.face_sup,u m,v m,LatExpr.eval]
  | inf _ _ l r =>
    obtain ⟨d,hd,a,b⟩ := l
    obtain ⟨e,he,c,f⟩ := r
    refine ⟨d ⊓ e, le_inf hd he, by rw [F.recv.meet F.pos,a,c,LatExpr.eval], ?_⟩
    filter_upwards [b,f] with ζ u v m
    rw [F.face_inf _ hd he,u m,v m,LatExpr.eval]
  | leaf g =>
    have full := (F.S.shows_full).mp F.good.shows
    cases g with
    | row a =>
      obtain ⟨x,e⟩ := full (h a)
      have hx := (F.good.rat_seen x).mpr (by rw [e,T.d_eq_zero.mpr (hh a)]; simp)
      simp only [LatExpr.eval,Atlas.plate, WinRead.cell, ← e]
      exact ⟨_, le_sup_left, F.row hx (by rw [e]; exact hh _), F.sat hx⟩
    | col b =>
      obtain ⟨x,e⟩ := full (T.axis y (v b))
      have hx := (F.good.rat_seen x).mpr (by rw [e]; exact hv _)
      simp only [LatExpr.eval, Atlas.plate, WinRead.cell, ← e]
      exact ⟨_, le_sup_left, F.axis hx e, F.sat hx⟩
    | mark u =>
      refine ⟨_,F.widen inf_le_left,F.dark _,?_⟩
      filter_upwards [F.face_shade (V.layer s ⊓ V.layer u) X] with ζ z m
      rw [z,LatExpr.eval,WinRead.cell]
      apply ((P.line ζ).good s).mark_eq_of_clip
      rw [Profile.inf_apply,Profile.Cell.layer_mem m,Profile.Cell.layer_mem m,one_mul]
      grind

include F in
theorem develop (t : LatExpr (Grid α β)) :
    gap ⊤ (t.eval (A.plate i V s w h v)) =
      ∫ ζ in (P.addr ⁻¹' V),
        (P.read ζ s).voids 1 t h (fun b => T.axis y (v b)) ∂P.law := by
  obtain ⟨d,hd,a,b⟩ := F.image h v hh hv t
  rw [← a,F.cost hd, ← F.integral hd,
    ← integral_indicator (P.mp.measurable V.measurableSet_coe)]
  apply integral_congr_ae
  filter_upwards [b,F.face_shade (V.layer s) X] with ζ out base
  by_cases m : ζ ∈ P.addr ⁻¹' (V : Set _)
  · rw [Set.indicator_of_mem m,out m,WinRead.voids,div_one]
  · have g := (P.line ζ).good s
    have z : F.face ζ (F.Z X) = ⊤ := by
      refine eq_of_le_of_rk_ge le_top ?_
      rw [Z,base,g.rk_top,g.rk_mark,Profile.Cell.layer_notMem (show P.addr ζ ∉ V from m)]
      simp
    rw [Set.indicator_of_notMem m, ← sup_eq_right.mpr hd,F.face_sup,z,top_sup_eq]
    exact gap_eq_zero.mpr le_rfl

end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
