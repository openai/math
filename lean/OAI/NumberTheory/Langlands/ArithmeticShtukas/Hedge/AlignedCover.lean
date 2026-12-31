module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Cut
public import OAI.NumberTheory.Langlands.Cover
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Reflex
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts

/-!
# Aligned actions and covers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open ArithmeticIntersections Arith FundamentalCurve

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor] (r : Reversal R S) {X : R.N}

open WireSys
open scoped Ac

section Construction

variable {G : Type} [Group G]

private def oppose {C : Ac} [Tensor C] {W : WireSys C} (a : W.RightAct G) :
    W.op.RightAct G where
  act g := (a.act g).op
  act_one := by rw [a.act_one]; rfl
  act_mul g h := by rw [a.act_mul]; rfl

private def facing {C : Ac} [Tensor C] {W : WireSys C} (U : W.op.Sub) : W.Sub where
  mem {X} p := U.mem (W.toOp X p)
  top := U.bot
  bot := U.top
  sup hp hq := U.inf hp hq
  inf hp hq := U.sup hp hq
  map f := U.pre f.op
  pre f := U.map f.op
  cyl Y := U.cyl Y.op

set_option backward.isDefEq.respectTransparency.types false in
private theorem pre_align (F : S.wires.SubRightAct G) : ∃ D, Aligns r D F := by
  let U := facing ((negative r).asOver.comap F.sub)
  have h {X} (p : R.wires.pred X) : F.sub.mem (starCut r p) ↔ U.mem p := Iff.rfl
  let e := (restrictNeg h).op.comp U.sys.opOp
  have hs : e.Surjective := restrictNeg_surj h
  let a := oppose (F.action.pull (anode r))
  have ha : a.Stable e.range := by
    rw [Emb.surjective_iff.mp hs]
    exact fun _ _ _ _ => trivial
  let D : R.wires.SubRightAct G := ⟨U, a.along e ha⟩
  refine ⟨D, h, ?_⟩
  intro g X p hp
  rw [F.eval_of_mem _ ((h p).mpr hp), D.eval_of_mem _ hp]
  have w : e (D.action.act g ⟨p, hp⟩) = _ := a.app_along e ha g ⟨p, hp⟩
  exact congrArg F.sub.incl.app w.symm

/-- Every action has an aligned reverse. -/
theorem exists_aligned (D : R.wires.SubRightAct G) : ∃ F, Aligned r D F := by
  obtain ⟨F, h⟩ := pre_align r.symm D
  exact ⟨F, h.symm, h⟩

end Construction

variable {r}

theorem wireDeg_starCut (p : R.wires.pred X) :
    S.wireDeg (starCut r p) = R.wireDeg p := by
  have w := r.d_cut (R.ofN X) p
  rw [(R.neutral_ofN _).deg] at w
  exact w.trans (by simp; rfl)

namespace Aligns

section

variable {G : Type} [Group G] {D : R.wires.SubRightAct G} {F : S.wires.SubRightAct G}
    (h : Aligns r D F)

/-- Isometry equivalence of aligned predicate spaces. -/
def onCuts : D.sub.sys.pred X ≃ᵢ F.sub.sys.pred (r.nAnti.f X) :=
  let g (p : D.sub.sys.pred X) : F.sub.sys.pred (r.nAnti.f X) :=
    ⟨_, (h.mem _).mpr (D.sub.incl_mem p)⟩
  have i : Isometry g := isometry_iff_dist_eq.mpr fun p q => by
    rw [← F.sub.incl.dist_app, ← D.sub.incl.dist_app]
    exact dist_starCut r _ _
  { toEquiv := Equiv.ofBijective g ⟨i.injective, by
      intro q
      obtain ⟨p, e⟩ := starCut_surjective r (F.sub.incl q)
      exact ⟨⟨p, (h.mem p).mp (by rw [e]; exact F.sub.incl_mem _)⟩, F.sub.incl.injective e⟩⟩
    isometry_toFun := i }

theorem incl_onCuts (p : D.sub.sys.pred X) :
    F.sub.incl (h.onCuts p) = starCut r (D.sub.incl p) := rfl

include h

theorem pulls_complete (w : F.sub.sys.Complete) : D.sub.sys.Complete where
  completeSpace X := (h.onCuts (X := X)).completeSpace_iff.mpr inferInstance

theorem pulls_continuous [TopologicalSpace G] (w : F.IsContinuous) : D.IsContinuous := by
  apply SubRightAct.isContinuous_iff.mpr
  intro X p hp
  apply (starCut_isometry r).isEmbedding.continuous_iff.mpr
  simpa only [Function.comp_def, h.eval _ p hp] using w.eval (starCut r p)

theorem pulls_codesDense (w : F.sub.CodesDense) : D.sub.CodesDense := by
  intro X
  have w' := (w _).preimage (h.onCuts (X := X)).toHomeomorph.isOpenMap
  simpa only [Set.preimage_ofPred_eq, IsometryEquiv.coe_toHomeomorph, incl_onCuts,
    wireDeg_starCut] using w'

end

theorem pulls_scalesDegree {G : Type} [Group G]
    {D : R.wires.SubRightAct (TimeGroup G)} {F : S.wires.SubRightAct (TimeGroup G)}
    (h : Aligns r D F) (w : F.ScalesDegree) : D.ScalesDegree := by
  intro z X p hp
  simpa only [h.eval z p hp, wireDeg_starCut] using w z ((h.mem p).mpr hp)

end Aligns

theorem mass_star (r : Reversal R S) (X : R.N) :
    S.wires.mass (r.nAnti.f X) = R.wires.mass X := by
  have w := ((negative r).mass_eq X.op).symm
  rw [WireSys.mass_op] at w
  exact w

section
variable {G : Type} [MeasurableSpace G] (r) (m : R.wires.Label X G)

private theorem label_rank {s : Set G} (hs : MeasurableSet s) :
    rk (starCut r (m.cell sᶜ)) = rk (m.cell s) := by
  have w := rk_sup_add_rk_inf (m.cell s) (m.cell sᶜ)
  rw [← m.cell_union hs hs.compl, ← m.cell_inter hs hs.compl] at w
  have hw : rk (⊤ : R.wires.pred X) = rk (m.cell s) + rk (m.cell sᶜ) := by
    simpa using w
  exact (r.rk_cut (m.cell sᶜ)).trans (sub_eq_iff_eq_add.mpr hw)

/-- Reverse a label by taking the dual of the cell for the complementary event. -/
def starLabel : S.wires.Label (r.nAnti.f X) G :=
  Meter.ofCell (fun s => starCut r (m.cell sᶜ)) m.measure
    (by simp; exact r.cut_top) (by simp; exact r.cut_bot)
    (by intro s t hs ht; rw [Set.compl_inter, m.cell_union hs.compl ht.compl]; exact r.cut_sup _ _)
    (by intro s t hs ht; rw [Set.compl_union, m.cell_inter hs.compl ht.compl]; exact r.cut_inf _ _)
    (by intro s hs; rw [m.measure_apply hs, label_rank _ _ hs]; simp)

theorem starLabel_cell {s : Set G} (hs : MeasurableSet s) :
    (starLabel r m).cell s = starCut r (m.cell sᶜ) :=
  Meter.cell_ofCell hs
end

theorem Aligns.star_regularLabel
    {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {D : R.wires.SubRightAct G} {F : S.wires.SubRightAct G}
    (h : Aligns r D F)
    {m : R.wires.Label X G} (w : D.RegularLabel m) :
    F.RegularLabel (starLabel r m) where
  pos := by simpa only [mass_star] using w.pos
  hasLabel s := by
    by_cases hs : MeasurableSet s
    · rw [starLabel_cell _ _ hs]
      exact (h.mem _).mpr (w.hasLabel _)
    · rw [(starLabel r m).cell_not_meas hs]; exact F.sub.bot
  eval_cell g s := by
    let e := MeasurableEquiv.mulRight g⁻¹
    change _ = (starLabel r m).cell (e ⁻¹' s)
    by_cases hs : MeasurableSet s
    · rw [starLabel_cell _ _ hs, starLabel_cell _ _ (hs.preimage e.measurable),
        h.eval g _ (w.hasLabel _), w.eval_cell]
      rfl
    · rw [(starLabel r m).cell_not_meas hs, (starLabel r m).cell_not_meas
        (mt e.measurableSet_preimage.mp hs), F.eval_bot]

theorem Aligned.cover
    {B E : Base} [B.Valid] [E.Valid]
    {r : Reversal B.R E.R}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {D : B.R.wires.SubRightAct (TimeGroup G)} {F : E.R.wires.SubRightAct (TimeGroup G)}
    (h : Aligned r D F) (base : Aligned r B.D E.D) (w : IsCover B D) : IsCover E F where
  complete := h.2.pulls_complete w.complete
  continuous := h.2.pulls_continuous w.continuous
  scales := h.2.pulls_scalesDegree w.scales
  dense := h.2.pulls_codesDense w.dense
  extends_scalar := ((base.actor TimeGroup.scalar.toMonoidHom).respects_le h).mp w.extends_scalar
  fix := by
    have i : Aligns r.symm F.fiber D.fiber := h.2.actor _
    ext X p
    rw [← i.fix_criterion, w.fix, base.2.mem]
  regular := by
    have i : Aligns r D.fiber F.fiber := h.1.actor _
    obtain ⟨X, m, mass, reg⟩ := w.regular
    exact ⟨_, _, (mass_star r X).trans mass, i.star_regularLabel reg⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
