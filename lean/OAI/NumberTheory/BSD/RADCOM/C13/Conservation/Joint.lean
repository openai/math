module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.JointService
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.RuleDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.ExpansionDefs
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Center
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Energy
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Joint conservation
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Function
open scoped RealInnerProductSpace Topology
open QMat (unitRow)

variable {T : Tower} {W : Coh} [W.Linear KB] {d : ℕ} {M : Marks d}
  {A H B : Pen T W.C} {L X Y : HMat ℕ → W.G.Cut}
  {ta tw : ℚ} {a w t : Fin d → ℚ} {i : Fin d} {b Q x y : HMat ℕ}
  {ν : ℝ} {P : ℕ → Partition W}

namespace Run
variable (h : Run M B ta tw)
include h



theorem inf_conserved (hX : Lex B X) (hY : Lex B Y)
    (cX : Amp.Conserved M ta tw (B.cutDeg X))
    (cY : Amp.Conserved M ta tw (B.cutDeg Y)) :
    Amp.Conserved M ta tw (B.cutDeg (X ⊓ Y)) := by
  intro a w ha hw
  refine h.constant (hX.inf hY) ha hw (h.lead_nonneg (hX.inf hY) ha hw ?_)
  refine ⟨B.cutDeg X (M.diag a w) + B.cutDeg Y (M.diag a w) - W.d (B.obj (M.diag a w)),
    fun t => ?_⟩
  have hb := h.center ha hw t
  rw [← cX ha hw t,← cY ha hw t,sub_le_iff_le_add]
  exact (W.supermod (hX.reg hb) (hY.reg hb)).trans (add_le_add le_rfl
    (h.engine.interval.put ((hX.reg hb).sup (hY.reg hb)) (h.put ha hw t) |>.trans
      (h.conserved ha hw t).le))


theorem joint [W.Metric] {N} (hn : Amp.Joint M B ta tw N) :
    Amp.Conserved M ta tw (B.cutDeg N) := by
  suffices k : ∀ (ι : Type) [Finite ι] (X : ι → HMat ℕ → W.G.Cut),
      (∀ i, Amp.Primary M B ta tw (X i)) →
      ∀ Y, Lex B Y → Amp.Conserved M ta tw (B.cutDeg Y) →
      (∀ b ∈ B.dom, N b = meets (Y b) (fun i => X i b)) →
      Amp.Conserved M ta tw (B.cutDeg N) by
    obtain ⟨ι,_,X,hX,hn⟩ := hn
    exact fun {_ _} ha => k ι X hX _ h.engine.rule.full.lex h.full_conserved hn ha
  intro ι hι
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro X hX Y hY cY he
    exact ih (X ∘ e) (fun i => hX _) Y hY cY (fun b hb => (he b hb).trans
      (meets_comp_surjective _ (fun i => X i b) e.surjective).symm)
  | h_empty =>
    intro _ _ Y _ cY he a w ha hw t
    have d (b) (hb : b ∈ B.dom) : B.cutDeg N b = B.cutDeg Y b := by
      rw [Pen.cutDeg,Pen.cutDeg,he b hb,meets_empty]
    rw [d _ (h.center ha hw t), d _ (h.diag ha hw)]
    exact cY ha hw t

  | h_option ih =>
    intro X hX Y hY cY he
    have hn : Flat B (X none) := ⟨(hX none).reg,(hX none).flat⟩
    exact fun {_ _} ha => ih (X ∘ some) (fun i => hX _) _ (hY.inf hn.lex)
      (h.inf_conserved hY hn.lex cY (hX none).conserved)
      (fun b hb => (he b hb).trans (meets_option ..)) ha

end Run

theorem RawSeq.strong [EnergyService] [ExpansionService] [RuleService]
    [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat]
    (h : RawSeq M B ta tw Q ν P) : Strong M B ta tw ν :=
  let k := EnergyService.of_seq h
  ⟨h.toAmbient,k.energy,(k.run h.toAmbient).joint⟩


theorem Base.ready [EnergyService] [ExpansionService] [RuleService] [TensorService]
    [T.Laws] [W.Strict] [W.Metric] [W.TensorCompat]
    (h : Base M A H B ta tw Q) (k : Phase M A H B ta tw ν) :
    JointReady M B ta tw ν := by
  choose P hp using (fun n => k (rate n) (rate_pos n))
  have s : RawSeq M B ta tw Q ν P :=
    ⟨h.toAmbient,h.entry,fun n => (TensorService.tensor h).raw (hp n)⟩
  have t := TensorService.spectator h.toAmbient
  exact ⟨s.strong,fun hx => (t.seq s hx).elim (fun _ hy => hy.strong), t.primary⟩

public theorem jointService [EnergyService] [ExpansionService]
    [RuleService] [TensorService] : JointService where
  ready := Base.ready

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
