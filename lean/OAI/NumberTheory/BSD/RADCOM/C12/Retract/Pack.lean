module

public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Split

/-! Retract descent on a pack with witnessed projector. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack.Graph
open Sheet Coh
universe u

variable [UPTheory] [Pack.Theory.{u}] [ChartTheory]
  {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {L : Joint U V D}
  {P : Pack F L}

lemma retract {A i p} (h : P.Graph P (i ⊚ p)) (R : D.IRetract A P.tgt i p) :
    ∃ Q : Pack F L, Q.tgt = A ∧ Q.Tight P i := by
  have t : P.Tight P (i ⊚ p) := by
    refine ⟨h, D.chart_tight.mpr ⟨R.projector, ?_⟩⟩
    rw [R.inc.lift_comp R.proj, R.lift.im]
    exact R.saturated
  have w : P.Wit i.im := R.gen.im ▸ t.im
  obtain ⟨Q,hq,_⟩ := w.domain R.inc.on.tgt R.gen.mono
  refine ⟨Q, R.unique ?_ |>.symm, hq⟩
  have e : D.η.ob A = Q.base := R.inc.on.src.symm.trans hq.on.src
  exact ⟨hq.integral,
    (hq.cancel_mono R.gen.mono ⟨R.proj.on.src, R.proj.on.tgt.trans e⟩ h).integral,
    R.comp.trans (congrArg _ e)⟩

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack.Graph
