module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Refine
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Outer
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.RotLift
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.RotAction
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Cylinder

/-! Fine label with witnesses. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open Sheet Coh Diag
open scoped Quaternion

variable [UPTheory] {ι : Type 1} {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {F : W.Strong V} {L : Joint U V D}
  {G : QGroup} {Φ : CoreAction W G} {R : Rig F L Φ}
  {a : ℕ} {I : Type} [Fintype I]
  {c : CalBase D a I (ZSeq G ι)} {s : ZSeq G ι → ℍ} {p : c.Packs F L}

variable [FreeUl U] [Pack.Theory.{1}]

private theorem closed_graph (P : Pack F L) : EndClosed (P.Graph P) :=
  ⟨Pack.Graph.closed P P, fun f g _ => f.sub g, fun f g => f.comp g⟩

private theorem combine [TensorPressureTheory] {l : c.FineLabel}
    (hc : c.Good s) (hp : p.Valid R) (h : c.Refines l)
    (k : ∀ J, p.P.Graph p.P (l.snd.proj J)) :
    c.FineAction l ∧ FineWitness p l := by
  refine ⟨h.fineAction hc (fun J => hp.tgt ▸ (k J).integral), ?_, ?_⟩
  · intro J
    exact (hp.nl.tight hp.nl
      ((closed_graph _).prod l (by rw [h.fst]; exact hp.Y) k J)).im
  · intro q m J
    rw [← Label.proj_tensorRight]
    refine h.first (closed_graph _) ?_ (hp.R_hor q m) ?_ J
    · intro T
      rw [Label.proj_tensorRight]
      refine (hp.Y_hor q m T).mul ?_
      rw [← hc.gen, ← hp.tgt]
      exact Pack.Graph.id _
    · intro T
      rw [Label.proj_tensorLeft]
      refine Pack.Graph.mul ?_ (k T)
      rw [← hc.over (.hor q) m, ← hp.tgt_hor]
      exact Pack.Graph.id _

private theorem exists_fineLabel [TensorPressureTheory] [OuterTheorem.{1}]
    [Split.RepSplitting (UP U (fun _ => W.N))]
    (hc : c.Good s) (hp : p.Valid R) :
    ∃ l, c.FineAction l ∧ FineWitness p l := by
  obtain ⟨o⟩ := OuterTheorem.exists_outer F L
  obtain ⟨K,h,k⟩ := rot_split o hc hp
  obtain ⟨l,r,rfl⟩ := refines hc h
  exact ⟨l, combine hc hp r k⟩

omit [UPTheory] in
theorem refineThm [TensorPressureTheory] [OuterTheorem.{1}] :
    RefineThm where
  refine_label hc hp := exists_fineLabel hc hp

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
