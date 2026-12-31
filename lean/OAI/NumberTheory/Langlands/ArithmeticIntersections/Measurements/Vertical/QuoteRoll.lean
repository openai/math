module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Receipt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Batch

/-!
Bill with record-only stock equals quote with deterministic record stamps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal

variable {p : ℕ} [Fact p.Prime] {N L I J : Type} [Finite L]
variable {c : LocalScene p N} {K : Kit c.s p N L}
variable {T : Stamp c.s p N L}

variable [Process] [Helpers]

/-- When the stock would already be legal on empty oscillators, it
factors completely out of the extraction. -/
lemma bill_loose (h : K.Good) (ht : T.Legal K.osc) (hs : Kit.empty.Legal K.stock) :
    bill c K T = c.frame.quote c.reader K.osc T * bill c ⟨.empty, K.stock⟩ .one := by
  rw [bill_packet h ht,bill]
  simp only [Probe.mul_iSup]
  refine iSup_congr fun _ => iSup_congr fun hw => ?_
  have hu := hw.roll_legal hs Stamp.legal_one
  rw [Kit.empty_osc] at hu
  have k := Frame.damp_union c.readerLaw noPenalty h.toValid Osc.valid_empty (by simp) ht hu
  rw [Osc.union_empty] at k
  exact k

variable [Fintype I] [Finite J] (x : I → Book N) (f : I → L → J)

private lemma records_quote (h : K.Good) (ht : T.Legal K.osc) :
    c.frame.quote c.reader K.osc ((batch (fun i => .record (x i) (f i))).pair T) =
      (⨆ i, c.D.record (x i) (f i)).val * c.frame.quote c.reader K.osc T := by
  let F (i) : Stamp c.s p N L := .record (x i) (f i)
  have hF (i) : (F i).Legal K.osc := Stamp.legal_record _ _
  have hp s : ((packet F s).pair T).Legal K.osc :=
    (legal_packet (fun i _ => hF i)).pair ht
  have aux (s : Finset I) :
      c.frame.quote c.reader K.osc ((packet F s).pair T) =
        (s.sup (fun i => c.D.record (x i) (f i))).val * c.frame.quote c.reader K.osc T := by
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sup_empty,State.val_bot,one_mul]
      exact Frame.damp_same c.readerLaw _ h.toValid (hp _)
        (((packet_empty F).pair (.refl _)).trans (.one_pair _))
    | cons i s hi ih =>
      refine (Frame.damp_same c.readerLaw _ h.toValid (hp _)
        (((packet_cons F hi).pair (.refl _)).trans (.assoc ..))).trans ?_
      rw [Finset.sup_cons,State.val_sup,mul_assoc,← ih]
      exact (Frame.damp_record c.readerLaw _ h.toValid (hp s) (x i) (f i)).trans
        (congrArg (· * _) (c.reader_record ..))
  refine (Frame.damp_same c.readerLaw _ h.toValid (hp _) ((packet_univ F).pair (.refl _))).symm.trans ?_
  simpa [Finset.sup_eq_iSup] using aux Finset.univ

lemma bill_records (h : K.Good) (ht : T.Legal K.osc)
    (hs : K.stock = ⋃ i, slate (x i) (f i)) :
    bill c K T =
      c.frame.quote c.reader K.osc ((batch (fun i => .record (x i) (f i))).pair T) := by
  have eq : (Kit.mk Osc.empty K.stock) = Kit.empty.add (⋃ i, slate (x i) (f i)) :=
    Kit.ext rfl (hs.trans (Set.empty_union _).symm)
  rw [records_quote x f h ht, bill_loose h ht (by rw [hs]; exact Kit.legal_slates),
    eq, bill_slates Kit.good_empty Stamp.legal_one, bill_empty_one,mul_one,mul_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
