module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.Cloth
public import OAI.NumberTheory.Langlands.Similarity
public import OAI.NumberTheory.Langlands.ED.PencilBasic

/-! # Transport of parades -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Coda

open ArithmeticIntersections Arith ED
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {φ : Map R S}
variable [Division]
variable {d : Type} [Fintype d]
variable {F : Parade P L G d} {k : Pattern φ Q F}
variable (st : ∀ W, Stitched l (k W))
include st
variable {W V : Width d} {f : Profile G}

theorem out_iso (W w) (hf : l.SlotOK 0 f) : ((k W).out w f).IsIso :=
  ⟨(k W).back w f,(st W).out_back w hf,(st W).back_out w hf⟩

theorem out_slot (a : Division.Arrow W V) (w) (hf : l.SlotOK 0 f) :
    (k W).out w f ≫ₐ ((postParade k).map a).slot w f =
      φ.c.map ((F.map a).slot w f) ≫ₐ (k V).out w f := by
  change _ ≫ₐ (k W).back w f ≫ₐ _ = _
  erw [← Mor.seq_assoc,(st W).out_back w hf,Mor.aid_seq]

theorem slot_iso (w) (hf : l.SlotOK 0 f) :
    ((F.slot w f).post φ.bundleAF).IsoOn ((postParade k).slot w f) Set.univ := by
  apply Diagram.Natural.isoOn (u := fun W => (k W).out w f)
  · exact fun _ _ _ _ a => (out_slot st a w hf).symm
  · exact fun W _ => out_iso st W w hf

theorem out_map (rates : SameRates l l') (uses : t.uses = t'.uses)
    {a : Division.Arrow W V} (ha : (F.map a).Valid l) :
    ((postParade k).map a).Valid l' := by
  constructor
  · intro w f hw hv hf
    rw [← rates.slotOK] at hf
    erw [← (st W).ev hf hw.le, Mor.seq_assoc, out_slot st _ _ hf,
      ← Mor.seq_assoc, ← AF.map_seq, ha.eval hw hv hf, AF.map_seq,
      Mor.seq_assoc,(st V).ev hf hv.le]
    rfl
  · intro p u w f hp le hf
    rw [← rates.slotOK] at hf
    rw [← uses] at hp
    apply (out_iso st W u hf).epic.cancel.mp
    erw [← Mor.seq_assoc, ← (st W).rad hp le hf, Mor.seq_assoc,
      out_slot st _ _ hf, ← Mor.seq_assoc, ← AF.map_seq, ha.rad hp le hf,
      AF.map_seq, Mor.seq_assoc, (st V).rad hp le hf, ← Mor.seq_assoc,
      ← out_slot st _ _ hf, Mor.seq_assoc]
    rfl
  · intro w f g hf hg le
    rw [← rates.slotOK] at hf hg
    apply (out_iso st W w hf).epic.cancel.mp
    erw [← Mor.seq_assoc, ← (st W).res w hf hg le, Mor.seq_assoc,
      out_slot st _ _ hg, ← Mor.seq_assoc, ← AF.map_seq, ha.res w hf hg le,
      AF.map_seq, Mor.seq_assoc, (st V).res w hf hg le, ← Mor.seq_assoc,
      ← out_slot st _ _ hf, Mor.seq_assoc]
    rfl

variable (g : RunnerMorph φ l m s l' m' s')
include g

omit st [Division] in
theorem similarity : s.Similarity s' φ.bundleT 1 :=
  φ.heightSimilarity g.left_valid g.right_valid g.scalar

variable [R.Full] [S.Full]
variable [TapeMap.PhaseAPI] [SetupPricesAPI]
variable [EvalMPAPI] [RatesAPI]

theorem dressed (h : F.Valid l m s) : (postParade k).Valid l' m' s' := by
  have r := g.toPhaseMorph.rates
  have i := similarity g
  exact {
    obj W := post_valid g.toPhaseMorph (h.obj W)
    map a := out_map st r g.uses (h.map a)
    score := h.score
    tape ne := i.pencil (h.tape ne)
    slot := by
      intro w f hf
      rw [← r.slotOK] at hf
      exact (i.pencil (h.slot w hf)).iso g.right_valid.effective (slot_iso st w hf)
  }

omit st in
theorem dress (h : F.Valid l m s) :
    ∃ k : Pattern φ Q F, (∀ W, Stitched l (k W)) ∧ (postParade k).Valid l' m' s' := by
  choose k st using fun W => (post_loom g.toPhaseMorph (h.obj W)).stitch
  exact ⟨k,st,dressed st g h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Coda
