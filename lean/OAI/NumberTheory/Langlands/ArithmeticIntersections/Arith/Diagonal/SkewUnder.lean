module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Skew
public import OAI.NumberTheory.Langlands.Under
public import OAI.NumberTheory.Langlands.UFrame.Moves

/-! Translate diagonal generic comparison to Step. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal

open scoped Ac

variable {I : Type} {U : UFrame I} {R S L : Arith}
    {s : Map S L} {l : ALim U (fun _ => R) s}
    {m : Map R S} (d : Diagonal l.pass m)
    [Serre.Available.{0}]

def access : TI (R.genT.seq ((U.rankedDiagT R.G).seq l.under))
    (d.seqBund.seq (l.closed.genT.seq l.g)) where
  app _ := .refl _
  natural {X Y} f := by
    erw [IsoA.refl_hom, IsoA.refl_hom, Mor.seq_aid, Mor.aid_seq]
    exact l.under_q_map (l.closed.genT.map (d.seqBund.map f))
  mul X Y := by
    apply Eq.trans (b := (l.g.mul (l.closed.genT (d.seqBund X)) (l.closed.genT (d.seqBund Y))).hom)
    · change ((_ ≫ₐ l.under.map (aid _)) ≫ₐ ((U.rankedDiagT R.G).seq l.under).map (aid (R.genT (X ⊗ₒ Y)))) ≫ₐ aid _ = _
      erw [AF.map_aid, Mor.seq_aid, Mor.seq_aid, Mor.seq_aid]
      rfl
    · change _ = aid _ ⊗ₐ aid _ ≫ₐ (_ ≫ₐ l.g.map (aid _)) ≫ₐ (l.closed.genT.seq l.g).map (aid (d.seqBund (X ⊗ₒ Y)))
      erw [AF.map_aid, AF.map_aid, tMap_aid, Mor.aid_seq, Mor.seq_aid, Mor.seq_aid]
  unit := by
    apply Eq.trans (b := l.g.unit.hom)
    · change ((_ ≫ₐ l.under.map (aid _)) ≫ₐ ((U.rankedDiagT R.G).seq l.under).map (aid _)) ≫ₐ aid _ = _
      erw [AF.map_aid, Mor.seq_aid, Mor.seq_aid, Mor.seq_aid]
      rfl
    · change _ = (_ ≫ₐ l.g.map (aid _)) ≫ₐ (l.closed.genT.seq l.g).map (aid (d.seqBund (tUnit _)))
      erw [AF.map_aid, AF.map_aid, Mor.seq_aid, Mor.seq_aid]

variable [R.NeutralTensor]

def skewTI : TI (R.nGenT.seq ((U.rankedDiagT R.G).seq l.under))
    ((R.nGenT.seq m.gT).seq s.gT) where
  app X := (d.access.trans d.sideTI).app (R.ofN X)
  natural f := (d.access.trans d.sideTI).natural (R.nIncl.map f)
  mul X Y := (d.access.trans d.sideTI).mul (R.ofN X) (R.ofN Y)
  unit := (d.access.trans d.sideTI).unit

theorem skewTI_app (X : R.N) :
    d.skewTI.app X = d.sideTI.app (R.ofN X) :=
  IsoA.ext (Mor.aid_seq _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal
