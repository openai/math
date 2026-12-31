module

public import OAI.NumberTheory.Langlands.ED.Mix.Bobbin.BobbinDecor
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetMover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-! # Jet mover on wires, realized -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix.Bobbin

open ArithmeticIntersections FundamentalCurve Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {S T : HStage R}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
  {w : ℝ} {g : Profile G}

  (h : S.HasJet T l s w 0 g)
  (k : S.HasMover T l s w 0 g)

def jet :
    (wire S.F).Link (gear T.F ((T.slots l).grade w 0 g)) (S.jetMover T l s w 0 g) where
  valid := k.valid.toValid
  app X := (h.baseIso X).iso
  mul X P := by
    let m := S.jet T l s w 0 g
    let i := (wire S.F).comb X P
    apply (m.c.iso i).inv_isIso.cancel_left.mp
    refine ((m.c.iso i).inv_hom_seq _).trans ?_
    exact k.valid.base X P

theorem jet_cut {X} (x : (S.F.bundle X).Cut) :
    (jet h k).cut x = S.jetCut T l s w 0 g x := rfl

variable (v : (T.realizeGrade l w 0 g).IsIso)
  (inc : (l.slots.inc w 0 g).IsIso)

def field :
    (wire S.F).Link (gear R.nInclT (l.slots.slot w g))
      ((S.jetMover T l s w 0 g).seq T.realize.mover) :=
  (jet h k).seq (drive T.realize.toBasedTMap _ _ (v.iso.trans inc.iso))

private theorem compare (D : T.H.Bundle) (E E' : R.Bundle)
    (a : Mor (T.realize.c D.obj) E.obj) (b : Mor E.obj E'.obj)
    (X : R.N) (x : ((T.F.bundle X).tensor D).Cut) :
    T.realizeCoeffCut D E' (a ≫ₐ b) x =
      ((R.ofN X).gen ◁ₐ E.map E' b).push (T.realizeCoeffCut D E a x) := by
  have eq : T.realizeCoeff D E' (a ≫ₐ b) X =
      T.realizeCoeff D E a X ≫ₐ (R.ofN X).obj ◁ₐ b := by
    unfold HStage.realizeCoeff
    erw [Mor.seq_assoc, tMap_seq_tMap, Mor.seq_aid]
  unfold HStage.realizeCoeffCut
  erw [eq, Bundle.map_seq _ ((R.ofN X).tensor E), Mor.seq_push,
    Bundle.map_tensor, Bundle.map_aid]
  rfl

theorem field_cut {X} (x : (S.F.bundle X).Cut) :
    (field h k v inc).cut x =
      l.seedJet s w g (R.ofN X) (S.realize.cut x) := by
  let p := S.jetCut T l s w 0 g x
  let D := (T.slots l).grade w 0 g
  let E := l.slots.grade w 0 g
  let F := l.slots.slot w g
  let i := (IsoA.refl (R.ofN X).gen).tensor (E.mapIso F inc.iso)
  unfold field
  erw [Link.cut_seq, jet_cut]
  refine (compare D E F (T.realizeGrade l w 0 g) (l.slots.inc w 0 g) X p).trans ?_
  change i.hom.push (T.realizeGradeCut l w 0 g p) = _
  rw [show p = S.jetCut T l s w 0 g x from rfl, h.realize_cut]
  exact i.hom_epic.push_pull _

end OAI.NumberTheory.Langlands.ED.Mix.Bobbin
