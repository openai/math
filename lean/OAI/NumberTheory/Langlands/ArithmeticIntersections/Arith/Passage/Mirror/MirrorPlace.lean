module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.PlaceBasics

/-!
# Correspondence of places through a mirror
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Mirror

open CategoryTheory.Langlands

variable {I : Type} {U : UFrame I} {R R' : I → Arith} {S S' : Arith}

private theorem lineUnit_flip {v : S.Place} {v' : S'.Place} {s : Reversal S S'}
    (h : s.Reflects v v') :
    s.unitBundle.hom ≫ₐ s.map (v.lineBundle 0) S.unit v.lineUnit.hom ≫ₐ
      (h.lineIso (add_zero _)).inv =
    v'.lineUnit.inv := by
  apply S'.unit.map_injective (v'.lineBundle 0)
  rw [Bundle.map_seq _ (s.bundle S.unit), Bundle.map_seq _ (s.bundle (v.lineBundle 0)),
    s.map_unitBundle_hom, s.map_map, Place.map_lineUnit_hom, Contra.map_aid,
    h.map_lineIso_inv, Place.map_lineUnit_inv]
  change s.unit.hom ≫ₐ aid _ ≫ₐ s.unit.inv = aid _
  simp

private theorem lineUnit_flip' {v : S.Place} {v' : S'.Place} {s : Reversal S S'}
    (h : s.Reflects v v') :
    (h.lineIso (add_zero 0)).hom ≫ₐ s.map S.unit (v.lineBundle 0) v.lineUnit.inv ≫ₐ
      s.unitBundle.inv =
    v'.lineUnit.hom := by
  apply (v'.lineBundle 0).map_injective S'.unit
  simp [Bundle.map_seq _ (s.bundle S.unit), Bundle.map_seq _ (s.bundle (v.lineBundle 0)),
    h.map_lineIso, s.map_map, s.map_unitBundle_inv]
  change s.unit.hom ≫ₐ aid _ ≫ₐ s.unit.inv = aid _
  simp

private theorem step_flip {v : S.Place} {v' : S'.Place} {s : Reversal S S'}
    (h : s.Reflects v v') {a b c d} (ha : a + d = 0) (hb : b + c = 0) (hle : a ≤ b) :
    (h.lineIso hb).hom ≫ₐ s.map (v.lineBundle a) (v.lineBundle b) (v.step a b) ≫ₐ
      (h.lineIso ha).inv = v'.step c d := by
  rw [← Mor.seq_assoc, ← h.lineIso_step ha hb hle]
  simp

variable {p : Passage U R S} {q : Passage U R' S'}
  {r : ∀ i, Reversal (R' i) (R i)} {s : Reversal S S'} (m : p.Mirror q r s)

theorem unit_eq :
    q.unit = (m.mate p.unit (fun i => (R' i).unit) (fun i => (r i).unitBundle)).via s.unitBundle.symm := by
  rw [m.unit, Bridge.via_via, IsoA.self_trans_symm, Bridge.via_refl]

variable {v : ∀ i, (R i).Place} {v' : ∀ i, (R' i).Place} {w : S.Place} {w' : S'.Place}
  (hr : ∀ i, (r i).Reflects (v' i) (v i)) (hs : s.Reflects w w') (b : PlaceBridge p v w)

def line {a a' : ℝ} (ha : a' + a = 0) : Bridge q (fun i => (v' i).lineBundle a') (w'.lineBundle a') :=
  (m.mate (b.line a) (fun i => (v' i).lineBundle a') (fun i => (hr i).lineIso ha)).via
    (hs.lineIso ((add_comm _ _).trans ha)).symm

private theorem mor_lineUnit :
    (m.line hr hs b (add_zero 0)).mor q.unit (fun i => (v' i).lineUnit.hom) =
      w'.lineUnit.hom := by
  have t : p.unit.mor (b.line 0) (fun i => (v i).lineUnit.inv) = w.lineUnit.inv := by
    exact congrArg IsoA.inv
      (show (b.line 0).morIso p.unit (fun i => (v i).lineUnit) = _ from
        IsoA.ext b.mor_lineUnit)
  rw [line, m.unit_eq, Bridge.via_mor, m.mor]
  simp only [lineUnit_flip, t]
  exact lineUnit_flip' hs

theorem mor_step {a c a' c'} (ha : a' + a = 0) (hc : c' + c = 0) :
    (m.line hr hs b ha).mor (m.line hr hs b hc) (fun i => (v' i).step a' c') = w'.step a' c' := by
  by_cases h : a' ≤ c'
  · rw [line, line, Bridge.via_mor, m.mor]
    rw [funext (fun i => step_flip (hr i) ha hc h), b.mor_step]
    exact step_flip hs ((add_comm _ _).trans hc) ((add_comm _ _).trans ha) (by linarith)
  · simp [Place.step, h, Bridge.mor_zero]

/-- Mirror carries place bridges. -/
def place : PlaceBridge q v' w' where
  weight := by
    rw [hs.weight, ← funext (fun i => (hr i).weight)]
    exact b.weight
  line a := m.line hr hs b (add_neg_cancel a)
  unit := by
    apply PlaceBridge.line_unit
    · exact fun a c => m.mor_step hr hs b (add_neg_cancel a) (add_neg_cancel c)
    · simpa only [neg_zero] using m.mor_lineUnit hr hs b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Mirror
