module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.Plain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.House.House
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.One
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde.ScalarAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseRed

/-!
# Comparisons of scalar scans

Scalar transactions respect sensor sensing (`Sonde.scalarTest`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory SharedCat P2 Log

attribute [local instance] Vec.pushId

namespace Plain

variable (R : Realization) [R.World]
variable {α β I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {b : Budget α} {c : Budget β}
variable {B : α → AxBlock ℝ I} {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}

/-- Unit point from scalar frame. -/
abbrev unitPt (b : Budget α) (B : α → AxBlock ℝ I) : Pt (Plain R b B) :=
  R.frame.funitPt b (fun i => ((B i).map phy).ord)

/-- Reindexing with budget domination. -/
abbrev reindex (B : α → AxBlock ℝ I) (r : β → α) (le : (b.comp r).LinLe c) :
    Txn (Obj.change (House.pull B r le.le)) (Twist.reindexMap r le.lin)
      (Plain R b B) (Plain R c (fun i => B (r i))) :=
  R.frame.reidx (fun i => ((B i).map phy).ord) r le.le le.lin

/-- Growth within a family. -/
abbrev inflate (b : Budget α) (e : I ↪ J) (h : ∀ i, (B i).Sub e (C i)) :
    Txn (Obj.change (House.grow id (.refl b) (fun i => (h i).subset)))
      (Twist.inflateMap (Ctrl.const b.u R.ref) e)
      (Plain R b B) (Plain R b C) :=
  R.frame.fgrow b e fun i => ((h i).map phy).ord

/-- Stacking within a family. -/
abbrev stack (b : Budget α) (e : I ↪ K) (f : J ↪ K)
    (h : ∀ i, (B i).Sub e (D i)) (k : ∀ i, (C i).Sub f (D i))
    (hd : ∀ i, Disjoint (B i).s (C i).s) :
    Stack (House.tensor (fun i => ⟨(h i).subset, (k i).subset, hd i⟩)).day
      (Twist.joinMap (Ctrl.const b.u R.ref) e f)
      (Plain R b B) (Plain R b C) (Plain R b D) :=
  R.frame.fstack b e f
    (fun i => ((h i).map phy).ord) (fun i => ((k i).map phy).ord)
    (fun i => AxBlock.disjoint_ord (AxBlock.disjoint_map phy (hd i)))

lemma unit_test (s : Sonde R b B) :
    s.scalarTest.pt (unitPt R b B) = s.sense.unitPt :=
  (s.pt_scalarTest _).trans
    (congrArg s.sense.basePt
      ((R.refine s.p).sense_unit s.n b (fun i => (B i).map phy) s.i))

lemma reindex_test (B : α → AxBlock ℝ I) (r : β → α) (le : (b.comp r).LinLe c)
    (s : Sonde R c (fun i => B (r i))) (x : Pt (Plain R b B)) :
    s.scalarTest.pt ((reindex R B r le).pt x) =
      (s.atIndex (r s.i) : Sonde R b B).scalarTest.pt x := by
  rw [s.pt_scalarTest, (s.atIndex (r s.i) : Sonde R b B).pt_scalarTest]
  exact congrArg s.sense.basePt
    ((R.refine s.p).sense_reidx s.n b (fun i => (B i).map phy) r le.le le.lin s.i x)

lemma inflate_test (e : I ↪ J) (h : ∀ i, (B i).Sub e (C i))
    (s : Sonde R b C) (x : Pt (Plain R b B)) :
    s.scalarTest.pt ((inflate R b e h).pt x) =
      ((s.atIndex s.i : Sonde R b B).sense.grow e ((h s.i).map phy) 1).pt
        ((s.atIndex s.i : Sonde R b B).scalarTest.pt x) := by
  rw [s.pt_scalarTest, (s.atIndex s.i : Sonde R b B).pt_scalarTest, Sense.grow_base]
  exact congrArg s.sense.basePt
    ((R.refine s.p).sense_grow s.n b s.i (fun i => (h i).map phy) x)

lemma stack_test (e : I ↪ K) (f : J ↪ K)
    (h : ∀ i, (B i).Sub e (D i)) (k : ∀ i, (C i).Sub f (D i))
    (hd : ∀ i, Disjoint (B i).s (C i).s)
    (s : Sonde R b D) (x : Pt (Plain R b B)) (y : Pt (Plain R b C)) :
    s.scalarTest.pt ((stack R b e f h k hd).pt x y) =
      ((s.atIndex s.i : Sonde R b B).sense.square e f ((h s.i).map phy) ((k s.i).map phy)
        (AxBlock.disjoint_map phy (hd s.i))).pt
          ((s.atIndex s.i : Sonde R b B).scalarTest.pt x)
          ((s.atIndex s.i : Sonde R b C).scalarTest.pt y) := by
  rw [s.pt_scalarTest, (s.atIndex s.i : Sonde R b B).pt_scalarTest,
    (s.atIndex s.i : Sonde R b C).pt_scalarTest]
  erw [Sense.square_base]
  exact congrArg s.sense.basePt
    ((R.refine s.p).sense_stack s.n b s.i
      (fun i => (h i).map phy) (fun i => (k i).map phy)
      (fun i => AxBlock.disjoint_map phy (hd i)) x y)

lemma push_reindex (B : α → AxBlock ℝ I) (r : β → α) (le : (b.comp r).LinLe c)
    (s : Sonde R c (fun i => B (r i))) :
    (scan R b B).Push (scan R c (fun i => B (r i))) (reindex R B r le)
      (s.atIndex (r s.i)) s (.id _) where
  rays := Twist.reindexMap_rays _ _
  rays' := .id _
  pt x := (reindex_test R B r le s x).trans (Txn.pt_id _).symm

lemma push_inflate (e : I ↪ J) (h : ∀ i, (B i).Sub e (C i))
    (s : Sonde R b C) :
    (scan R b B).Push (scan R b C) (inflate R b e h)
      (s.atIndex s.i) s ((s.atIndex s.i : Sonde R b B).sense.grow e ((h s.i).map phy) 1) where
  rays := Twist.inflateMap_rays _ _ _
  rays' := LegTwist.inflateTMap_rays _ _ _
  pt := inflate_test R e h s

lemma stacks_stack (e : I ↪ K) (f : J ↪ K)
    (h : ∀ i, (B i).Sub e (D i)) (k : ∀ i, (C i).Sub f (D i))
    (hd : ∀ i, Disjoint (B i).s (C i).s) (s : Sonde R b D) :
    (scan R b B).Stacks (scan R b C) (scan R b D) (stack R b e f h k hd)
      (s.atIndex s.i) (s.atIndex s.i) s
      ((s.atIndex s.i : Sonde R b B).sense.square e f ((h s.i).map phy) ((k s.i).map phy)
        (AxBlock.disjoint_map phy (hd s.i))) where
  rays_left := Twist.joinMap_left_rays _ _ _ _
  rays_right := Twist.joinMap_right_rays _ _ _ _
  rays_left' := LegTwist.joinMap_left_rays _ _ _ _
  rays_right' := LegTwist.joinMap_right_rays _ _ _ _
  pt := stack_test R e f h k hd s

lemma red_test (s : Sonde R b B) {m} (hm : m ≤ s.n) (x : Pt (Plain R b B)) :
    (s.power m).scalarTest.pt x = (s.sense.red hm 1).pt (s.scalarTest.pt x) := by
  rw [(s.power m).pt_scalarTest, s.pt_scalarTest, Sense.red_base]
  exact congrArg (s.power m).sense.basePt
    ((R.refine s.p).senseTxn_red b (fun i => (B i).map phy) hm s.i x).symm

lemma red (s : Sonde R b B) {m} (hm : m ≤ s.n) :
    (scan R b B).Red s hm (s.sense.red hm 1) :=
  ⟨red_test R s hm⟩

end Plain
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
