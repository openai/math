module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Margin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.House.House
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector

/-!
# Catalog of integral models up to a given length

Given a model plan, a catalog is a compatible assignment of integral
models for all valid families (including allowance of the axis blocks
and control of the words) with all words of length at most n.
Catalogs will occur in inductive constructions: we include operations
of uniform rebracketing and base-multiplicity matrices, not further
operations such as cutoff transport.

This file is just the interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Log

/-- The underlying integral models and their comparisons to sensors. -/
structure Catalog.Models (R : Realization) [R.World] (M : ModelPlan) (n : ℕ∞) where
  X {α I : Type} [Finite I] [LinearOrder I] (b : Budget α) (B : α → AxBlock ℝ I)
      (w : α → Wrd I) :
    Room R B (.ord b I)
  scan {α I : Type} [Finite I] [LinearOrder I] {b : Budget α} {B : α → AxBlock ℝ I}
      {w : α → Wrd I} (hw : M.OK n b B w) :
    Scan (.ord b I) (X b B w) (fun s => s.sense.X (w s.i))

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
variable {α β I J K : Type} [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]

abbrev Catalog.Models.station (C : Catalog.Models R M n)
    (b : Budget α) (B : α → AxBlock ℝ I) :
    Station R B (.ord b I) where
  Valid := M.OK n b B
  X := C.X b B
  scan := C.scan

/-- A catalog of models and comparisons. -/
structure Catalog (R : Realization) [R.World] (M : ModelPlan) (n : ℕ∞)
    extends Catalog.Models R M n where
  frame {α I : Type} [Finite I] [LinearOrder I] {b : Budget α} {B : α → AxBlock ℝ I}
      {w : α → Wrd I} (hw : M.OK n b B w) :
    IsFrame hw.margin hw.margin FrameRule (RΓ (X b B w))

  /-- Gate regularity. -/
  gate {α I : Type} [Finite I] [LinearOrder I] {b : Budget α} {B : α → AxBlock ℝ I}
      {w : α → Wrd I} (hw : M.OK n b B w) {k : Gate b I} (hk : k.WF) :
    (toModels.station b B).Slot (k.cuts (.ord b I)) w

  /-- Uniform coefficient maps. -/
  uniform {α I : Type} [Finite I] [LinearOrder I] {b : Budget α} {B : α → AxBlock ℝ I}
      {w v : α → Wrd I} (hw : M.OK n b B w) (hv : M.OK n b B v)
      {f : ∀ i, Matrix (v i).ι (w i).ι ℤ}
      (hu : ∀ i, WW.Uniform (w i) (v i) (f i)) (hb : BoxMat f) :
    (toModels.station b B).Has [] 0 (fun i => (WAtom.coeff (w i) (v i) (f i)).op)

  /-- Power-coherent sensor comparisons. -/
  red_test {α I : Type} [Finite I] [LinearOrder I] {b : Budget α} {B : α → AxBlock ℝ I}
      {w : α → Wrd I} (hw : M.OK n b B w) (s : Sonde R b B) {m : ℕ} (hm : m ≤ s.n)
      (x : Pt (X b B w)) :
    ((scan hw).test (.mk s.i s.p m)).pt x =
      (s.sense.red hm (w s.i)).pt (((scan hw).test s).pt x)

  /-- Empty-word comparison. -/
  scalar {α I : Type} [Finite I] [LinearOrder I] (b : Budget α) {B : α → AxBlock ℝ I}
      (hB : ∀ i, M.Allows (B i)) :
    Plain R b B ≅ X b B (fun _ => 1)

  scalar_test {α I : Type} [Finite I] [LinearOrder I] (b : Budget α) {B : α → AxBlock ℝ I}
      (hB : ∀ i, M.Allows (B i)) (s : Sonde R b B) (x : Pt (Plain R b B)) :
    ((scan (.one b hB)).test s).pt (x.ap (scalar b hB).hom) = s.scalarTest.pt x

  reindex {α β I : Type} [Finite I] [LinearOrder I]
      {b : Budget α} {B : α → AxBlock ℝ I} {w : α → Wrd I} (hw : M.OK n b B w)
      (r : β → α) {c : Budget β} (le : (b.comp r).LinLe c) :
    Txn (Obj.change (House.pull B r le.le)) (Twist.reindexMap r le.lin)
      (X b B w) (X c (fun i => B (r i)) (fun i => w (r i)))
  reindex_test {α β I : Type} [Finite I] [LinearOrder I]
      {b : Budget α} {B : α → AxBlock ℝ I} {w : α → Wrd I} (hw : M.OK n b B w)
      (r : β → α) {c : Budget β} (le : (b.comp r).LinLe c)
      (s : Sonde R c (fun i => B (r i))) (x : Pt (X b B w)) :
    ((scan (hw.reindex r le)).test s).pt ((reindex hw r le).pt x) =
      ((scan hw).test (s.atIndex (r s.i))).pt x

  grow {α β I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
      {b : Budget α} {B : α → AxBlock ℝ I} {w : α → Wrd I} (hw : M.OK n b B w)
      (r : β → α) {c : Budget β} (le : (b.comp r).LinLe c) (e : I ↪ J)
      {D : β → AxBlock ℝ J} (h : ∀ i, (B (r i)).Sub e (D i)) (hD : ∀ i, M.Allows (D i)) :
    Txn (Obj.change (House.grow r le.le (fun i => (h i).subset)))
      ((Twist.reindexMap r le.lin).trans (Twist.inflateMap (Ctrl.const c.u R.ref) e))
      (X b B w) (X c D (fun i => (w (r i)).reaxis e))
  grow_test {α β I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
      {b : Budget α} {B : α → AxBlock ℝ I} {w : α → Wrd I} (hw : M.OK n b B w)
      (r : β → α) {c : Budget β} (le : (b.comp r).LinLe c) (e : I ↪ J)
      {D : β → AxBlock ℝ J} (h : ∀ i, (B (r i)).Sub e (D i)) (hD : ∀ i, M.Allows (D i))
      (s : Sonde R c D) (x : Pt (X b B w)) :
    ((scan ((hw.reindex r le).reaxis hD (fun _ => e))).test s).pt ((grow hw r le e h hD).pt x) =
      ((s.atIndex (r s.i) : Sonde R b B).sense.grow e ((h s.i).map phy) (w (r s.i))).pt
        (((scan hw).test (s.atIndex (r s.i))).pt x)

  stack {α I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
      [Finite K] [LinearOrder K] {b : Budget α}
      {B : α → AxBlock ℝ I} {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
      {w : α → Wrd I} {v : α → Wrd J} (hw : M.OK n b B w) (hv : M.OK n b C v)
      (e : I ↪ K) (f : J ↪ K) (h : ∀ i, (B i).Sub e (D i)) (k : ∀ i, (C i).Sub f (D i))
      (hd : ∀ i, Disjoint (B i).s (C i).s)
      (hp : M.OK n b D (fun i => (w i).reaxis e * (v i).reaxis f)) :
    Stack (House.tensor (fun i => ⟨(h i).subset, (k i).subset, hd i⟩)).day
      (Twist.joinMap (Ctrl.const b.u R.ref) e f)
      (X b B w) (X b C v) (X b D (fun i => (w i).reaxis e * (v i).reaxis f))
  stack_test {α I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
      [Finite K] [LinearOrder K] {b : Budget α}
      {B : α → AxBlock ℝ I} {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
      {w : α → Wrd I} {v : α → Wrd J} (hw : M.OK n b B w) (hv : M.OK n b C v)
      (e : I ↪ K) (f : J ↪ K) (h : ∀ i, (B i).Sub e (D i)) (k : ∀ i, (C i).Sub f (D i))
      (hd : ∀ i, Disjoint (B i).s (C i).s)
      (hp : M.OK n b D (fun i => (w i).reaxis e * (v i).reaxis f))
      (s : Sonde R b D) (x : Pt (X b B w)) (y : Pt (X b C v)) :
    ((scan hp).test s).pt ((stack hw hv e f h k hd hp).pt x y) =
      ((s.atIndex s.i : Sonde R b B).sense.stack e f ((h s.i).map phy) ((k s.i).map phy)
        (AxBlock.disjoint_map phy (hd s.i)) (w s.i) (v s.i)).pt
          (((scan hw).test (s.atIndex s.i)).pt x)
          (((scan hv).test (s.atIndex s.i)).pt y)


namespace Catalog

variable (A : Catalog R M n)
variable {b : Budget α} {c : Budget β} {B : α → AxBlock ℝ I} {w : α → Wrd I}

lemma isPMat (hw : M.OK n b B w) :
    IsPMat ((atlas (Ctrl b.u Pole)).rays I (Ctrl b.u Seam)) (A.X b B w) :=
  (A.scan hw).pm

@[simp] lemma station_valid :
    (A.station b B).Valid w ↔ M.OK n b B w := Iff.rfl

lemma weave {v : α → Wrd I} (hw : M.OK n b B w) (hv : M.OK n b B v)
    (e : ∀ i, WW.Weave (w i) (v i)) :
    (A.station b B).Has [] 0 (fun i => .weave (e i)) :=
  A.uniform hw hv (fun i => (e i).uniform) (.weave e)

/-- Growth within a family. -/
abbrev inflate (hw : M.OK n b B w) (e : I ↪ J)
    {D : α → AxBlock ℝ J} (h : ∀ i, (B i).Sub e (D i)) (hD : ∀ i, M.Allows (D i)) :
    Txn (Obj.change (House.grow id (.refl b) (fun i => (h i).subset)))
      (Twist.inflateMap (Ctrl.const b.u R.ref) e)
      (A.X b B w) (A.X b D (fun i => (w i).reaxis e)) :=
  A.grow hw id (.refl b) e h hD

lemma inflate_test (hw : M.OK n b B w) (e : I ↪ J)
    {D : α → AxBlock ℝ J} (h : ∀ i, (B i).Sub e (D i)) (hD : ∀ i, M.Allows (D i))
    (s : Sonde R b D) (x : Pt (A.X b B w)) :
    ((A.scan (hw.reaxis hD (fun _ => e))).test s).pt ((A.inflate hw e h hD).pt x) =
      ((s.atIndex s.i : Sonde R b B).sense.grow e ((h s.i).map phy) (w s.i)).pt
        (((A.scan hw).test (s.atIndex s.i)).pt x) :=
  A.grow_test hw id (.refl b) e h hD s x

end Catalog
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
