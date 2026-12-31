module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ground
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
public import OAI.NumberTheory.Langlands.ScoreDirectSum
public import OAI.NumberTheory.Langlands.BiproData.On.Basket
public import OAI.NumberTheory.Langlands.BiproData
import OAI.NumberTheory.Langlands.ScoreCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NWire.NeutralWire

/-! Extending pure-wire charges to all finite-sum wires.
Model these additively by a finite family of pure wires and its
biproduct (arbitrary choice, e.g. singleton with identity). Arrows
have a wire matrix family per block, acting on biproducts via the
matrices of the frame arrows. Tensor uses the structural isomorphisms
on pure wires. Biproduct in neutrals so wire flags are on the generic
fiber, clear if clear on the pure constituents.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open Arith

variable {I : Type} {c : Clock I} {R : Arith} {F : Frame c R.B}

abbrev beadN (g : F.Ground) (X : PureWire c) := (g.neutral X).inN

structure SumWire (g : F.Ground) where
  idx : Type
  [fin : Finite idx]
  wire : idx → PureWire c
  data : BiproData (fun i => beadN g (wire i))

namespace SumWire

attribute [instance] fin

variable {g : F.Ground} (A B : SumWire g)

abbrev bun := R.ofN A.data.obj
abbrev fibre : BiproData (fun i => F.generic (A.wire i)) :=
  R.nGen.mapBipro A.data

def single (g : F.Ground) (X : PureWire c) : SumWire g where
  idx := Unit
  wire _ := X
  data := BiproData.single _ _

abbrev Mat := (j : B.idx) → (i : A.idx) → (A.wire i).Mat (B.wire j)

/-- Realization of matrix family blocks (in neutrals). -/
def arrow (m : A.Mat B) : Mor A.data.obj B.data.obj :=
  A.data.toOn.desc fun i => B.data.toOn.lift fun j => F.map _ _ (m j i)

def map (m : A.Mat B) : Mor A.fibre.obj B.fibre.obj :=
  R.nGen.map (A.arrow B m)

theorem block (m : A.Mat B) (j i) :
    A.fibre.incl i ≫ₐ A.map B m ≫ₐ B.fibre.proj j = F.generic.map _ _ (m j i) := by
  change R.nGen.map (A.data.toOn.incl i) ≫ₐ R.nGen.map _ ≫ₐ R.nGen.map (B.data.toOn.proj j) = _
  erw [← AF.map_seq, ← AF.map_seq, ← Mor.seq_assoc, arrow, BiproData.On.incl_desc,
    BiproData.On.lift_proj]
  rfl

variable [Full R]

def snap (g : F.Ground) (X Y : PureWire c) :
    IsoA (beadN g X ⊗ₒ beadN g Y) (beadN g (X.tensor Y)) :=
  let e := F.mul X Y
  ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩

def tensor : SumWire g where
  idx := A.idx × B.idx
  wire p := (A.wire p.1).tensor (B.wire p.2)
  data := (A.data.tensor B.data).replace fun _ => (snap g _ _).symm

theorem tensor_incl (i j) :
    (A.tensor B).fibre.incl (i,j) =
      (F.generic.mul _ _).inv ≫ₐ A.fibre.incl i ⊗ₐ B.fibre.incl j := by
  change R.nGen.map ((snap g (A.wire i) (B.wire j)).inv ≫ₐ
    A.data.incl i ⊗ₐ B.data.incl j) = _
  erw [AF.map_seq, NWire.tMap]; rfl

theorem tensor_proj (i j) :
    (A.tensor B).fibre.proj (i,j) =
      A.fibre.proj i ⊗ₐ B.fibre.proj j ≫ₐ (F.generic.mul _ _).hom := by
  change R.nGen.map (A.data.proj i ⊗ₐ B.data.proj j ≫ₐ
    (snap g (A.wire i) (B.wire j)).hom) = _
  erw [AF.map_seq, NWire.tMap]; rfl

/-- Wire charge on all sums extending x. -/
structure Extension (g : F.Ground) (x : Assignment F.generic) where
  flags (A : SumWire g) : Score2 A.bun.Cut
  restrict X : flags (single g X) = x.flag X
  natural (A B : SumWire g) m t : (A.map B m).push ((flags A).ge t) ≤ (flags B).ge t
  tensor A B : flags (tensor A B) = (flags A).tensor (flags B)
  clear (A : SumWire g) t : A.bun.Clear ((flags A).ge t)

variable (x : Assignment F.generic)

def direct : Score2 (Sb A.fibre.obj) :=
  let f i := x.flag (A.wire i)
  carry A.fibre.iso.symm
    ⟨.direct (fun i => (f i).toScore), (Score.l2_direct _).mpr fun _ => (f _).l2⟩

theorem ge (t : ℝ) :
    (A.direct x).ge t =
      A.fibre.toOn.collect (fun i => (x.flag (A.wire i)).ge t) := rfl

theorem restrict (g : F.Ground) (X : PureWire c) :
    (single g X).direct x = x.flag X := by
  apply Score2.toScore_injective
  apply Score.ext; funext t
  let A := single g X
  let h := A.fibre.toOn.push_collect (fun i => (x.flag (A.wire i)).ge t) ()
  change (R.nGen.map (aid _)).push _ = _ at h
  erw [AF.map_aid, Mor.aid_push] at h
  exact h

theorem natural (h : x.Charge) (m : A.Mat B) (t : ℝ) :
    (A.map B m).push ((A.direct x).ge t) ≤ (B.direct x).ge t := by
  erw [ge, ge, B.fibre.toOn.le_collect]
  intro j
  erw [← Mor.seq_push, Mor.gc, A.fibre.toOn.collect_le]
  intro i
  erw [← Mor.seq_pull]
  change _ ≤ (A.fibre.incl i ≫ₐ A.map B m ≫ₐ B.fibre.proj j).pull _
  rw [block, ← Mor.push_le_iff]
  exact h.natural ..

theorem clear (h : x.Clear) (t : ℝ) : A.bun.Clear ((A.direct x).ge t) := by
  let Y i := beadN g (A.wire i)
  choose w eq using fun i => (R.exists_sub_nGen_iff (Y i) _).mpr (h (A.wire i) t)
  let W := A.data.toOn.collect w
  refine (R.exists_sub_nGen_iff _ _).mp ⟨W, ?_⟩
  erw [ge]
  apply le_antisymm
  · refine A.fibre.toOn.le_collect.mpr fun i => ?_
    change (R.nGen.map (A.data.toOn.proj i)).push (R.nGen.sub _) ≤ _
    erw [← R.exact_nGen.sub_push, A.data.toOn.push_collect]
    exact (eq i).le
  · refine A.fibre.toOn.collect_le.mpr fun i => ?_
    change _ ≤ (R.nGen.map (A.data.toOn.incl i)).pull _
    erw [← R.exact_nGen.sub_pull, A.data.toOn.pull_collect]
    exact (eq i).ge

private def Kept {X Y : R.G} (f : Mor X Y) (p : Score2 (Sb X)) (q : Score2 (Sb Y)) : Prop :=
  ∀ t, f.push (p.ge t) ≤ q.ge t

private theorem kept {X Y : R.G} (f : Mor X Y) (p : Score2 (Sb X)) (q : Score2 (Sb Y)) :
    Kept f p q ↔ f.ScoreCost p.toScore q.toScore 0 := by
  simp only [Kept, Mor.ScoreCost, sub_zero]

private theorem Kept.both {X Y X' Y' : R.G} {f : Mor X X'} {g : Mor Y Y'}
    {p : Score2 (Sb X)} {p' : Score2 (Sb X')} {q : Score2 (Sb Y)} {q' : Score2 (Sb Y')}
    (h : Kept f p p') (k : Kept g q q') :
    Kept (f ⊗ₐ g) (p.tensor q) (p'.tensor q') := by
  rw [kept] at *
  have e := h.tensor k
  rw [zero_add] at e
  exact e

private theorem keptLeaf (i) :
    Kept (A.fibre.incl i) (x.flag (A.wire i)) (A.direct x) ∧
    Kept (A.fibre.proj i) (A.direct x) (x.flag (A.wire i)) := by
  constructor <;> intro t <;> erw [ge]
  · exact A.fibre.toOn.incl_le_collect (fun i => (x.flag (A.wire i)).ge t) i
  · exact (A.fibre.toOn.push_collect _ i).le

theorem adds (h : x.Charge) : (A.tensor B).direct x = (A.direct x).tensor (B.direct x) := by
  apply Score2.toScore_injective
  apply Score.ext; funext t
  let d := ((A.direct x).tensor (B.direct x)).ge t
  change ((A.tensor B).direct x).ge t = d
  erw [ge]
  apply le_antisymm
  · apply (A.tensor B).fibre.toOn.collect_le.mpr
    rintro ⟨i,j⟩
    change (x.flag ((A.wire i).tensor (B.wire j))).ge t ≤
      ((A.tensor B).fibre.incl (i,j)).pull d
    erw [h.tensor, Frame.pack, carry_ge, Mor.push_le_iff, ← Mor.seq_pull,
      tensor_incl, IsoA.hom_inv_seq, ← Mor.push_le_iff]
    exact (A.keptLeaf x i).1.both (B.keptLeaf x j).1 t
  · apply (A.tensor B).fibre.toOn.le_collect.mpr
    rintro ⟨i,j⟩
    change ((A.tensor B).fibre.proj (i,j)).push d ≤
      (x.flag ((A.wire i).tensor (B.wire j))).ge t
    erw [h.tensor, Frame.pack, carry_ge, tensor_proj, Mor.seq_push]
    exact Mor.push_mono _ ((A.keptLeaf x i).2.both (B.keptLeaf x j).2 t)

def extend (g : F.Ground) (h : x.Charge) (k : x.Clear) : Extension g x where
  flags A := A.direct x
  restrict := restrict x g
  natural A B := natural A B x h
  tensor A B := adds A B x h
  clear A := clear A x k

end SumWire
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
