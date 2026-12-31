module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
public import OAI.NumberTheory.Langlands.TensorIsomorphisms

import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Batching calculus

`batch_pair` etc: constructing a batch recursively. `Ports.zip` interleaves
batches and fuses corresponding ports.

`Fuses`: isomorphism given by fusing/splitting wires at a common site,
using only structural isomorphisms. These are free for raw directed prices
(proved elsewhere); in particular they run.

`Runs.batch`: batches of runs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA

variable {C : Ac.{0}} [Tensor C]


private theorem inter_nat {W X Y Z W' X' Y' Z' : C}
    (a : Mor W W') (b : Mor X X') (c : Mor Y Y') (d : Mor Z Z') :
    (a ⊗ₐ b) ⊗ₐ c ⊗ₐ d ≫ₐ (tInterchange ..).hom =
      (tInterchange ..).hom ≫ₐ (a ⊗ₐ c) ⊗ₐ b ⊗ₐ d := by
  simp only [tInterchange, IsoA.trans_hom, IsoA.tensor_hom,
    IsoA.symm_hom, IsoA.refl_hom, Mor.seq_assoc]
  rw [raₐ% tAssoc_nat, ← tAssoc_inv_nat]
  apply congrArg (_ ≫ₐ ·)
  rw [← raₐ% tMap_seq, ← raₐ% tMap_seq, Mor.seq_aid, Mor.aid_seq]
  simp only [Mor.seq_assoc]
  rw [raₐ% tAssoc_inv_nat, ← tAssoc_nat,
    ← raₐ% tMap_seq, ← raₐ% tMap_seq, tBraid_nat, Mor.seq_aid, Mor.aid_seq]

theorem Rewire.inter (A B X Y : Ports C) :
    Rewire ((A ⊗ₚ B) ⊗ₚ X ⊗ₚ Y) ((A ⊗ₚ X) ⊗ₚ B ⊗ₚ Y)
      (tInterchange A.obj B.obj X.obj Y.obj) :=
  (.assoc A B _ : Rewire ..).trans <|
    .trans (.tensor (.refl A)
      (.trans (.symm (.assoc ..)) (.trans (.tensor (.braid ..) (.refl _)) (.assoc ..))))
      (.symm (.assoc ..))

theorem Rewire.structural {A B : Ports C} {e} (h : Rewire A B e) : StructuralIso e := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | tensor _ _ ih jh => exact ih.tensor jh
  | assoc => exact .assoc ..
  | braid => exact .braid ..
  | lunit => exact .lunit ..
  | runit => exact .runit ..

namespace StructuralIso

theorem inter (W X Y Z : C) : StructuralIso (tInterchange W X Y Z) :=
  (Rewire.inter (.leaf W 0) (.leaf X 0) (.leaf Y 0) (.leaf Z 0)).structural

theorem mul (s : Shape) (X Y : s.pos → C) : StructuralIso (s.mul X Y) := by
  induction s with
  | one => exact lunit _
  | leaf => exact refl _
  | pair s t ih jh =>
    exact (inter ..).trans ((ih (X ∘ Sum.inl) (Y ∘ Sum.inl)).tensor
      (jh (X ∘ Sum.inr) (Y ∘ Sum.inr)))

theorem unit (s : Shape) : StructuralIso (s.unit C) := by
  induction s with
  | one | leaf => exact refl _
  | pair s t ih jh => exact (lunit _).symm.trans (ih.tensor jh)

end StructuralIso

/-- Local (same site) structural isomorphisms, composed in parallel with
rewiring. No general composition rule: thus if boundaries are good then
all intermediate wires are good too. -/
inductive Fuses : (A B : Ports C) → IsoA A.obj B.obj → Prop
  | instant {t c A B e} : A.At t c → B.At t c → StructuralIso e → Fuses A B e
  | symm {A B e} : Fuses A B e → Fuses B A e.symm
  | tensor {A B A' B' e f} : Fuses A A' e → Fuses B B' f →
      Fuses (A ⊗ₚ B) (A' ⊗ₚ B') (e.tensor f)
  | pre {A B X e f} : Fuses A B e → Rewire X A f → Fuses X B (f.trans e)

namespace Fuses

variable {A B : Ports C} {e : IsoA A.obj B.obj}

theorem structural (h : Fuses A B e) : StructuralIso e := by
  induction h with
  | instant _ _ he => exact he
  | symm _ ih => exact ih.symm
  | tensor _ _ ih jh => exact ih.tensor jh
  | pre _ hf ih => exact hf.structural.trans ih

theorem runs (h : Fuses A B e) : Runs A B e.hom := by
  suffices Runs A B e.hom ∧ Runs B A e.inv from this.1
  induction h with
  | instant a b _ => exact ⟨.instant a b _, .instant b a _⟩
  | symm _ ih => exact ih.symm
  | tensor _ _ ih jh => exact ⟨ih.1.tensor jh.1, ih.2.tensor jh.2⟩
  | pre _ hf ih => exact ⟨(Runs.rewire hf).seq ih.1, ih.2.seq (.rewire hf.symm)⟩

end Fuses

namespace Ports

variable (A B : Ports C) (s t : Shape)

theorem batch_pair :
    (A ⊗ₚ B).batch s = A.batch s ⊗ᵢₐ B.batch s ≫ᵢₐ s.mul (fun _ => A.obj) (fun _ => B.obj) :=
  rfl

theorem structuralIso_batch : StructuralIso (A.batch s) := by
  induction A using induction with
  | one => exact .unit s
  | leaf => exact .refl _
  | pair A B ih jh =>
    rw [batch_pair]
    exact (ih.tensor jh).trans (.mul ..)

/-- Zip two batches: fuses each pair of corresponding ports. -/
def zip : IsoA ((A.pow s).obj ⊗ₒ (A.pow t).obj) (A.pow (s.pair t)).obj :=
  A.batch s ⊗ᵢₐ A.batch t ≫ᵢₐ (A.batch (s.pair t)).symm

/-- Empty batch. -/
def zipEmpty : IsoA (tUnit C) (A.pow .one).obj := (A.batch .one).symm

/-- Singleton batch. -/
def zipLeaf : IsoA A.obj (A.pow .leaf).obj := (A.batch .leaf).symm

theorem zip_one : (one : Ports C).zip s t = tLUnit (tUnit C) := by
  apply IsoA.ext
  let e := s.unit C ⊗ᵢₐ t.unit C
  change e.hom ≫ₐ e.inv ≫ₐ (tLUnit _).hom = _
  exact e.hom_inv_seq _

theorem zipEmpty_one : (one : Ports C).zipEmpty = .refl _ := rfl

theorem zipLeaf_one : (one : Ports C).zipLeaf = .refl _ := rfl

theorem zipEmpty_pair :
    (A ⊗ₚ B).zipEmpty = (tLUnit _).symm ≫ᵢₐ A.zipEmpty ⊗ᵢₐ B.zipEmpty :=
  rfl

theorem zipLeaf_pair :
    (A ⊗ₚ B).zipLeaf = A.zipLeaf ⊗ᵢₐ B.zipLeaf :=
  IsoA.refl_trans (A.zipLeaf ⊗ᵢₐ B.zipLeaf)

private theorem mul_pair (X Y : C) :
    (s.pair t).mul (fun _ => X) (fun _ => Y) = tInterchange .. ≫ᵢₐ
      s.mul (fun _ => X) (fun _ => Y) ⊗ᵢₐ t.mul (fun _ => X) (fun _ => Y) :=
  rfl

theorem zip_pair :
    (A ⊗ₚ B).zip s t = (tInterchange ..).symm ≫ᵢₐ A.zip s t ⊗ᵢₐ B.zip s t := by
  rw [zip, zip, zip, batch_pair, batch_pair, batch_pair, mul_pair,
    IsoA.tensor_trans, IsoA.tensor_trans]
  apply IsoA.ext
  simp only [IsoA.trans_hom, IsoA.symm_hom, IsoA.trans_inv, Mor.seq_assoc, IsoA.hom_inv_seq]
  simp only [IsoA.tensor_hom, IsoA.symm_hom, IsoA.tensor_inv]
  rw [raₐ% IsoA.inv_natural (inter_nat (A.batch s).hom (A.batch t).hom
    (B.batch s).hom (B.batch t).hom)]

theorem fuses_zip :
    Fuses (A.pow s ⊗ₚ A.pow t) (A.pow (s.pair t)) (A.zip s t) := by
  induction A using induction with
  | one =>
    rw [zip_one]
    exact .instant (t := 0) (c := 0) (.pair .one .one) .one (.lunit _)
  | leaf X r c =>
    let L := leaf X r c
    exact .instant (.pair .leaf .leaf) .leaf
      (((L.structuralIso_batch s).tensor (L.structuralIso_batch t)).trans
        (L.structuralIso_batch _).symm)
  | pair A B ih jh =>
    rw [zip_pair]
    exact (ih.tensor jh).pre (Rewire.inter (A.pow s) (A.pow t) (B.pow s) (B.pow t)).symm

theorem fuses_zipEmpty : Fuses .one (A.pow .one) A.zipEmpty := by
  induction A using induction with
  | one => exact .instant (t := 0) (c := 0) .one .one (.refl _)
  | leaf => exact .instant .one .leaf (.refl _)
  | pair A B ih jh => exact (ih.tensor jh).pre (.symm (.lunit _))

theorem fuses_zipLeaf : Fuses A (A.pow .leaf) A.zipLeaf := by
  induction A using induction with
  | one => exact .instant (t := 0) (c := 0) .one .one (.refl _)
  | leaf => exact .instant .leaf .leaf (.refl _)
  | pair A B ih jh =>
    rw [zipLeaf_pair]
    exact ih.tensor jh

end Ports

variable (A B : Ports C)

theorem batch_empty (f : Shape.one.pos → Mor A.obj B.obj) :
    batch A B .one f = A.zipEmpty.inv ≫ₐ B.zipEmpty.hom := by
  rw [batch, Shape.map_one, Mor.aid_seq]
  rfl

theorem batch_single (f : Shape.leaf.pos → Mor A.obj B.obj) :
    batch A B .leaf f = A.zipLeaf.inv ≫ₐ f () ≫ₐ B.zipLeaf.hom :=
  rfl

theorem batch_pair (s t : Shape) (f : (s.pair t).pos → Mor A.obj B.obj) :
    batch A B (s.pair t) f =
      (A.zip s t).inv ≫ₐ
      batch A B s (fun i => f (.inl i)) ⊗ₐ batch A B t (fun i => f (.inr i)) ≫ₐ
      (B.zip s t).hom := by
  simp only [batch, Ports.zip, Shape.map_pair, tMap_seq, IsoA.trans_inv, IsoA.trans_hom,
    IsoA.symm_hom, IsoA.symm_inv, Mor.seq_assoc, ← IsoA.tensor_hom, ← IsoA.tensor_inv,
    IsoA.inv_hom_seq]

theorem batch_aid (s : Shape) : batch A A s (fun _ => aid _) = aid _ := by simp [batch]

theorem batch_seq (D : Ports C) (s : Shape)
    (f : s.pos → Mor A.obj B.obj) (g : s.pos → Mor B.obj D.obj) :
    batch A D s (fun i => f i ≫ₐ g i) = batch A B s f ≫ₐ batch B D s g := by
  simp [batch, Shape.map_seq, Mor.seq_assoc]

theorem Runs.batch {A B : Ports C} {s : Shape} {f : s.pos → Mor A.obj B.obj}
    (hf : ∀ i, Runs A B (f i)) : Runs (A.pow s) (B.pow s) (batch A B s f) := by
  induction s with
  | one =>
    rw [batch_empty]
    exact A.fuses_zipEmpty.symm.runs.seq B.fuses_zipEmpty.runs
  | leaf =>
    rw [batch_single]
    exact A.fuses_zipLeaf.symm.runs.seq ((hf ()).seq B.fuses_zipLeaf.runs)
  | pair s t ih jh =>
    rw [batch_pair]
    exact (A.fuses_zip s t).symm.runs.seq <|
      ((ih (fun i => hf (.inl i))).tensor (jh (fun i => hf (.inr i)))).seq
        (B.fuses_zip s t).runs

theorem batch_tensor (X Y : Ports C) (s : Shape)
    (f : s.pos → Mor A.obj B.obj) (g : s.pos → Mor X.obj Y.obj) :
    batch (A ⊗ₚ X) (B ⊗ₚ Y) s (fun i => f i ⊗ₐ g i) =
      batch A B s f ⊗ₐ batch X Y s g := by
  induction s with
  | one =>
    simp only [batch_empty, Ports.zipEmpty_pair, IsoA.trans_hom, IsoA.trans_inv,
      Mor.seq_assoc, IsoA.inv_hom_seq, IsoA.tensor_hom, IsoA.tensor_inv, tMap_seq]
  | leaf =>
    simp only [batch_single, Ports.zipLeaf_pair, IsoA.tensor_hom, IsoA.tensor_inv, tMap_seq]
  | pair s t ih jh =>
    rw [batch_pair, batch_pair, batch_pair, Ports.zip_pair, Ports.zip_pair, ih, jh]
    simp only [IsoA.trans_hom, IsoA.trans_inv, IsoA.symm_hom, IsoA.symm_inv,
      IsoA.tensor_hom, IsoA.tensor_inv, Mor.seq_assoc, tMap_seq]
    rw [← raₐ% inter_nat, IsoA.hom_inv_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
