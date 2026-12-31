module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Send

/-!
# Ribbons through the passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac
open Coat Cloud
variable [Wires.ExtensionKit.{0,0}]

namespace Passage
variable (q : Passage)

/-- Wire frame, strict tensor. We'll close ribbons under both passive and
active arrow operations in the two chambers. -/
structure Ribbon (X : q.N) (X' : q.N') where
  iso : IsoA (q.img X) X'

def straight (X : q.N) : q.Ribbon X (q.img X) := ⟨.refl _⟩

namespace Ribbon
variable {q} {X Y Z : q.N} {X' Y' Z' : q.N'}
variable (a : q.Ribbon X X') (b : q.Ribbon Y Y') (c : q.Ribbon Z Z')

def weave : q.Ribbon (X ⊗ₒ Y) (X' ⊗ₒ Y') :=
  ⟨a.iso.tensor b.iso⟩

/-- The passive ribbon equation. -/
def Lines (f : Mor X Y) (f' : Mor X' Y') : Prop :=
  q.F.map f ≫ₐ b.iso.hom = a.iso.hom ≫ₐ f'

abbrev live := q.through'.iso a.iso

/-- Active ribbon equation. -/
def Sews (f : q.D.B.Arr X Y) (f' : q.D'.B.Arr X' Y') : Prop :=
  q.send f ≫ₐ b.live.hom = a.live.hom ≫ₐ f'

def forward (f : q.D.B.Arr X Y) :=
  a.live.inv ≫ₐ q.send f ≫ₐ b.live.hom

lemma sews_forward (f : q.D.B.Arr X Y) : a.Sews b f (a.forward b f) := by
  unfold forward Sews
  symm
  rw [← Mor.seq_assoc,a.live.hom_inv,Mor.aid_seq]


lemma lines_id : a.Lines a (aid X) (aid X') := by simp [Lines]

lemma straight_lines (f : Mor X Y) :
    (q.straight X).Lines (q.straight Y) f (q.F.map f) := by simp [straight, Lines]

lemma straight_sews (f : q.D.B.Arr X Y) :
    (q.straight X).Sews (q.straight Y) f (q.send f) := by simp [straight, Sews, live]

namespace Lines
variable {a b c}
variable {f : Mor X Y} {f' : Mor X' Y'}
variable {g : Mor Y Z} {g' : Mor Y' Z'}

lemma seq (h : a.Lines b f f') (k : b.Lines c g g') :
    a.Lines c (f ≫ₐ g) (f' ≫ₐ g') := by
  unfold Lines
  rw [AF.map_seq, Mor.seq_assoc,k,← Mor.seq_assoc,h,Mor.seq_assoc]

lemma active (h : a.Lines b f f') :
    a.Sews b (q.through.map f) (q.through'.map f') := by
  change q.send _ ≫ₐ q.through'.map _ = q.through'.map _ ≫ₐ _
  rw [q.send_map,← AF.map_seq,h,AF.map_seq]

lemma weave (h : a.Lines b f f') {W W'} {d : q.Ribbon W W'} {g g'}
    (k : c.Lines d g g') :
    (a.weave c).Lines (b.weave d) (f ⊗ₐ g) (f' ⊗ₐ g') := by
  unfold Lines Ribbon.weave
  rw [q.F_tensor]
  change (_ ⊗ₐ _) ≫ₐ (_ ⊗ₐ _) = (_ ⊗ₐ _) ≫ₐ (_ ⊗ₐ _)
  rw [← tMap_seq,h,k,tMap_seq]

end Lines


lemma sews_id : a.Sews a (aid _) (aid _) := by
  simp [Sews, q.send_aid]

lemma sews_zero : a.Sews b 0 0 := by
  simp [Sews, q.send_zero]

namespace Sews
variable {a b c}
variable {f g : q.D.B.Arr X Y} {f' g' : q.D'.B.Arr X' Y'}

lemma seq {g g'} (h : a.Sews b f f') (k : b.Sews c g g') :
    a.Sews c (f ≫ₐ g) (f' ≫ₐ g') := by
  unfold Sews
  rw [q.send_seq, Mor.seq_assoc,k,← Mor.seq_assoc,h,Mor.seq_assoc]

lemma add (h : a.Sews b f f') (k : a.Sews b g g') : a.Sews b (f+g) (f'+g') := by
  unfold Sews
  rw [q.send_add,Mor.add_seq,Mor.seq_add,h,k]

lemma sub (h : a.Sews b f f') (k : a.Sews b g g') : a.Sews b (f-g) (f'-g') := by
  have h' : a.Sews b ((f-g)+g) ((f'-g')+g') := by simpa
  unfold Sews at h'
  rw [q.send_add,Mor.add_seq,Mor.seq_add,k] at h'
  exact add_right_cancel h'

lemma eq (h : a.Sews b f f') : f' = a.forward b f := by
  unfold forward
  rw [h,← Mor.seq_assoc,a.live.inv_hom,Mor.aid_seq]


lemma sum {ι : Type*} (s : Finset ι) {f : ι → q.D.B.Arr X Y} {g : ι → q.D'.B.Arr X' Y'}
    (h : ∀ i, a.Sews b (f i) (g i)) :
    a.Sews b (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact a.sews_zero b
  | insert i s e ih =>
    rw [Finset.sum_insert e, Finset.sum_insert e]
    exact (h i).add ih

end Sews

lemma Lines.wl (a : q.Ribbon X X') {b c} {f : Mor Y Z} {g : Mor Y' Z'}
    (h : Lines (q := q) b c f g) :
    (a.weave b).Lines (a.weave c) (X ◁ₐ f) (X' ◁ₐ g) :=
  a.lines_id.weave h

lemma weave_straight (X Y : q.N) :
    (q.straight X).weave (q.straight Y) = q.straight (X ⊗ₒ Y) := by
  unfold weave straight
  congr 1
  apply IsoA.ext
  simp
  rfl

end Ribbon
end Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
