module

public import OAI.NumberTheory.Langlands.External

/-! # Tuple orientations -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} {ι : Type}

section
variable [CommRing k] (X : ι → Space k)

def piCenter : pt k ⟶ pi (fun _ : ι => pt k) := pi.lift fun _ => 𝟙 _

lemma center_pb :
    IsPullback (𝟙 _) (toPt (pi X)) (pi.map fun i => toPt (X i)) piCenter :=
  have : IsIso (piCenter (ι := ι) (k := k)) := ⟨toPt _,rfl,rfl⟩
  .of_horiz_isIso ⟨rfl⟩

variable [BM (Space k)] [Biv (Space k)] [Good (pt k)]

lemma good_product (A B : Space k) [Good A] [Good B] : Good (A ×ₛ B) :=
  BRep.of_good A.toPt (prod.isPullback A B)

lemma good_family [Finite ι] [∀ i, Good (X i)] : Good (pi X) :=
  BRep.pi_map (fun _ => .of_good _) (center_pb X)

end

variable [CommRing k] [BM (Space k)] [Biv (Space k)] {X : ι → Space k}
namespace Op

def tuple [Finite ι] (a : ∀ i, Op (X i).toPt) : Op (toPt (pi X)) :=
  (family a).base (center_pb _)

lemma Strong.tuple [Fintype ι] {a : ∀ i, Op (X i).toPt} {d : ι → ℤ}
    (h : ∀ i, (a i).Strong (d i)) : (Op.tuple a).Strong (∑ i, d i) :=
  (Strong.family h).base _

end Op
end OAI.NumberTheory.Langlands.AG
