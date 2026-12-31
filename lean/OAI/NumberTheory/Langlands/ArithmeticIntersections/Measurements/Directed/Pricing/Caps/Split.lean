module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Caps.Bridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Batch
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Splitting a process into two stages

Given a run, put a horizontal cut at time r. After rewiring to
move earlier ports together at the front, the run is triangular.
Rewires themselves act there by parallel isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open scoped Ac IsoA

namespace Caps

variable {C : Ac.{0}} [Tensor C]

structure Cut (X : C) where
  early : Ports C
  late : Ports C
  iso : IsoA X (early.obj ⊗ₒ late.obj)

namespace Cut

variable {X Y Z X' Y' : C}

abbrev one : Cut (tUnit C) :=
  ⟨.one,.one,(tLUnit _).symm⟩

abbrev pair (x : Cut X) (y : Cut Y) : Cut (X ⊗ₒ Y) :=
  ⟨x.early ⊗ₚ y.early,x.late ⊗ₚ y.late,
   x.iso ⊗ᵢₐ y.iso ≫ᵢₐ tInterchange ..⟩

abbrev sort (x : Cut X) (y : Cut Y) (f : Mor X Y) :=
  x.iso.inv ≫ₐ f ≫ₐ y.iso.hom

variable {x : Cut X} {y : Cut Y} {z : Cut Z} {x' : Cut X'} {y' : Cut Y'}

lemma sort_seq (f : Mor X Y) (g : Mor Y Z) (y : Cut Y) :
    x.sort z (f ≫ₐ g) = x.sort y f ≫ₐ y.sort z g := by simp [sort, Mor.seq_assoc]

lemma sort_tensor (f : Mor X Y) (g : Mor X' Y') :
    (x.pair x').sort (y.pair y') (f ⊗ₐ g) =
      (tInterchange ..).inv ≫ₐ x.sort y f ⊗ₐ x'.sort y' g ≫ₐ (tInterchange ..).hom := by
  simp only [sort,pair,IsoA.trans_inv,IsoA.trans_hom,IsoA.tensor_inv,IsoA.tensor_hom,
    tMap_seq,Mor.seq_assoc]

private def Both (x : Cut X) (y : Cut Y) (e : IsoA X Y) :=
  Triangular (x.sort y e.hom) ∧ Triangular (y.sort x e.inv)

private lemma both {e : IsoA X Y}
    (a : IsoA x.early.obj y.early.obj) (b : IsoA x.late.obj y.late.obj)
    (h : e.hom ≫ₐ y.iso.hom = x.iso.hom ≫ₐ a.hom ⊗ₐ b.hom) : Both x y e := by
  have u : e ≫ᵢₐ y.iso = x.iso ≫ᵢₐ a ⊗ᵢₐ b := IsoA.ext h
  have g : y.iso.inv ≫ₐ e.inv = a.inv ⊗ₐ b.inv ≫ₐ x.iso.inv := congrArg IsoA.inv u
  rw [Both,sort,h,IsoA.inv_hom_seq,sort,← Mor.seq_assoc,g,Mor.seq_assoc,
    IsoA.inv_hom,Mor.seq_aid]
  exact ⟨.pure ..,.pure ..⟩

local macro "diagram" : tactic =>
  `(tactic| (dsimp only [pair,one,tInterchange,Ports.obj,Ports.pair]; strings))

private lemma assoc (x : Cut X) (y : Cut Y) (z : Cut Z) :
    Both ((x.pair y).pair z) (x.pair (y.pair z)) (tAssoc ..) :=
  both (tAssoc ..) (tAssoc ..) (by diagram)

private lemma braid (x : Cut X) (y : Cut Y) :
    Both (x.pair y) (y.pair x) (tBraid ..) :=
  both (tBraid ..) (tBraid ..) (by diagram)

private lemma lunit (x : Cut X) :
    Both (one.pair x) x (tLUnit _) :=
  both (tLUnit _) (tLUnit _) (by diagram)

private lemma runit (x : Cut X) :
    Both (x.pair one) x (tRUnit _) :=
  both (tRUnit _) (tRUnit _) (by diagram)

lemma tri_seq {f : Mor X Y} {g : Mor Y Z}
    (a : Triangular (x.sort y f)) (b : Triangular (y.sort z g)) :
    Triangular (x.sort z (f ≫ₐ g)) := by rw [sort_seq f g y]; exact a.seq b

lemma tri_tensor {f : Mor X Y} {g : Mor X' Y'}
    (a : Triangular (x.sort y f)) (b : Triangular (x'.sort y' g)) :
    Triangular ((x.pair x').sort (y.pair y') (f ⊗ₐ g)) := by rw [sort_tensor]; exact a.tensor b

private lemma refl (x : Cut X) :
    Both x x (.refl _) :=
  both (.refl _) (.refl _) (by simp)

end Cut

namespace Cut

abbrev front (P : Ports C) : Cut P.obj :=
  ⟨P,.one,(tRUnit _).symm⟩

abbrev back (P : Ports C) : Cut P.obj :=
  ⟨.one,P,(tLUnit _).symm⟩

structure Right (r : ℝ) (P : Ports C) (x : Cut P.obj) : Prop where
  rewire : Rewire P (x.early ⊗ₚ x.late) x.iso
  early (i) : x.early.time i < r
  late (i) : r ≤ x.late.time i
  front (h : ∀ i, P.time i < r) : Nonempty (IsoA x.late.obj (tUnit C))
  back (h : ∀ i, r ≤ P.time i) : Nonempty (IsoA x.early.obj (tUnit C))

namespace Right

lemma one (r) : Right r (.one : Ports C) .one where
  rewire := .symm (.lunit _)
  early i := i.elim
  late i := i.elim
  front _ := ⟨.refl _⟩
  back _ := ⟨.refl _⟩

lemma leaf (r) (X : C) (s c) :
    Right r (.leaf X s c) (if s < r then .front (.leaf X s c) else .back (.leaf X s c)) := by
  split
  · next h =>
      exact ⟨.symm (.runit _),fun _ => h,fun i => Empty.elim i,
        fun _ => ⟨.refl _⟩,fun g => (h.not_ge (g ())).elim⟩
  · next h =>
      exact ⟨.symm (.lunit _),fun i => Empty.elim i,fun _ => not_lt.mp h,
        fun g => (h (g ())).elim,fun _ => ⟨.refl _⟩⟩

lemma pair {r} {P Q : Ports C} {x y} (a : Right r P x) (b : Right r Q y) :
    Right r (P ⊗ₚ Q) (x.pair y) where
  rewire := (a.rewire.tensor b.rewire).trans (.inter ..)
  early := by rintro (i|i); exact a.early i; exact b.early i
  late := by rintro (i|i); exact a.late i; exact b.late i
  front h := by
    obtain ⟨e⟩ := a.front fun i => h (.inl i)
    obtain ⟨f⟩ := b.front fun i => h (.inr i)
    exact ⟨e ⊗ᵢₐ f ≫ᵢₐ tLUnit _⟩
  back h := by
    obtain ⟨e⟩ := a.back fun i => h (.inl i)
    obtain ⟨f⟩ := b.back fun i => h (.inr i)
    exact ⟨e ⊗ᵢₐ f ≫ᵢₐ tLUnit _⟩

end Right
end Cut

def splitAt (r : ℝ) (P : Ports C) : Cut P.obj :=
  Shape.rec (motive := fun s => ∀ w t c, Cut (Ports.mk s w t c).obj)
    (fun _ _ _ => .one)
    (fun w t c =>
      let Q := Ports.leaf (w ()) (t ()) (c ())
      if t () < r then .front Q else .back Q)
    (fun _ _ a b w t c =>
      (a (w ∘ Sum.inl) (t ∘ Sum.inl) (c ∘ Sum.inl)).pair
        (b (w ∘ Sum.inr) (t ∘ Sum.inr) (c ∘ Sum.inr)))
    P.shape P.wire P.time P.color

variable (r : ℝ) {P Q : Ports C}

lemma split_right (P : Ports C) : Cut.Right r P (splitAt r P) := by
  induction P using Ports.induction with
  | one => exact .one _
  | leaf => exact Cut.Right.leaf ..
  | pair _ _ a b => exact a.pair b

private lemma split_rewire {e} (h : Rewire P Q e) :
    Cut.Both (splitAt r P) (splitAt r Q) e := by
  induction h with
  | refl => exact Cut.refl _
  | symm _ a => exact ⟨a.2,a.1⟩
  | trans _ _ a b => exact ⟨Cut.tri_seq a.1 b.1,Cut.tri_seq b.2 a.2⟩
  | tensor _ _ a b => exact ⟨Cut.tri_tensor a.1 b.1,Cut.tri_tensor a.2 b.2⟩
  | assoc P Q S => exact Cut.assoc (splitAt r P) (splitAt r Q) (splitAt r S)
  | braid P Q => exact Cut.braid (splitAt r P) (splitAt r Q)
  | lunit => exact Cut.lunit _
  | runit => exact Cut.runit _

lemma split_triangular {f} (h : Runs P Q f) :
    Triangular ((splitAt r P).sort (splitAt r Q) f) := by
  induction h with
  | zero =>
    rw [Cut.sort,Mor.zero_seq,Mor.seq_zero]
    exact .zero
  | add _ _ a b =>
    rw [Cut.sort,Mor.add_seq,Mor.seq_add]
    exact a.add b
  | seq _ _ a b => exact Cut.tri_seq a b
  | tensor _ _ a b => exact Cut.tri_tensor a b
  | rewire h => exact (split_rewire r h).1
  | @forward P Q _ h =>
    by_cases u : ∀ i, P.time i < r
    · obtain ⟨e⟩ := (split_right r P).front u
      exact .early e
    · obtain ⟨i,g⟩ := not_forall.mp u
      obtain ⟨e⟩ := (split_right r Q).back fun j => (not_lt.mp g).trans (h i j)
      exact .late e

end Caps

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
