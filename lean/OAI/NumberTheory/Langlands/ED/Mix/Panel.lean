module

public import OAI.NumberTheory.Langlands.ED.Mix.TemplateShort
import OAI.NumberTheory.Langlands.ED.Splitting

/-!
# Grid of a joint diagram

Entrywise data. Projectors at splits: product of left and right at width
zero, extending to an endomorphism of the joint diagram.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Mor
open scoped Ac

variable {R : Arith} [Division] {d e : Type} [Fintype d] [Fintype e]

abbrev Split (A : Diagram d R.B) (B : Diagram e R.B) :=
  Splitting (tensorBi R.B) Set.univ Set.univ A B

set_option backward.isDefEq.respectTransparency.types false in
structure Panel (A : Diagram d R.B) (B : Diagram e R.B) where
  J : Diagram (d ⊕ e) R.B
  split : Split A B J
  p : Mor (A 0 ⊗ₒ B 0) (A 0 ⊗ₒ B 0)
  q : ∀ W, Mor (A W ⊗ₒ B 0) (A W ⊗ₒ B 0)
  E : ∀ W, Mor (J W) (J W)

namespace Panel

variable {A : Diagram d R.B} {B : Diagram e R.B} (F : Panel A B)

def atSplit (W V) : Mor (A W ⊗ₒ B V) (A W ⊗ₒ B V) :=
  F.split.inv W V ≫ₐ F.E _ ≫ₐ F.split.hom W V

structure Laws (s : Scalar R) : Prop where
  first : IsPencil s.target Set.univ A
  joint : IsPencil s.target Set.univ F.J
  left : F.p.Idem
  right : (F.q 0).Idem
  idem (W) : (F.E W).Idem
  lr : F.p ≫ₐ F.q 0 = F.atSplit 0 0
  rl : F.q 0 ≫ₐ F.p = F.atSplit 0 0
  move {V} (f : Division.Arrow 0 V) :
    A.map f ▷ₐ _ ≫ₐ F.q V = F.q 0 ≫ₐ A.map f ▷ₐ _
  natural : F.J.Natural F.J Set.univ F.E

def grid {L : Shape d e} (T : Pattern L) :
    Grid T.N (F.J L.cost) (A 0 ⊗ₒ B 0) (A (up L.left) ⊗ₒ B 0)
      (A (up L.left) ⊗ₒ B (up L.right)) where
  H := F.J L.middle
  inK b := F.J.map (L.enter b) ≫ₐ F.split.hom _ _
  src b := F.split.inv 0 0 ≫ₐ F.J.map (L.source b)
  tgt b := F.J.map (L.target b) ≫ₐ F.split.hom _ _
  f k j := A.map (T.f k j) ▷ₐ _
  g i k := _ ◁ₐ B.map (T.g i k)
  e := F.E _
  p := F.p
  q := F.q 0
  next := F.q _
  t := F.atSplit _ _

theorem hom_atSplit (W V) :
    F.split.hom W V ≫ₐ F.atSplit W V = F.E _ ≫ₐ F.split.hom W V := by
  rw [atSplit, ← Mor.seq_assoc, F.split.hom_inv trivial trivial, aid_seq]

theorem atSplit_inv (W V) :
    F.atSplit W V ≫ₐ F.split.inv W V = F.split.inv W V ≫ₐ F.E _ := by
  rw [atSplit, Mor.seq_assoc, Mor.seq_assoc, F.split.hom_inv trivial trivial, seq_aid]

theorem entry {W V} (f : Division.Arrow 0 W) (g : Division.Arrow 0 V) :
    A.map f ▷ₐ _ ≫ₐ _ ◁ₐ B.map g =
    F.split.inv 0 0 ≫ₐ F.J.map (Division.box f g) ≫ₐ F.split.hom W V := by
  rw [F.split.natural trivial trivial trivial trivial, ← Mor.seq_assoc,
    F.split.inv_hom trivial trivial, aid_seq]
  rw [← tMap_seq, aid_seq, seq_aid]
  rfl

namespace Laws

variable {F} {s : Scalar R} (h : F.Laws s)
include h

theorem idem_atSplit (W V) : (F.atSplit W V).Idem := by
  change F.atSplit W V ≫ₐ F.split.inv W V ≫ₐ F.E _ ≫ₐ _ = _
  rw [← Mor.seq_assoc, F.atSplit_inv, Mor.seq_assoc, ← Mor.seq_assoc (F.E _), (h.idem _).eq]
  rfl

variable {L : Shape d e} (T : Pattern L)

theorem factor (i j) :
    ∑ k, (F.grid T).f k j ≫ₐ (F.grid T).g i k =
      (F.grid T).src j ≫ₐ (F.grid T).tgt i := by
  have add : ∀ s : Finset T.N,
      ∑ k ∈ s, F.J.map (Division.box (T.f k j) (T.g i k)) =
      F.J.map (∑ k ∈ s, Division.box (T.f k j) (T.g i k)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h.joint.zero trivial trivial]
    | @insert k s hk ih => simp [hk, ih, h.joint.add trivial trivial]
  simp only [Panel.grid, F.entry, ← seq_sum, ← sum_seq]
  rw [add, T.factor, h.joint.comp trivial trivial trivial]
  simp

theorem grid [PencilExtension.{0}] (hs : s.target.Effective) (hp : s.target.PreservesTensor) :
    (F.grid T).Laws := by
  refine ⟨shape_short hs h.joint _ (F.split.iso trivial trivial),
    shape_hard hs h.joint _ (F.split.iso trivial trivial), h.factor T,
    ?_, h.left, h.right, h.idem_atSplit _ _, h.lr.trans h.rl.symm, fun _ _ => h.move _, ?_, ?_⟩
  · let D := A.post (tRight (B 0))
    have hd : IsPencil s.target Set.univ D := h.first.post hs (hp.right _)
    refine ⟨fun b => D.map (leftRowArrow L b), ?_, ?_⟩
    · simpa only [IsoA.refl_hom, seq_aid] using shape_hard hs hd
        (show (0 : Width d) + twice L.left = up L.left from rfl) (.refl _)
    · intro j b
      obtain ⟨k,hk⟩ := T.rows j b
      refine ⟨k,fun i => ?_⟩
      change D.map (T.f k i) = _
      rw [hk]; split
      · rfl
      · exact hd.zero trivial trivial
  · intro j
    simp only [Panel.grid, h.lr, Mor.seq_assoc]
    rw [F.hom_atSplit, ← Mor.seq_assoc, h.natural trivial trivial, Mor.seq_assoc]
  · intro i j
    simp only [Panel.grid, h.lr, Mor.seq_assoc]
    rw [F.hom_atSplit, ← Mor.seq_assoc (F.atSplit 0 0), F.atSplit_inv, Mor.seq_assoc]
    simp only [← Mor.seq_assoc, h.natural trivial trivial]

end Laws
end Panel
end OAI.NumberTheory.Langlands.ED.Mix
