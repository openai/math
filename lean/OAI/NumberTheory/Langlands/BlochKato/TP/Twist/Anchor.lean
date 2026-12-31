module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Actor.SliceActor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Rect
import Mathlib.Tactic.Linarith

/-!
# Anchor subgroups and defects

The anchor defect of a slice measures how far it is
from being contained in a given anchor subgroup.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}

open Grid

namespace Rect

variable (R : Rect g mass)
include R

lemma rank_piece (c) : (g.piece c).rank = mass * vol c :=
  (g.rank_piece _).trans (R.length _)

lemma piece_inf (c d) : g.piece (c ⊓ d) = g.piece c ⊓ g.piece d :=
  Slice.ext fun _ => by rw [mem_piece, R.inf]; rfl

end Rect

omit [Measured C] in
def wall (g : Grid C (Context A μ)) (a : A) : AddSubgroup g.Space where
  carrier := {x | ∃ p : Base μ, x ∈ g.piece (p.attach a)}
  zero_mem' := ⟨0, Slice.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p ⊔ q, Slice.add_mem _ ?_ ?_⟩
    · exact g.piece_mono (Base.attach_le le_sup_left le_rfl) hp
    · exact g.piece_mono (Base.attach_le le_sup_right le_rfl) hq
  neg_mem' := by rintro x ⟨p, hp⟩; exact ⟨p, Slice.neg_mem _ hp⟩

omit [Measured C] in
lemma exists_full (S : g.Slice) : ∃ p : Base μ, S ≤ g.piece p.full := by
  obtain ⟨c, h⟩ := S.exists_piece
  exact ⟨_, h.trans (g.piece_mono c.le_full)⟩

namespace Rect

variable (R : Rect g mass)
include R

lemma mem_attach {x : g.Space} {p : Base μ} {a : A} :
    x ∈ g.piece (p.attach a) ↔ x ∈ g.piece p.full ∧ x ∈ wall g a := by
  refine ⟨fun h => ⟨g.piece_mono (Base.attach_le le_rfl le_top) h, p, h⟩, ?_⟩
  rintro ⟨hp, q, hq⟩
  have hi : x ∈ g.piece (p.full ⊓ q.attach a) := by
    rw [R.piece_inf]
    exact ⟨hp, hq⟩
  exact g.piece_mono (show p.full ⊓ q.attach a ≤ p.attach a from
    ⟨⟨inf_le_left, inf_le_right⟩, inf_le_left⟩) hi

def cut (a : A) (S : g.Slice) : g.Slice :=
  ⟨{x | x ∈ S ∧ x ∈ wall g a}, by
    obtain ⟨p, h⟩ := exists_full S
    suffices {x | x ∈ S ∧ x ∈ wall g a} = ((S ⊓ g.piece (p.attach a) : g.Slice) : Set _) by
      rw [this]
      exact Slice.isSlice _
    ext
    simp only [Set.mem_ofPred, SetLike.mem_coe, Slice.mem_inf, R.mem_attach]
    exact and_congr_right fun hx => (and_iff_right (h hx)).symm⟩

def defect (a : A) (S : g.Slice) : ℝ := S.rank - (R.cut a S).rank

lemma mem_cut {x} {a} {S : g.Slice} :
    x ∈ R.cut a S ↔ x ∈ S ∧ x ∈ wall g a := .rfl

lemma cut_full (a) (p : Base μ) : R.cut a (g.piece p.full) = g.piece (p.attach a) :=
  Slice.ext fun _ => R.mem_attach.symm

lemma cut_le (a) (S : g.Slice) : R.cut a S ≤ S :=
  fun _ h => h.1

lemma cut_eq_inf (a) {S T : g.Slice} (h : S ≤ T) : R.cut a S = S ⊓ R.cut a T :=
  Slice.ext fun _ => and_congr_right fun hx => (and_iff_right (h hx)).symm

lemma cut_eq_inf_piece (a) {S : g.Slice} {p : Base μ} (h : S ≤ g.piece p.full) :
    R.cut a S = S ⊓ g.piece (p.attach a) := by rw [R.cut_eq_inf a h, R.cut_full]

lemma defect_full (a) (p : Base μ) :
    R.defect a (g.piece p.full) = mass * vol (p.full (A := A)) - mass * vol (p.attach a) := by
  rw [defect, R.cut_full, R.rank_piece, R.rank_piece]

lemma defect_le {S T : g.Slice} {a} (h : T ≤ R.cut a S) :
    R.defect a S ≤ S.rank - T.rank :=
  sub_le_sub_left (Slice.rank_mono h) _

lemma defect_nonneg (a) (S : g.Slice) : 0 ≤ R.defect a S :=
  sub_nonneg.mpr (Slice.rank_mono (R.cut_le a S))

lemma defect_mono (a) {S T : g.Slice} (h : S ≤ T) :
    R.defect a S ≤ R.defect a T := by
  rw [defect, defect, R.cut_eq_inf a h]

  linarith [Slice.modular S (R.cut a T), Slice.rank_mono (sup_le h (R.cut_le a T))]

lemma defect_image {a} (S : g.Slice) {x : g.Actor}
    (h : ∀ ⦃y⦄, y ∈ S → y ∈ wall g a → x y ∈ wall g a) :
    R.defect a (x.image S) ≤ R.defect a S := by
  refine (R.defect_le (T := x.image (R.cut a S)) ?_).trans
    (x.rank_image_sub (R.cut_le a S))
  exact Actor.image_le_iff.mpr fun _ hy => ⟨x.image_mem hy.1, h hy.1 hy.2⟩

lemma defect_image_cut {a} (S : g.Slice) {x : g.Actor}
    (hinj : ∀ ⦃y⦄, y ∈ S → x y = 0 → y = 0)
    (h : ∀ ⦃y⦄, y ∈ S → x y ∈ wall g a → y ∈ wall g a) :
    R.defect a (x.image (R.cut a S)) = R.defect a (x.image S) - R.defect a S := by
  have e : R.cut a (x.image (R.cut a S)) = R.cut a (x.image S) := by
    rw [R.cut_eq_inf a (x.image_mono (R.cut_le a S)), inf_eq_right]
    rintro _ ⟨⟨y, hy, rfl⟩, hb⟩
    exact x.image_mem ⟨hy, h hy hb⟩
  rw [defect, defect, defect, e, (x.rank_image_eq_iff S).mpr hinj,
    (x.rank_image_eq_iff (R.cut a S)).mpr (fun _ hy => hinj hy.1)]
  linarith

lemma defect_nonpos_iff {a} {S : g.Slice} : R.defect a S ≤ 0 ↔ S.sub ≤ wall g a := by
  rw [defect, sub_nonpos]
  constructor
  · intro h
    rw [← Slice.eq_of_rank_le (R.cut_le a S) h]
    exact fun _ hx => hx.2
  · exact fun h => Slice.rank_mono fun _ hx => ⟨hx, h hx⟩

/-- When defects add, the wall respects decomposition. -/
lemma cut_sup {S T : g.Slice} {a}
    (h : R.defect a S + R.defect a T ≤ R.defect a (S ⊔ T)) :
    R.cut a (S ⊔ T) = R.cut a S ⊔ R.cut a T := by
  refine (Slice.eq_of_rank_le (sup_le ?_ ?_) ?_).symm
  · exact fun _ hx => ⟨(show S ≤ S ⊔ T from le_sup_left) hx.1, hx.2⟩
  · exact fun _ hx => ⟨(show T ≤ S ⊔ T from le_sup_right) hx.1, hx.2⟩
  · unfold defect at h
    linarith [Slice.modular S T, Slice.modular (R.cut a S) (R.cut a T),
      Slice.rank_mono (inf_le_inf (R.cut_le a S) (R.cut_le a T))]

end Rect

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
