module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MoveBounds

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist

open P2 SharedCat CategoryTheory

/-! ## Forest bounds with leg offsets

Margins may depend on the leg offset. The moves are throughout in the
_ordinary_ twist directions (even for leg marks).

See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MoveBounds` for ordinary inertia and the general
move mechanism. Here we combine it with margins from ordinary slices.
-/

variable {I P S L C : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [AddCommGroup L] [PartialOrder L]

/-- A forest of cuts with specified marks and edges. -/
abbrev Forest (b : Bool) (E : Cut S → Prop) (ps : List (Cut (LegTwist I P S L))) :=
  P2.Forest (Mark b) (Edge E) ps

abbrev Rooted (b : Bool) (E : Cut S → Prop) (ps : List (Cut (LegTwist I P S L))) (vs : List I) :=
  P2.Rooted (Mark b) (Edge E) ps vs

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid L]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable [Apart S] [Nulls S]
variable [Category* C] [Abelian C]

structure Flex (R : ChDiagram (LegTwist I P S L) C)
    (b : Bool) (E : Cut S → Prop) (lo hi : (I → L) → I → W) : Prop where
  slice (l : I → L) :
    Inertia (lo l) (hi l) ((slice l).functor ⋙ R)
  allows : Allows rectangle R (Mark b) (Edge E)


variable {R : ChDiagram (LegTwist I P S L) C}
variable {b : Bool} {E : Cut S → Prop} {lo hi : (I → L) → I → W}

namespace Flex

variable (h : Flex R b E lo hi)
include h

theorem lower {D : LegTwist I P S L} {U : Set I}
    (hw : (-D.twist).BigOn U (lo D.leg)) :
    (R.obj D).IsGE U.ncard :=
  (h.slice _).lower hw

theorem upper {D : LegTwist I P S L} {U : Set I}
    (hw : D.twist.BigOn U (hi D.leg)) :
    (R.obj D).IsLE (Nat.card I - (U.ncard : ℤ)) :=
  (h.slice _).upper hw

variable [Finite I] [IsOrderedAddMonoid W]
variable {D : LegTwist I P S L} {U : Set I} {ps : List (Cut (LegTwist I P S L))}
variable {δ : I → W}

theorem lower_move (m : Move rectangle R ps δ)
    (hw : Corners ps D (fun x => x.twist.seam.Fits U (δ - x.twist.width - lo x.leg))) :
    ((KSlot R ps).obj D).IsGE (U.ncard - (ps.length : ℤ)) := by
  apply m.lower
  intro p hp
  apply KSlot.lowerCorners
  intro qs hq
  rw [sub_right_comm]
  apply h.lower
  set x := D - _
  unfold Twist.BigOn
  rw [twist_sub, twist_rectangle, neg_sub,
    Twist.seam_sub, Twist.seam_rectangle, zero_sub,
    Twist.width_sub, leg_sub, leg_rectangle, sub_zero]
  exact (hw qs hq).neg.mono (fun i _ => by simp [x,hp])


theorem upper_move (m : Move rectangle R ps δ)
    (hw : Corners ps D (fun x => x.twist.seam.Fits U (x.twist.width + δ - hi x.leg))) :
    ((KSlot R ps).obj D).IsLE (Nat.card I - (U.ncard : ℤ)) := by
  apply m.upper
  intro p hp
  apply KSlot.upperCorners
  intro qs hq
  rw [add_sub_right_comm]
  apply h.upper
  set x := D - _
  unfold Twist.BigOn
  rw [twist_add, twist_rectangle,
    Twist.seam_add, Twist.seam_rectangle, add_zero,
    Twist.width_add, leg_add, leg_rectangle, add_zero]
  exact (hw qs hq).mono (fun i _ => by simp [x,hp])

variable [SeamSite S] [Apart P]

theorem eventual : EventualInertia rectangle R where
  lower D := by
    obtain ⟨δ,H⟩ := (h.slice D.leg).eventual.lower D.twist
    refine ⟨δ, fun p U hp => ?_⟩
    have e : D - rectangle p = LegTwist.slice D.leg (D.twist - Twist.rectangle p) :=
      LegTwist.ext rfl (sub_zero _)
    rw [e]; exact H p U hp
  upper D := by
    obtain ⟨δ,H⟩ := (h.slice D.leg).eventual.upper D.twist
    refine ⟨δ, fun p U hp => ?_⟩
    have e : D + rectangle p = LegTwist.slice D.leg (D.twist + Twist.rectangle p) :=
      LegTwist.ext rfl (add_zero _)
    rw [e]; exact H p U hp

variable [IsDirectedOrder W]

theorem clean (f : Forest b E ps) : Clean R ps := h.eventual.forest_clean h.allows f
theorem slotNonneg (f : Forest b E ps) : SlotNonneg R ps :=
  h.eventual.forest_nonneg h.allows f


theorem forest_le (f : Forest b E ps) (D) :
    ((KSlot R ps).obj D).IsLE (Nat.card I - (ps.length : ℤ)) :=
  h.eventual.forest_le h.allows f D

end Flex

/-- Leg pins can be used against abundant large ordinary pole pins. -/
def Adjustable (R : ChDiagram (LegTwist I P S L) C) : Prop :=
  ∀ (i : I) (l : Cut L) (d : W), ∃ p : Cut P, d ≤ mass p.val ∧
    SlotAcyclic R [legCut i l, pinCut i p]

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid L] [Apart S] [Nulls S] in
theorem poleCut_eq_pinCut (i : I) (p : Cut P) :
    poleCut rectangle i p = pinCut (S := S) (L := L) i p := rfl

/-- Upgrade inclusion of marks. -/
theorem Flex.upgrade [IsOrderedAddMonoid W]
    (h : Flex R false E lo hi) (a : Adjustable R) : Flex R true E lo hi :=
  ⟨h.slice, {
    edge := h.allows.edge
    mark {i p} m d := by
      cases m with
      | pin p => exact h.allows.mark (.pin _) d
      | leg p _ =>
        obtain ⟨q,hq,h0⟩ := a i p d
        exact ⟨unitVec i (mass q.val),
          Move.mark_of_mem List.mem_cons_self h0,
          by rwa [unitVec_same],
          unitVec_nonneg _ (map_nonneg _ q.property)⟩
  }⟩


theorem Flex.downgrade {b' : Bool} {E' : Cut S → Prop}
    (h : Flex R b E lo hi) (hb : b' ≤ b) (hE : E' ≤ E) : Flex R b' E' lo hi :=
  ⟨h.slice,{
    edge hne m := h.allows.edge hne (m.mono hE)
    mark m := h.allows.mark (m.mono hb)
  }⟩

variable [Apart P]

/-- Ordinary frames on slices. -/
def SliceFrame (R : ChDiagram (LegTwist I P S L) C)
    (lo hi : (I → L) → I → W) (G : Rules (Twist I P S)) : Prop :=
  ∀ l, IsFrame (lo l) (hi l) G ((slice l).functor ⋙ R)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist
