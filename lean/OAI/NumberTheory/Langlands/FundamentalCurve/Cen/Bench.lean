module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Rim

/-!
# Reserving a few seats

A bench occupies the complement of a finite set H of holes; it includes
the spectator room, so with no holes this is a scene. Filling appends
one factor at the right.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

open Ctx

variable {T U V : Room R} {I : Type} [LinearOrder I] [Fintype I]

abbrev Guest.pos (g : Guest s U) := g.port ()

structure Bench (s : Sample p G) (T : Room R) (H : Finset I) where
  U : Room R
  a : T.Emb U
  g (i : I) : i ∉ H → Guest s U
  sep (i hi) : a.Disjoint (g i hi).port
  dis {i j hi hj} : (g i hi).pos = (g j hj).pos → i = j
  spans (b : U.pos) : (∃ t, a t = b) ∨ ∃ i hi, (g i hi).pos = b

variable {H : Finset I} {i : I}

namespace Bench

def Sets (r : Bench s T H) (x : I → Slot s) : Prop :=
  ∀ i hi, (r.g i hi).x = x i

def all : Bench s T (Finset.univ : Finset I) :=
  { U := T
    a := .refl T
    g _ hi := (hi (Finset.mem_univ _)).elim
    sep := by simp
    dis := fun {_ _ hi} => (hi (Finset.mem_univ _)).elim
    spans := fun b => .inl ⟨b,rfl⟩ }

section
omit [Fintype I]

lemma away {j : I} (hj : j ∉ insert i H) : j ≠ i ∧ j ∉ H := by simpa using hj

variable (r : Bench s T (insert i H)) (x : Slot s)

def fill (hi : i ∉ H) : Bench s T H where
  U := r.U.pair x.room
  a := r.a.trans (.inl ..)
  g j hj := if h : j = i then rear r.U x else (r.g j (by simp [h,hj])).map (.inl ..)
  sep j hj := by
    by_cases e : j = i
    · rw [dite_eq_left e]; exact (Emb.disjoint_inl_inr _ _).trans_left _
    · rw [dite_eq_right e]; exact (r.sep _ _).trans _
  dis {j k hj hk} := by
    split <;> split
    · exact fun _ => by subst_vars; rfl
    · rintro h; cases h
    · rintro h; cases h
    · exact fun h => r.dis (Sum.inl.inj h)
  spans := by
    rintro (b|⟨⟩)
    · rcases r.spans b with ⟨t,ht⟩ | ⟨j,hj,he⟩
      · exact .inl ⟨t,congrArg Sum.inl ht⟩
      · obtain ⟨hne,hj'⟩ := away hj
        exact .inr ⟨j,hj', by rw [dite_eq_right hne]; exact congrArg Sum.inl he⟩
    · exact .inr ⟨i,hi,by rw [dite_eq_left rfl]; rfl⟩

variable (hi : i ∉ H)

lemma fill_same : (r.fill x hi).g i hi = rear r.U x := dite_eq_left rfl

lemma fill_old (j : I) (hj : j ∉ insert i H) :
    (r.fill x hi).g j (away hj).2 =
      (r.g j hj).map (.inl ..) := dite_eq_right (away hj).1

lemma fill_sets {y : I → Slot s} (hr : r.Sets y) (hx : x = y i) :
    (r.fill x hi).Sets y := by
  intro j hj
  by_cases e : j = i
  · subst j; rw [fill_same]; exact hx
  · rw [r.fill_old x hi j (by simp [e,hj])]
    exact hr j _

end

lemma make (T : Room R) (H : Finset I) (x : I → Slot s) :
    ∃ r : Bench s T H, r.Sets x := by
  have wf : WellFounded ((· > ·) : Finset I → Finset I → Prop) := wellFounded_gt
  induction H using wf.induction with
  | _ H ih =>
    by_cases e : H = Finset.univ
    · subst H; exact ⟨all, fun _ hi => (hi (Finset.mem_univ _)).elim⟩
    obtain ⟨i,hi⟩ : ∃ i, i ∉ H := by
      by_contra! h
      exact e (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨r,hr⟩ := ih _ (Finset.ssubset_insert hi)
    exact ⟨_,r.fill_sets _ hi hr rfl⟩


section
omit [LinearOrder I] [Fintype I]

lemma neutral (hn : T.Neutral) (r : Bench s T H) : r.U.Neutral := by
  intro b
  rcases r.spans b with ⟨t,rfl⟩ | ⟨i,hi,rfl⟩
  · rw [r.a.lab]; exact hn _
  · rw [Guest.pos, (r.g i hi).port.lab]; exact (r.g i hi).x.neutral _

abbrev lineup (r : Bench s T ∅) (i : I) := r.g i (by simp)

def scene (r : Bench s T ∅) {x : I → Slot s} (h : r.Sets x) : Scene T x where
  U := r.U
  a := r.a
  g := r.lineup
  staged := {
    sep i := r.sep i _
    dis h := by rintro ⟨⟩ ⟨⟩ e; exact h (r.dis e)
    spans b := (r.spans b).imp_right (by rintro ⟨i,_,hi⟩; exact ⟨i,hi⟩) }
  slots i := h i _

end
end Bench

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
