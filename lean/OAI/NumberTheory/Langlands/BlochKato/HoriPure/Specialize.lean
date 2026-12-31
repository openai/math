module

public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Link

/-!
# Specialize a finite expression

Choose a purely horizontal family giving a vertical specialization,
linked in every fresh room.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open Section Square ArithmeticIntersections.Packet

open scoped Pointwise

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  {S : Space} {B : Surface G} {F : Fam B.D} [Scene F] {A : Slots G ι S}
  {i : Bool} {q : Chart G ι} {r : Room A i q} {V : Viewer A F} {J : Set F}

variable {s : Set F} {t t' : F}

/-- Can specialize into s for any fresh q. Freshness is measured by
one local set for the whole process. -/
def CanSpecialize (V : Viewer A F) (i : Bool) (s : Set F) (t : F) : Prop :=
  ∃ z : Set Wire, Local z ∧ ∀ q : Chart G ι, Apart q z →
    ∃ y ∈ s, ∀ r : Room A i q, Apart r.P z → Linked V r t y

private theorem binary (op : F → F → F)
    (h : CanSpecialize V i s t) (h' : CanSpecialize V i s t')
    (mem : ∀ y y', y ∈ s → y' ∈ s → op y y' ∈ s)
    (link : ∀ {y y' q} {r : Room A i q}, y ∈ s → y' ∈ s →
      Linked V r t y → Linked V r t' y' → Linked V r (op t t') (op y y')) :
    CanSpecialize V i s (op t t') := by
  obtain ⟨z, l, c⟩ := h
  obtain ⟨z', l', c'⟩ := h'
  refine ⟨_, l.union l', fun q dq => ?_⟩
  obtain ⟨d, d'⟩ := (l.apart_union l').mp dq
  obtain ⟨y, hy, a⟩ := c q d
  obtain ⟨y', hy', a'⟩ := c' q d'
  refine ⟨_, mem y y' hy hy', fun r dp => ?_⟩
  obtain ⟨e, e'⟩ := (l.apart_union l').mp dp
  exact link hy hy' (a r e) (a' r e')

private theorem const (hs : Horizontal V i s) {u} (hu : Ivl.unit.Has u) :
    CanSpecialize V i s (constant V u) := by
  obtain ⟨z, l, su⟩ := u.supported
  exact ⟨z, l, fun _ dq => ⟨_, hs.mem_constant u, fun _ dp =>
    .const hu (dp.of_support l su) (dq.of_support l su)⟩⟩

theorem specialize_expr [Infinite ι] [T2Space G]
    (H : Straight V i J) (hs : Horizontal V i s) (le : s ⊆ J) (ht : Expr V t) :
    CanSpecialize V i s t := by
  induction ht with
  | ext u =>
    rw [← constant_place]
    exact const hs ⟨bot_le, Cut.place_le_place.mpr le_top⟩
  | slot j X =>
    have : j = i ∨ j = (!i) := by cases i <;> cases j <;> decide
    rcases this with e | e <;> subst j
    · exact ⟨_, .empty, fun _ _ => ⟨_, hs.slot X, fun _ _ => .hslot X⟩⟩
    · exact ⟨_, .empty, fun q _ => ⟨_, hs.mem_constant (A.slot q X), fun _ _ => .vslot X⟩⟩
  | inf _ _ a b =>
    exact binary (· ⊓ ·) a b (fun _ _ => hs.inf) (fun _ _ => Linked.inf)
  | sup _ _ a b =>
    exact binary (· ⊔ ·) a b (fun _ _ => hs.sup)
      (fun hy hy' h h' => .sup H h h' (le hy) (le hy'))

end OAI.NumberTheory.Langlands.BlochKato.HoriPure
