module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide
import Mathlib.Tactic.Abel


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat

variable {I P S : Type*}
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [SeamSite S]

theorem SeamSite.separated_cancel (x : S) :
    ∃ s t : Cut S, Separated s.val t.val ∧
      x + s.val ∈ nulls S ∧ x + t.val ∈ nulls S := by
  obtain ⟨p, h⟩ := SeamSite.switch x
  refine ⟨⟨_, h.minus_nonneg false⟩, ⟨_, h.minus_nonneg true⟩, ?_, ?_, ?_⟩
  · exact h.separated.mono (h.minus_le_part _) (h.minus_le_part _)
  · rw [add_comm]; exact h.minus_packet _
  · rw [add_comm]; exact h.minus_packet _

/-- New packet is the same, opposite, or zero. -/
@[expose] def WeakPacket (x y : S) : Prop :=
  y - x ∈ nulls S ∨ y + x ∈ nulls S ∨ y ∈ nulls S

namespace WeakPacket

theorem same {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [Apart S] [Nulls S] [SeamSite S] {x y : S}
    (h : y - x ∈ nulls S) : WeakPacket x y := .inl h

theorem neg {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [Apart S] [Nulls S] [SeamSite S] {x y : S}
    (h : y + x ∈ nulls S) : WeakPacket x y := .inr (.inl h)

theorem null {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [Apart S] [Nulls S] [SeamSite S] {x y : S}
    (h : y ∈ nulls S) : WeakPacket x y := .inr (.inr h)

theorem refl (x : S) : WeakPacket x x := same (by simp)

theorem rev {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [Apart S] [Nulls S] [SeamSite S] {x y : S}
    (h : WeakPacket x y) : WeakPacket (rev x) (rev y) := by
  simpa [WeakPacket, ← map_add, ← map_sub]

theorem default_null {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [Apart S] [Nulls S] [SeamSite S] {x y : S}
    (h : WeakPacket x y) (h0 : x ∈ nulls S) : y ∈ nulls S := by
  rcases h with h|h|h
  · simpa using (nulls S).add_mem h h0
  · simpa using (nulls S).sub_mem h h0
  · exact h
end WeakPacket

namespace Twist
variable [AddCommGroup P] {D E : Twist I P S} {i j : I} {s t : S}

variable [PartialOrder P]

theorem weakPacket_add_pair (hp : WeakPacket (D.seam i j) (D.seam i j + s))
    (a b : I) : WeakPacket (D.seam a b) ((D + pair i j s).seam a b) := by
  classical
  simp only [seam_add, seam_pair, SeamTuple.add_apply, SeamTuple.pair_apply]
  split
  · rw [add_zero]; exact .refl _
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; exact hp
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; simpa using hp.rev
  · rw [add_zero]; exact .refl _

variable {W : Type*} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
  [Mass P W] [Mass S W] {U : Set I} {m : I → W}

theorem BigOn.of_weak_packet (h : D.BigOn U m)
    (hp : ∀ i ∈ U, ∀ j ∈ U, WeakPacket (D.seam i j) (E.seam i j))
    (hw : ∀ i ∈ U, D.width i ≤ E.width i) : E.BigOn U m := by
  obtain ⟨c, hc, hb⟩ := h
  refine SeamTuple.Fits.of_bounds hc.finite ?_ (fun i hi => (hb i hi).trans
    (sub_le_sub (hw i hi) le_rfl))
  intro i hi j hj
  have hh := hc.applies i hi j hj
  rcases hp i hi j hj with h|h|h
  · exact ⟨_, _, hh.congr h, le_rfl, le_rfl⟩
  · exact ⟨_, _, hh.neg.congr (by simpa using h), le_rfl, le_rfl⟩
  · exact ⟨_, _, Allowance.of_null h, hh.nonneg_left, hh.nonneg_right⟩

variable [Finite I]

theorem BigOn.add_pair_of_weak_packet (h : D.BigOn U m) (hs : 0 ≤ s)
    (hp : WeakPacket (D.seam i j) (D.seam i j + s)) :
    (D + pair i j s).BigOn U m := by
  refine h.of_weak_packet (fun _ _ _ _ => weakPacket_add_pair hp _ _) ?_
  rw [width_add]
  exact fun _ _ => le_add_of_nonneg_right (width_nonneg (pair_nonneg _ _ hs) _)

theorem WideWith.add_pair_cancel (h : D.WideWith m) (hs : 0 ≤ s)
    (hp : D.seam i j + s ∈ nulls S) :
    (D + pair i j s).WideWith m :=
  h.big.add_pair_of_weak_packet hs (.null hp)

theorem WideWith.add_pair_cancel₂ (h : D.WideWith m) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : D.seam i j + s ∈ nulls S) (hq : D.seam i j + t ∈ nulls S) :
    (D + pair i j s + pair i j t).WideWith m := by
  rw [add_assoc, ← pair_add]
  refine h.big.add_pair_of_weak_packet (add_nonneg hs ht) (.neg ?_)
  rw [show D.seam i j + (s+t) + D.seam i j = (D.seam i j + s)+(D.seam i j + t) by abel]
  exact (nulls S).add_mem hp hq

theorem Wide.add_pair_cancel (h : D.Wide) (hs : 0 ≤ s)
    (hp : D.seam i j + s ∈ nulls S) :
    (D + pair i j s).Wide :=
  h.wideWith.add_pair_cancel hs hp

@[elab_as_elim]
theorem WideWith.cancel_induction {motive : ∀ D : Twist I P S, D.WideWith m → Prop}
    (D : Twist I P S) (hD : D.WideWith m)
    (null : ∀ D hD, (D : Twist I P S).Null → motive D hD)
    (step : ∀ (D : Twist I P S) hD (i j : I), i ≠ j → D.seam i j ∉ nulls S →
      ∀ s t : Cut S, Separated s.val t.val →
        D.seam i j + s.val ∈ nulls S → D.seam i j + t.val ∈ nulls S →
        ∀ hs ht, (D + pair i j s.val + pair i j t.val).WideWith m →
          motive (D + pair i j s.val) hs →
          motive (D + pair i j t.val) ht →
          motive D hD) :
    motive D hD := by
  suffices h : ∀ K : Set (I × I), K.Finite → ∀ E hE,
      (∀ a b, (a, b) ∉ K → (E : Twist I P S).seam a b ∈ nulls S) → motive E hE from
    h Set.univ (Set.toFinite _) D hD (fun _ _ hn => (hn trivial).elim)
  intro K hK
  induction K, hK using Set.Finite.induction_on with
  | empty => exact fun E hE h => null E hE (fun i j => h i j (Set.notMem_empty _))
  | @insert ij K _ _ ih =>
    obtain ⟨i, j⟩ := ij
    intro E hE h
    by_cases hn : E.seam i j ∈ nulls S
    · refine ih E hE (fun a b hab => ?_)
      by_cases he : (a, b) = (i, j)
      · cases he; exact hn
      · exact h a b (by simp only [Set.mem_insert_iff, he, hab, or_self, not_false_eq_true])
    have hij : i ≠ j := by rintro rfl; simp at hn
    have ih' (s : Cut S) (hs : E.seam i j + s.val ∈ nulls S) :
        motive (E + pair i j s.val) (hE.add_pair_cancel s.2 hs) := by
      refine ih _ _ (fun a b hab => ?_)
      by_cases he : (a, b) = (i, j)
      · cases he; simpa [hij]
      · exact (weakPacket_add_pair (.null hs) a b).default_null
          (h a b (by simp only [Set.mem_insert_iff, he, hab, or_self, not_false_eq_true]))
    obtain ⟨s, t, sep, hs, ht⟩ := SeamSite.separated_cancel (E.seam i j)
    exact step E hE i j hij hn s t sep hs ht _ _ (hE.add_pair_cancel₂ s.2 t.2 hs ht)
      (ih' s hs) (ih' t ht)

@[elab_as_elim]
theorem Wide.cancel_induction {motive : ∀ D : Twist I P S, D.Wide → Prop}
    (D : Twist I P S) (hD : D.Wide)
    (null : ∀ D hD, (D : Twist I P S).Null → motive D hD)
    (step : ∀ (D : Twist I P S) hD (i j : I), i ≠ j → D.seam i j ∉ nulls S →
      ∀ s t : Cut S, Separated s.val t.val →
        D.seam i j + s.val ∈ nulls S → D.seam i j + t.val ∈ nulls S →
        ∀ hs ht, (D + pair i j s.val + pair i j t.val).Wide →
          motive (D + pair i j s.val) hs →
          motive (D + pair i j t.val) ht →
          motive D hD) :
    motive D hD :=
  WideWith.cancel_induction (motive := fun D h => motive D h) D hD null step

variable [IsOrderedAddMonoid P]

theorem WideWith.exists_null_ge (h : D.WideWith m) :
    ∃ E, D ≤ E ∧ E.WideWith m ∧ E.Null := by
  induction D, h using WideWith.cancel_induction with
  | null D h hn => exact ⟨D, le_rfl, h, hn⟩
  | step D h i j _ _ s t _ _ _ _ _ _ ih _ =>
    obtain ⟨E, hle, he⟩ := ih
    exact ⟨E, (le_add_of_nonneg_right (pair_nonneg _ _ s.2)).trans hle, he⟩

theorem Wide.exists_null_ge (h : D.Wide) :
    ∃ E, D ≤ E ∧ E.Wide ∧ E.Null :=
  h.wideWith.exists_null_ge

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
