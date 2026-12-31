module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

/-!
# Two independent signed words in one drawer

Variant of `Lane.ammo_spec`, reserving room for a second word.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open Finset LatticeModifications.Supply

variable (l : Lane) (b j : ℕ) (F : Face)

private def fan (k : ℕ) : Tokens :=
  F.slots.biUnion fun s => (Ico k (k+l.n)).image (l.dust b j s)

private theorem fan_width (k : ℕ) (c) :
    (fan l b j F k).width c =
      if c ∈ l.shape ∧ c.1 ∈ F.slots then -(l.n : ℚ) else 0 := by
  unfold fan Tokens.width
  rw [sum_biUnion]
  · have aux (s) : ∑ t ∈ (Ico k (k+l.n)).image (l.dust b j s), t.width c =
        if c.1=s then (if c ∈ l.shape then -(l.n : ℚ) else 0) else 0 := by
      rw [sum_image (fun _ _ _ _ e => (Lane.dust_inj e).2)]
      by_cases h : c.1 = s
      · by_cases g : c ∈ l.shape <;> simp [Token.width, Lane.dust, Face.onSlots_singleton, h, g]
      · simp [Token.width, Lane.dust, h]
    simp_rw [aux]
    by_cases h : c.1 ∈ F.slots <;> simp [h]
  · intro s _ d _ ne
    exact disjoint_left.mpr fun _ a h => by
      obtain ⟨_,_,rfl⟩ := mem_image.mp a
      obtain ⟨_,_,e⟩ := mem_image.mp h
      exact ne (Lane.dust_inj e).1.symm

private theorem dust_mem {k : ℕ} {t} (ht : t ∈ fan l b j F k) :
    ∃ s ∈ F.slots, ∃ i, (k ≤ i ∧ i < k+l.n) ∧ l.dust b j s i = t := by
  simpa [fan] using ht

private theorem apart {k : ℕ} {x y} : Disjoint (l.bar b j x y) (fan l b j F k) :=
  disjoint_left.mpr fun _ a h => by
    obtain ⟨_,_,_,_,rfl⟩ := dust_mem _ _ _ _ h
    obtain ⟨_,e⟩ := Lane.bar_steps _ a
    cases e

private def tip (x : Col → ℚ) (k : ℕ) : Col → ℚ :=
  fun c => k + (x c - (fan l b j F k).width c)

/-- Signed draw in slot k through k + 2n - 1 (dust indices or mesh-steps × n!). -/
def draw (x : Col → ℚ) (k : ℕ) : Tokens :=
  l.bar b j (fun _ => k) (tip l b j F x k) ∪ fan l b j F k

variable {l b j F} {x : Col → ℚ} {k : ℕ}

private theorem tip_le (h : ∀ c, |x c| ≤ l.n) (c) :
    tip l b j F x k c ≤ ((k+2*l.n : ℕ) : ℚ) := by
  rw [tip, fan_width]; push_cast
  split <;> linarith [(abs_le.mp (h c)).2]

theorem draw_spec (f : F ⊆ l.shape) (s : F.supports x) (g : ∀ c, Aligned l.n (x c))
    (h : ∀ c, |x c| ≤ l.n) (z : k ≤ 2*l.n) :
    let S := draw l b j F x k
    S ⊆ l.cell b j ∧ S.Fits F ∧ S.Unmarked ∧ S.width = x := by
  let D := fan l b j F k
  let y := tip l b j F x k
  let o : Col → ℚ := fun _ => k
  have e : y-o = x-D.width := funext fun _ => add_sub_cancel_left _ _
  have xy : o ≤ y := by
    intro c
    simp only [y, tip, fan_width]
    refine le_add_of_nonneg_right (sub_nonneg.mpr ?_)
    split_ifs with q
    · exact (abs_le.mp (h c)).1
    · exact (s c (fun t => q ⟨f t,Face.slot_mem t⟩)).ge
  have sy : (l.shape.onSlots F.slots).supports (y-o) := by
    rw [e]
    apply (s.mono fun _ t => Face.mem_onSlots.mpr ⟨f t,Face.slot_mem t⟩).sub
    intro c t
    rw [Face.mem_onSlots] at t
    exact (fan_width _ _ _ _ _ c).trans (ite_eq_right t)
  have gy (c) : Aligned l.n (y c) :=
    (Aligned.natCast ..).add ((g c).sub (by
      rw [fan_width]
      split; exact (Aligned.natCast ..).neg; exact .zero _))
  have cap : k+2*l.n ≤ l.capacity b := by unfold Lane.capacity; omega
  have by_ (c) : y c ≤ l.capacity b := (tip_le h c).trans (Nat.cast_le.mpr cap)
  have dU : D.Unmarked := by
    intro _ t
    obtain ⟨_,_,_,_,rfl⟩ := dust_mem _ _ _ _ t
    simp [Lane.dust]
  have dF : D.Fits F := by
    refine ⟨?_,fun _ t _ _ e => (dU _ t _ _ e).elim⟩
    intro _ t
    obtain ⟨_,h,_,_,rfl⟩ := dust_mem _ _ _ _ t
    exact h
  refine ⟨union_subset (Lane.bar_subset by_) ?_,Tokens.Fits.union (Lane.bar_fits ?_) dF,
    forall_mem_union.mpr ⟨Lane.bar_steps.unmarked,dU⟩,?_⟩
  · intro _ t
    obtain ⟨_,hs,_,hi,rfl⟩ := dust_mem _ _ _ _ t
    exact Lane.mem_cell_iff.mpr (.inl (.inr ⟨_,Face.slots_mono f hs,_,by omega,rfl⟩))
  · intro c h
    exact (sub_eq_zero.mp (sy c fun a => h (Face.mem_onSlots.mp a).2)).symm
  · rw [draw, Tokens.width_union (apart ..), Lane.width_bar (fun _ => Nat.cast_nonneg _) xy
      (fun _ => .natCast ..) gy (sy.mono (Face.onSlots_subset _ _)), e]
    exact sub_add_cancel ..

theorem draw_disjoint {y : Col → ℚ} (h : ∀ c, |x c| ≤ l.n) :
    Disjoint (draw l b j F x 0) (draw l b j F y (2*l.n)) := by
  simp only [draw, disjoint_union_left, disjoint_union_right]
  refine ⟨⟨Lane.bar_disjoint ?_,(apart ..).symm⟩,apart ..,disjoint_left.mpr ?_⟩
  · intro c; simpa using tip_le (b:=b) (j:=j) (F:=F) (k:=0) h c
  · intro _ a c
    obtain ⟨_,_,_,hi,rfl⟩ := dust_mem _ _ _ _ a
    obtain ⟨_,_,_,lo,e⟩ := dust_mem _ _ _ _ c
    have := (Lane.dust_inj e).2
    omega

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
