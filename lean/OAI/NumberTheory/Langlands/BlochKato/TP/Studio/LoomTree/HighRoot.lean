module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# A width-zero spectator kills a tree slot

For use here the actual statement is for an isolated spectator
whose inertia constraints apply in both directions. Use the
`Threshold` API and a huge mark at a tree root.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
open Fabric Twist

variable {R P S B : Type} [Ring R]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
    [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
    {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}
    {T : Finset ℕ} {K : Set (Twist P S)} {d : Twist P S}

theorem high (h : LoomTree a T K) (b : F.Bounds t a) (ok : t.OK)
    (flat : d.2 = 0)
    (width : ∀ i ∉ T, t.rug i ≤ t.w d i) {x} (hx : x ∈ T) {p : P} (hp : 0 ≤ p) :
    ∃ q, 0 ≤ q ∧ q ⊓ p = 0 ∧ (F.slot K (d + mark x q)).AtMost 0 := by
  obtain ⟨l, hl, rfl, used, pay⟩ := h.root hx
  obtain ⟨r, hr⟩ := b.threshold hl 0 (fun i => t.due 0 i - t.w d i)
  obtain ⟨q, hq, meet, eq⟩ := ok.fresh p ((t.due 0 x + r x - t.w d x) ⊔ 0) hp le_sup_right
  have rect : (d + mark x q).2 = 0 := by simp [flat]
  refine ⟨q, hq, meet, ?_⟩
  rw [show (0 : ℤ) = Finset.card (∅ : Finset ℕ) from rfl]
  apply hr.upper rect (σ := 0)
  · rw [rect]
    exact ⟨le_rfl, fun _ _ => ok.free⟩
  · rw [pay]
    intro i hi
    simp [Bed.w_add, (Finset.mem_erase.mp hi).1.symm]
  · rw [pay]
    intro i _ hi
    by_cases e : x = i
    · subst i
      rw [Bed.w_add, Bed.shift_mark, Finsupp.single_eq_same, eq]
      exact sub_le_iff_le_add'.mp le_sup_left
    have away : i ∉ T := fun k => hi (Finset.mem_erase.mpr ⟨Ne.symm e, k⟩)
    rw [hr.support _ (fun k => away (used k))]
    simpa [Bed.w_add, e] using width i away

theorem both_van (h : LoomTree a T K) (loom : F.Loom t a) (b : F.Bounds t a)
    (flat : d.2 = 0)
    (width : ∀ i ∉ T, t.rug i ≤ t.w d i)
    {y} (hy : y ∉ T) (dual : t.w d y ≤ -t.rug y) (i : ℤ) :
    (F.slot K d).Van i := by
  obtain ⟨x, hx⟩ := h.nonempty
  have pays {U} {e : Twist P S} (f : e.2 = 0) : t.Pays U e.2 0 := by
    rw [f]; exact ⟨le_rfl, fun _ _ => loom.ok.free⟩
  have lower {L Y} {e : Twist P S} (sp : Spindle a T Y L) (f : e.2 = 0)
      (cold : t.w e y ≤ -t.rug y) : (F.slot L e).AtLeast 1 := by
    obtain ⟨l, hl, rfl, used, _⟩ := sp
    have away : y ∉ l.used := fun k => hy (used k)
    simpa using b.beside_lower hl {y} (by simpa using away) (pays f) (by simpa using cold)
  rcases lt_trichotomy i 1 with neg|rfl|pos
  · exact lower (h.root hx) flat dual i neg
  · obtain ⟨q, hq, _, hot⟩ := h.high b loom.ok flat width hx (le_refl 0)
    rw [← add_sub_cancel_right d (mark x q)]
    apply ((h.monic_mark loom x hq).short _).van_left 1 _ (hot _ (by decide))
    refine lower (h.mark_at hx hq) (by simp [flat]) ?_ _ (by decide)
    simpa [Bed.w_add, show x ≠ y from by rintro rfl; contradiction] using dual
  · obtain ⟨l, hl, rfl, used, pay⟩ := h.root hx
    have eq : {x} ∪ l.pay = T := by simpa [pay] using Finset.insert_erase hx
    refine b.beside_upper hl {x} (eq.symm ▸ used) (pays flat) ?_ i (by simpa using pos)
    intro j n m
    rw [Bed.due_zero]
    apply width
    rw [← eq]
    exact fun k => (Finset.mem_union.mp k).elim n m

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
