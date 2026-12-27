module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Echo.Defs
public import Mathlib.Order.Extension.Linear

/-!
Order and resize calculus for tuples of stamps.
-/

@[expose] public noncomputable section

/-!
One order for all filtrations.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

variable {Y : Yard} {z w : Tile Y}

/-- The final order extends this: strict advancement of layer is also
allowed between incomparable stamps. -/
def Before (z w : Tile Y) : Prop :=
  ∀ i, z i ≤ w i ∨ (z i).lev < (w i).lev

instance : IsPartialOrder (Tile Y) Before where
  refl _ _ := .inl le_rfl
  trans _ _ _ h g i := by
    rcases h i with h | h <;> rcases g i with g | g
    · exact .inl (h.trans g)
    · exact .inr ((Stamp.lev_mono h).trans_lt g)
    · exact .inr (h.trans_le (Stamp.lev_mono g))
    · exact .inr (h.trans g)
  antisymm z w h g := by
    apply Tile.ext
    funext i
    rcases h i with h | h <;> rcases g i with g | g
    · exact le_antisymm h g
    · exact (g.not_ge (Stamp.lev_mono h)).elim
    · exact (h.not_ge (Stamp.lev_mono g)).elim
    · exact (h.not_gt g).elim

scoped instance order : LinearOrder (Tile Y) where
  le := (extend_partialOrder Before).choose
  le_refl := (extend_partialOrder Before).choose_spec.1.refl
  le_trans := (extend_partialOrder Before).choose_spec.1.trans
  le_antisymm := (extend_partialOrder Before).choose_spec.1.antisymm
  le_total := (extend_partialOrder Before).choose_spec.1.total
  toDecidableLE := Classical.decRel _

lemma Before.le (h : Before z w) : z ≤ w :=
  (extend_partialOrder Before).choose_spec.2 _ _ h

end Echo
end BSD.P3.Pocket

/-!
Changing one stamp; dropping inactive vertices; promoting free positions.
-/

namespace BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

variable {Y : Yard} {f : ℝ} {k k' : Dial Y} {o : Bool} {A B D : Pack Y}
variable {m s s' : Finset ℝ} {z w : Tile Y} {i : ℝ}

lemma On.leaf (h : On k s o A z) (hi : i ∈ s.erase A.r) :
    i ∈ Y.V.erase A.r :=
  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, h.face (Finset.mem_erase.mp hi).2⟩

lemma On.off_leaf (h : On k s o A z) (hi : i ∉ s.erase A.r) : z i = Y.last := by
  by_cases q : i = A.r
  · exact q.symm ▸ h.play.root
  · exact h.off _ (fun p => hi (Finset.mem_erase.mpr ⟨q, p⟩))

/-- `w` a weak predecessor of `z` on this face. -/
structure Prev (s : Finset ℝ) (A : Pack Y) (w z : Tile Y) : Prop where
  le : ∀ i, w i ≤ z i
  off : ∀ i, i ∉ s.erase A.r → w i = z i

lemma Prev.order (p : Prev s A w z) : w ≤ z :=
  Before.le fun i => .inl (p.le i)

lemma Prev.over (p : Prev s A w z) : (z.slot A s).Over (w.slot A s).w :=
  fun i _ => Stamp.window_mono (p.le i) _

lemma On.prev (g : k.Good f) (h : On k s o A z) (p : Prev s A w z) : On k s o A w := by
  have rez : z.Resize w A Y.V := fun i => .inl (p.le i)
  have off : w.On s := fun i hi =>
    (p.off i (fun r => hi (Finset.mem_erase.mp r).2)).trans (h.off i hi)
  exact {
    play := rez.play h.play g (fun _ _ hi n => (n hi).elim)
      (off.mono h.face) ((p.off _ (by simp)).trans h.play.root)
    shade e := rez.overlap (h.shade e)
    face := h.face
    packed := h.packed
    off := off
  }

/-- `w` need not be a predecessor; it's enough to have some obstruction to
being above `z` on the specified leaves. -/
def Avoid (s : Finset ℝ) (A : Pack Y) (z : Tile Y) (F : Finset ℝ) (w : Tile Y) : Prop :=
  ∃ i ∈ s.erase A.r, i ∉ F ∧ ¬ z i ≤ w i

lemma avoid_raw {o'} (h : On k s o A z) (g : On k' s o' A w)
    (n : ¬ Prev s A z w) : Avoid s A z ∅ w := by
  have off i hi := (h.off_leaf (i := i) hi).trans (g.off_leaf hi).symm
  by_contra! q
  apply n; refine ⟨?_, off⟩; intro i
  by_cases hi : i ∈ s.erase A.r
  · by_contra hn
    exact q ⟨i, hi, Finset.notMem_empty i, hn⟩
  · exact (off i hi).le

variable {u : Stamp Y}

lemma prev_change (hi : i ∈ s.erase A.r) (lt : u < z i) :
    Prev s A (z.set i u) z where
  off _ hj := z.set_ne (ne_of_mem_of_not_mem hi hj).symm _
  le := Tile.set_le lt.le

lemma change_ne (lt : u < z i) : z.set i u ≠ z := by
  intro h
  apply lt.ne
  exact (z.set_self i u).symm.trans (congrArg (fun t : Tile Y => t i) h)

/-!
### Dropping vertices
-/

lemma trim_off (hi : i ∉ s) : z.trim s i = Y.last := z.trim_on _ _ hi

lemma Key.trim_on (g : k.Good f) (h : Key k o A z) (hs : k.Show s) (p : A.U ⊆ s) :
    On k s o A (z.trim s) where
  play := h.play.trim g hs p
  shade e := (z.resize_trim p).overlap (h.shade e)
  face := hs.sub
  packed := p
  off := z.trim_on s

lemma trim_over :
    ((z.trim s).slot A s).Over (z.slot A s').w :=
  fun _ hi => Stamp.window_mono (z.trim_eq (Finset.mem_erase.mp hi).2).ge _

lemma On.up (h : On k s o A z) (ss : s ⊆ s') (v : s' ⊆ Y.V) : On k s' o A z :=
  ⟨h.toKey, v, h.packed.trans ss, fun _ hi => h.off _ (fun r => hi (ss r))⟩

lemma spine_world (hm : m ⊆ Y.V) : spine m A z ⊆ Y.V := by
  intro i hi
  rcases mem_spine.mp hi with (p | p) | p
  · exact A.sub p
  · exact hm p
  · exact p.1

lemma On.spine_sub (h : On k s o A z) (ms : m ⊆ s) : spine m A z ⊆ s := by
  intro i hi
  rcases mem_spine.mp hi with (p | p) | p
  · exact h.packed p
  · exact ms p
  · by_contra n
    exact p.2 (by rw [h.off i n, Y.last_lev])

lemma Key.on_basic (h : Key k o A z) (b : Basic m A z)
    (sp : spine m A z ⊆ s) (v : s ⊆ Y.V) : On k s o A z :=
  ⟨h, v, packed_spine.trans sp, fun i q => b i (fun r => q (sp r))⟩

lemma Basic.trim (b : Basic m A z) (s : Finset ℝ) : Basic m A (z.trim s) := by
  intro i n
  by_cases p : i ∈ s
  · rw [mem_spine, Tile.trim_eq _ p, ← mem_spine] at n
    exact (Tile.trim_eq _ p).trans (b i n)
  · exact trim_off p

lemma Basic.last_bound (b : Basic m A z) (pa : i ∉ A.U) (ma : i ∉ m) :
    z i = Y.last ∨ Y.last.lev < (z i).lev := by
  rw [Y.last_lev]
  by_cases h : (z i).lev = 0
  · exact .inl (b i (by simp [mem_spine, pa, ma, h]))
  · exact .inr (Nat.pos_of_ne_zero h)

/-- Dropping vertices to a sending face moves a group weakly down. -/
lemma Basic.trim_le (b : Basic m A z) (p : A.U ⊆ s) (ms : m ⊆ s) :
    z.trim s ≤ z := by
  apply Before.le; intro i
  by_cases n : i ∈ s
  · exact .inl (Tile.trim_eq _ n).le
  · rw [trim_off n]
    exact (b.last_bound (fun r => n (p r)) (fun r => n (ms r))).imp_left Eq.ge

/-- A preceding group cannot be above the present one on all
specified leaves. -/
lemma avoid_group {o'} (h : On k s o A z) (g : On k' s o' A w)
    (b : Basic m A z) (b' : Basic m A w) (lt : w < z) :
    Avoid s A z (holes m A z) w := by
  by_contra n
  apply lt.not_ge
  apply Before.le; intro i
  by_cases hi : i ∈ s.erase A.r
  · by_cases hole : i ∈ holes m A z
    · have off := (Finset.mem_sdiff.mp hole).2
      rw [b i off]
      exact (b'.last_bound (fun p => off (packed_spine p)) (fun p => off (mark_spine p))).imp_left
        Eq.ge
    · left; by_contra q; exact n ⟨i, hi, hole, q⟩
  · exact .inl ((h.off_leaf hi).trans (g.off_leaf hi).symm).le

/-!
### Promoting entries
-/

/-- Promote layer-zero entries on optional axes. -/
def promote (m : Finset ℝ) (A : Pack Y) (z : Tile Y) :=
  z.trim (spine m A z)

lemma basic_promote : Basic m A (promote m A z) := by
  intro i n
  apply trim_off
  intro hi
  rw [mem_spine, promote, Tile.trim_eq _ hi, ← mem_spine] at n
  exact n hi

lemma On.promoted (g : k.Good f) (h : On k s o A z) (hm : k.Carries m) (ms : m ⊆ s) :
    On k s o A (promote m A z) := by
  have sp := h.spine_sub ms
  have q : k.Show (spine m A z) :=
    ⟨sp.trans h.face, ⟨A.r, packed_spine A.mem⟩, hm.mono mark_spine⟩
  exact (h.toKey.trim_on g q packed_spine).up sp h.face

lemma promote_depth : z.depth A (k A) f ≤ (promote m A z).depth A (k A) f :=
  (z.resize_trim packed_spine).depth_ge

lemma promote_over (hs : s ⊆ Y.V) :
    ((promote m A z).slot A s).Over (z.slot A s).w := by
  intro i hi
  change (z i).window A.d ≤ (z.trim (spine m A z) i).window A.d
  apply Stamp.window_mono
  by_cases sp : i ∈ spine m A z
  · exact (Tile.trim_eq _ sp).ge
  · rw [trim_off sp]
    exact Y.le_last.mpr (hole_lev (Finset.mem_sdiff.mpr ⟨hs (Finset.mem_erase.mp hi).2, sp⟩))

lemma promote_le (b : Basic m A z) (p : Prev s A w z) : promote m A w ≤ z := by
  apply Before.le; intro i
  by_cases sp : i ∈ spine m A w
  · rw [promote, Tile.trim_eq _ sp]
    exact .inl (p.le i)
  · rw [promote, trim_off sp]
    exact (b.last_bound (fun q => sp (packed_spine q)) (fun q => sp (mark_spine q))).imp_left Eq.ge

/-- Testing a predecessor on a specified leaf makes strict progress,
even after promotion. -/
lemma On.promote_change_lt (h : On k s o A z) (b : Basic m A z)
    (hi : i ∈ s.erase A.r) (nh : i ∉ holes m A z) (lt : u < z i) :
    promote m A (z.set i u) < z := by
  apply lt_of_le_of_ne (promote_le b (prev_change hi lt))
  intro eq
  have e : (promote m A (z.set i u)) i = z i := by rw [eq]
  by_cases sp : i ∈ spine m A (z.set i u)
  · rw [promote, Tile.trim_eq _ sp, Tile.set_self] at e
    exact lt.ne e
  · rw [promote, trim_off sp] at e
    apply nh
    refine Finset.mem_sdiff.mpr ⟨h.face (Finset.mem_erase.mp hi).2, ?_⟩
    intro hz
    rcases mem_spine.mp hz with q | q
    · exact sp (mem_spine.mpr (.inl q))
    · exact q.2 (by rw [← e, Y.last_lev])

end Echo
end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
