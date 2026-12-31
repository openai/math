module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps

/-!
# Utilities for forests

* `Spindle` is bookkeeping for a forest of cuts when we want
  to remember payers and the axes spanned.
* `LoomTree` represents a rerootable tree. It can be glued to
  another along one shared axis, marked once anywhere, and
  used to discharge regularity hypotheses.
* `Skirts T d` for ending twists supported (for pair coordinates)
  on pairs that touch `T`. Together with `Boost`, this gives inertia
  bounds from bare spectator widths.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

/-! ### Routes and rerooting -/

section

variable {P S : Type} [AddCommGroup P] [PartialOrder P]
  [AddCommGroup S] [PartialOrder S] [Turn S]

/-- A route to `K` paying with `Y`, all axes in `T`. -/
def Spindle (a : Roads S) (T Y : Finset ℕ) (K : Set (Twist P S)) : Prop :=
  ∃ l : Route P S, l.Legal a ∧ l.cuts = K ∧ l.used ⊆ T ∧ l.pay = Y

/-- A tree (allow rerooting to any of its axes). -/
structure LoomTree (a : Roads S) (T : Finset ℕ) (K : Set (Twist P S)) : Prop where
  nonempty : T.Nonempty
  root {x} : x ∈ T → Spindle a T (T.erase x) K

variable {a : Roads S} {T T' Y Y' : Finset ℕ} {K K' : Set (Twist P S)} {x y : ℕ}

namespace Spindle

theorem forest (h : Spindle a T Y K) : Forest a K := by
  obtain ⟨_, hl, hc, _⟩ := h
  exact ⟨_, hl, hc⟩

theorem sub (h : Spindle a T Y K) : Y ⊆ T := by
  obtain ⟨l, _, _, hu, rfl⟩ := h
  exact l.pay_sub_used.trans hu

theorem nil : Spindle a T ∅ (∅ : Set (Twist P S)) :=
  ⟨.nil, trivial, rfl, Finset.empty_subset _, rfl⟩

theorem edge (ne : x ≠ y) {s : S} (hs : 0 ≤ s) (ha : a x y s) :
    Spindle (P := P) a {x, y} {x} {seam x y s} :=
  ⟨.cons (.edge x y s) .nil, by simp [ne, hs, ha]⟩

theorem tag (x : ℕ) {p : P} (hp : 0 ≤ p) :
    Spindle a {x} {x} {mark x p} :=
  ⟨.cons (.tag x p) .nil, by simp [hp]⟩

theorem union (h : Spindle a T Y K) (h' : Spindle a T' Y' K')
    (hd : Disjoint Y T') :
    Spindle a (T ∪ T') (Y ∪ Y') (K ∪ K') := by
  obtain ⟨l, hl, rfl, hu, rfl⟩ := h
  obtain ⟨l', hl', rfl, hu', rfl⟩ := h'
  refine ⟨_, hl.append hl' (hd.mono_right hu'), Route.cuts_append _ _, ?_,
    Route.pay_append _ _⟩
  rw [Route.used_append]
  exact Finset.union_subset_union hu hu'

theorem mark_at (h : Spindle a T Y K) (hx : x ∉ Y) {p : P} (hp : 0 ≤ p) :
    Spindle a (insert x T) (insert x Y) (insert (mark x p) K) := by
  simpa using h.union (tag x hp) (Finset.disjoint_singleton_right.mpr hx)

end Spindle

namespace LoomTree

theorem forest (h : LoomTree a T K) : Forest a K :=
  (h.root h.nonempty.choose_spec).forest

theorem nil (x : ℕ) : LoomTree a {x} (∅ : Set (Twist P S)) where
  nonempty := Finset.singleton_nonempty _
  root h := by
    obtain rfl := Finset.mem_singleton.mp h
    simpa using (Spindle.nil (a := a) (T := {_}))

theorem edge (ne : x ≠ y) {s : S} (hs : 0 ≤ s) (ha : a x y s) (hb : a y x (turn s)) :
    LoomTree (P := P) a {x, y} {seam x y s} where
  nonempty := ⟨x, by simp⟩
  root h := by
    rcases Finset.mem_insert.mp h with rfl | h
    · rw [Finset.erase_insert (by simpa using ne), Finset.pair_comm]
      simpa only [seam_turn] using (Spindle.edge (P := P) ne.symm (turn_nonneg.mpr hs) hb)
    · obtain rfl := Finset.mem_singleton.mp h
      rw [Finset.pair_comm, Finset.erase_insert (by simpa using ne.symm), Finset.pair_comm]
      exact Spindle.edge ne hs ha

theorem mark_at (h : LoomTree a T K) (hx : x ∈ T) {p : P} (hp : 0 ≤ p) :
    Spindle a T T (insert (mark x p) K) := by
  simpa [Finset.insert_erase hx, hx] using
    (h.root hx).mark_at (Finset.notMem_erase x T) hp

theorem forest_insert_mark (h : LoomTree a T K) (x : ℕ) {p : P} (hp : 0 ≤ p) :
    Forest a (insert (mark x p) K) := by
  by_cases hx : x ∈ T
  · exact (h.mark_at hx hp).forest
  · obtain ⟨y, hy⟩ := h.nonempty
    exact ((h.root hy).mark_at (fun hm => hx (Finset.mem_erase.mp hm).2) hp).forest

private theorem tack (h : LoomTree a T K) (h' : LoomTree a T' K')
    (hx : T ∩ T' = {x}) (hy : y ∈ T') :
    Spindle a (T ∪ T') ((T ∪ T').erase y) (K ∪ K') := by
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp (show x ∈ T ∩ T' by rw [hx]; exact Finset.mem_singleton_self _)
  have hd : Disjoint (T.erase x) T' := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨ne, hz₁⟩ := Finset.mem_erase.mp hz
    have hj := Finset.mem_inter.mpr ⟨hz₁, hz'⟩
    rw [hx, Finset.mem_singleton] at hj
    exact ne hj
  have heq : T ∪ T' = T.erase x ∪ T' := by
    calc
      _ = insert x (T.erase x) ∪ T' := by rw [Finset.insert_erase hx₁]
      _ = _ := by rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right _ hx₂)]
  have herase : (T ∪ T').erase y = T.erase x ∪ (T'.erase y) := by
    rw [heq, Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hd hy)]
  rw [herase]
  exact (h.root hx₁).union (h'.root hy) hd

theorem union (h : LoomTree a T K) (h' : LoomTree a T' K')
    (hx : T ∩ T' = {x}) : LoomTree a (T ∪ T') (K ∪ K') where
  nonempty := h.nonempty.mono Finset.subset_union_left
  root hy := by
    rcases Finset.mem_union.mp hy with hy | hy
    · rw [Finset.union_comm, Set.union_comm]
      rw [Finset.inter_comm] at hx
      exact h'.tack h hx hy
    · exact h.tack h' hx hy

theorem insert_seam (h : LoomTree a T K) (hx : x ∈ T) (hy : y ∉ T)
    {s : S} (hs : 0 ≤ s) (ha : a x y s) (hb : a y x (turn s)) :
    LoomTree a (insert y T) (insert (seam x y s) K) := by
  have ne : x ≠ y := by rintro rfl; exact hy hx
  have he : ({x, y} : Finset ℕ) ∩ T = {x} := by
    ext
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl), hz⟩
      · rfl
      · exact (hy hz).elim
    · rintro rfl; exact ⟨.inl rfl, hx⟩
  simpa [hx] using (edge ne hs ha hb).union h he


omit [PartialOrder P] in
private theorem route_post {l : Route P S} (hx : x ∉ l.pay)
    {c : Twist P S} (hc : c ∈ l.cuts) : c.1 x = 0 := by
  induction l with
  | nil => exact hc.elim
  | cons j _ ih =>
    simp only [Route.pay, Finset.mem_insert, not_or] at hx
    rcases Set.mem_insert_iff.mp hc with rfl | h
    · cases j with
      | tag i p => exact Finsupp.single_eq_of_ne hx.1
      | edge => rw [Job.val_edge, seam_fst]; rfl
    · exact ih hx.2 h

theorem seam_only (h : LoomTree a T K) {c : Twist P S} (hc : c ∈ K) : c.1 = 0 := by
  ext x
  by_cases hx : x ∈ T
  · obtain ⟨l, _, rfl, _, hp⟩ := h.root hx
    exact route_post (by rw [hp]; simp) hc
  · obtain ⟨l, _, rfl, _, hp⟩ := h.root h.nonempty.choose_spec
    exact route_post (by rw [hp]; simp [hx]) hc

theorem mark_notMem (h : LoomTree a T K) (x : ℕ) {p : P} (hp : p ≠ 0) : mark x p ∉ K := by
  intro hm
  exact hp (by simpa using DFunLike.congr_fun (h.seam_only hm) x)

end LoomTree

end

/-! ### Touching a set -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]

/-- Every seam pair used by this twist touches `T`. -/
def Skirts (T : Finset ℕ) (d : Twist P S) : Prop :=
  ∀ r : Pair, r.i ∉ T → r.j ∉ T → d.2 r = 0

namespace Skirts

variable {T T' : Finset ℕ} {d d' : Twist P S}

theorem mono (h : Skirts T d) (hsub : T ⊆ T') : Skirts T' d :=
  fun r hi hj => h r (fun x => hi (hsub x)) (fun x => hj (hsub x))

theorem add (h : Skirts T d) (h' : Skirts T d') : Skirts T (d + d') :=
  fun r hi hj => by simp [h r hi hj, h' r hi hj]

theorem neg (h : Skirts T d) : Skirts T (-d) :=
  fun r hi hj => by simp [h r hi hj]

theorem sub (h : Skirts T d) (h' : Skirts T d') : Skirts T (d - d') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem unary (hd : d.2 = 0) : Skirts T d :=
  fun _ _ _ => by rw [hd]; rfl

theorem zero : Skirts T (0 : Twist P S) := unary rfl

private theorem of_stitch (r : Pair) (s : S) (h : r.i ∈ T ∨ r.j ∈ T) :
    Skirts T (stitch (P := P) r s) := by
  intro t hi hj
  rw [stitch_snd, Finsupp.single_eq_of_ne]
  rintro rfl
  exact h.elim hi hj

theorem of_seam [PartialOrder S] [Turn S] {x y : ℕ} (s : S) (h : x ∈ T ∨ y ∈ T) :
    Skirts T (seam (P := P) x y s) := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · rw [seam_of_lt hxy]
    exact of_stitch _ _ h
  · rw [seam_self]; exact zero
  · rw [seam_of_gt hxy]
    exact of_stitch _ _ h.symm

end Skirts

end

/-! ### Beside a spindle -/

variable {R P S B : Type} [Ring R]
  [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S] [Turn S]
  [AddCommGroup B] [Lattice B]
  {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}
  {T Y : Finset ℕ} {K : Set (Twist P S)} {d : Twist P S}

theorem Spindle.lower (h : Spindle a T Y K) (hb : F.Boost t a) (ok : t.OK)
    (hs : Skirts T d) (I : Finset ℕ) (hd : Disjoint I T)
    (hw : ∀ i ∈ I, t.w d i ≤ - t.rug i) :
    (F.slot K d).AtLeast I.card := by
  obtain ⟨l, hl, rfl, hu, rfl⟩ := h
  refine hb.lower hl I (hd.mono_right hu) ⟨0, ⟨le_rfl, ?_⟩, ?_⟩
  · intro r hr
    rw [hs r (Finset.disjoint_left.mp hd hr.1) (Finset.disjoint_left.mp hd hr.2)]
    exact ok.free
  · simpa using hw

theorem Spindle.upper (h : Spindle a T Y K) (hb : F.Boost t a) (ok : t.OK)
    (hs : Skirts T d) (I : Finset ℕ) (hi : T ⊆ I ∪ Y)
    (hw : ∀ i ∉ I, i ∉ T → t.rug i ≤ t.w d i) :
    (F.slot K d).AtMost I.card := by
  obtain ⟨l, hl, rfl, hu, rfl⟩ := h
  have away {i} (hz : i ∈ ((I : Set ℕ) ∪ l.pay)ᶜ) : i ∉ T :=
    fun him => hz (Finset.mem_union.mp (hi him))
  refine hb.upper hl I (hu.trans hi) ⟨0, ⟨le_rfl, ?_⟩, ?_⟩
  · intro r hr
    rw [hs r (away hr.1) (away hr.2)]
    exact ok.free
  · intro i hz
    simpa using hw i (fun hi => hz (.inl hi)) (away hz)

theorem LoomTree.lower (h : LoomTree a T K) (hb : F.Boost t a) (ok : t.OK)
    (hs : Skirts T d) (I : Finset ℕ) (hd : Disjoint I T)
    (hw : ∀ i ∈ I, t.w d i ≤ - t.rug i) :
    (F.slot K d).AtLeast I.card :=
  (h.root h.nonempty.choose_spec).lower hb ok hs I hd hw

theorem LoomTree.upper (h : LoomTree a T K) (hb : F.Boost t a) (ok : t.OK)
    (hs : Skirts T d) (I : Finset ℕ) {x : ℕ} (hx : x ∈ T) (hi : x ∈ I)
    (hw : ∀ i ∉ I, i ∉ T → t.rug i ≤ t.w d i) :
    (F.slot K d).AtMost I.card := by
  refine (h.root hx).upper hb ok hs I ?_ hw
  intro i him
  by_cases e : i = x
  · exact Finset.mem_union_left _ (e.symm ▸ hi)
  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e, him⟩)

theorem LoomTree.monic_mark [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
    (h : LoomTree a T K) (hl : F.Loom t a)
    (x : ℕ) {p : P} (hp : 0 ≤ p) : F.Monic K (mark x p) := by
  by_cases e : p = 0
  · rw [e, map_zero, F.monic_iff le_rfl]
    exact fun d => by rw [sub_zero]; exact inf_le_right
  · exact (hl.reg (h.forest_insert_mark x hp)).monic (h.mark_notMem x e)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
