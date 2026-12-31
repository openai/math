module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Tab
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree

/-!
# Stocks for star slots

A specialization of the tab calculus. Only the root fee is exposed;
every leaf fee is within credit. Seam cuts form an undirected tree,
and ending seams touch it. This combines the `Bounds` estimates for
any hot/cold test containing the root, with `Boost` estimates beside.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {R P S B : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}

/-- Available credit for an underlying twist. -/
def headroom (t : Bed P S B) (hot : Bool) (d : Twist P S) (i : ℕ) : B :=
  polarity hot (t.w d i) - t.rug i

variable (F t a) in
/--
Inertia certificate with one outstanding invoice, at the root `x`.

* `hot`: true for a high bound, false for a low bound.
* `U`: axes of interest; can use `univ`.
* `credit`: guaranteed bare bandwidth (signed for heat and **after rug**) on each
  leaf. Only needed on the axes actually tested. Typically `headroom t hot d₀`
  for an underlying unary twist `d₀`.
* `K`: cuts; `d`: extra ending twist (e.g. PP seams).
* `leaves`: axes involved besides the root.
* `pay`: leaves with cut (rest with just seam twist).
* `price`: credit needed at the root. May be negative.
-/
structure Stock (hot : Bool) (U : Set ℕ) (credit : ℕ → B)
    (x : ℕ) (K : Set (Twist P S)) (d : Twist P S)
    (leaves pay : Finset ℕ) (price : B) : Prop where
  fresh : x ∉ leaves
  sub : pay ⊆ leaves
  tree : LoomTree a (insert x pay) K
  skirts : Skirts (insert x pay) d
  tab : ∃ fee, F.Tab t a hot U K d (insert x leaves) pay fee ∧ fee x ≤ price ∧
    (∀ i ∈ leaves, i ∈ U → fee i ≤ credit i) ∧ (∀ i, i ≠ x → i ∉ leaves → fee i ≤ 0)

namespace Stock

variable {hot : Bool} {U : Set ℕ} {credit : ℕ → B} {x : ℕ}
  {K : Set (Twist P S)} {d : Twist P S} {leaves pay : Finset ℕ} {price : B}
variable (h : F.Stock t a hot U credit x K d leaves pay price)

section
include h

theorem mono {U' credit' price'}
    (hs : U' ⊆ U) (hc : ∀ i ∈ leaves, i ∈ U' → credit i ≤ credit' i)
    (hp : price ≤ price') :
    F.Stock t a hot U' credit' x K d leaves pay price' := by
  obtain ⟨fee, hfee, root, leaf, out⟩ := h.tab
  exact ⟨h.fresh, h.sub, h.tree, h.skirts, fee,
    hfee.mono hs Finset.Subset.rfl le_rfl, root.trans hp,
    fun i hi hu => (leaf i hi (hs hu)).trans (hc i hi hu), out⟩

theorem raise {price'} (hp : price ≤ price') :
    F.Stock t a hot U credit x K d leaves pay price' :=
  h.mono Set.Subset.rfl (fun _ _ _ => le_rfl) hp

omit h in
private theorem root_joint {p q : Finset ℕ} (hd : Disjoint p q) (j : ℕ) :
    insert j p ∩ insert j q = {j} := by
  ext i
  by_cases e : i = j
  · simp [e]
  · simp [e]
    exact fun hi => Finset.disjoint_left.mp hd hi

theorem add {K' d' leaves' pay' price'}
    (h' : F.Stock t a hot U credit x K' d' leaves' pay' price')
    (hd : Disjoint leaves leaves') :
    F.Stock t a hot U credit x (K ∪ K') (d + d')
      (leaves ∪ leaves') (pay ∪ pay') (price + price') where
  fresh := by simp [h.fresh, h'.fresh]
  sub := Finset.union_subset_union h.sub h'.sub
  tree := by simpa using h.tree.union h'.tree (root_joint (hd.mono h.sub h'.sub) x)
  skirts := (h.skirts.mono (Finset.insert_subset_insert x Finset.subset_union_left)).add
    (h'.skirts.mono (Finset.insert_subset_insert x Finset.subset_union_right))
  tab := by
    obtain ⟨fee, ftab, root, leaf, out⟩ := h.tab
    obtain ⟨fee', ftab', root', leaf', out'⟩ := h'.tab
    refine ⟨fee + fee', ?_, add_le_add root root', ?_, ?_⟩
    · have hd' : Disjoint pay (insert x leaves') :=
        (Finset.disjoint_insert_right.mpr ⟨h.fresh, hd⟩).mono_left h.sub
      simpa using ftab.add ftab' x hd' (root_joint hd x).le
    · intro i hi hu
      rw [Finsupp.add_apply]
      rcases Finset.mem_union.mp hi with hl | hl
      · have ne : i ≠ x := by rintro rfl; exact h.fresh hl
        exact (add_le_add (leaf i hl hu) (out' i ne (Finset.disjoint_left.mp hd hl))).trans
          (add_zero _).le
      · have ne : i ≠ x := by rintro rfl; exact h'.fresh hl
        exact (add_le_add (out i ne (Finset.disjoint_right.mp hd hl)) (leaf' i hl hu)).trans
          (zero_add _).le
    · exact fun i ne hi => add_nonpos
        (out i ne (fun h => hi (Finset.mem_union_left _ h)))
        (out' i ne (fun h => hi (Finset.mem_union_right _ h)))

end

/-! ### Inertia -/

omit [Lattice P] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
private theorem due {fee : ℕ →₀ B} (root : fee x ≤ price)
    (leaf : ∀ i ∈ leaves, i ∈ U → fee i ≤ credit i)
    (out : ∀ i, i ≠ x → i ∉ leaves → fee i ≤ 0)
    (I : Set ℕ) (hs : I ⊆ U) (d₀ : Twist P S)
    (hx : price ≤ headroom t hot d₀ x)
    (hc : ∀ i ∈ I, i ∈ leaves → credit i ≤ headroom t hot d₀ i)
    (hw : ∀ i ∈ I, i ≠ x → i ∉ leaves → 0 ≤ headroom t hot d₀ i)
    (i) (hi : i ∈ I) :
    t.rug i + fee i ≤ polarity hot (t.w d₀ i) := by
  rw [add_comm, ← le_sub_iff_add_le]
  by_cases e : i = x
  · subst i; exact root.trans hx
  by_cases hl : i ∈ leaves
  · exact (leaf i hl (hs hi)).trans (hc i hi hl)
  · exact (out i e hl).trans (hw i hi e hl)

theorem lower (h : F.Stock t a false U credit x K d leaves pay price)
    (bounds : F.Bounds t a) (d₀ : Twist P S) (hd : d₀.2 = 0)
    (I : Finset ℕ) (hs : (I : Set ℕ) ⊆ U)
    (n : ℤ) (hn : n + pay.card ≤ I.card)
    (hx : price ≤ headroom t false d₀ x)
    (hc : ∀ i ∈ I, i ∈ leaves → credit i ≤ headroom t false d₀ i)
    (hw : ∀ i ∈ I, i ≠ x → i ∉ leaves → 0 ≤ headroom t false d₀ i) :
    (F.slot K (d₀ + d)).AtLeast n := by
  obtain ⟨_, htab, root, leaf, out⟩ := h.tab
  exact htab.lower_add bounds d₀ hd I hs n hn
    (due root leaf out _ hs d₀ hx hc hw)

theorem upper (h : F.Stock t a true U credit x K d leaves pay price)
    (bounds : F.Bounds t a) (d₀ : Twist P S) (hd : d₀.2 = 0)
    (I : Finset ℕ) (hs : (I : Set ℕ)ᶜ ⊆ U)
    (hx : price ≤ headroom t true d₀ x)
    (hc : ∀ i ∉ I, i ∈ leaves → credit i ≤ headroom t true d₀ i)
    (hw : ∀ i ∉ I, i ≠ x → i ∉ leaves → 0 ≤ headroom t true d₀ i) :
    (F.slot K (d₀ + d)).AtMost I.card := by
  obtain ⟨_, htab, root, leaf, out⟩ := h.tab
  exact htab.upper_add bounds d₀ hd I hs
    (due root leaf out _ hs d₀ hx hc hw)

theorem cold_root (h : F.Stock t a false U credit x K d leaves pay price)
    (bounds : F.Bounds t a) (d₀ : Twist P S) (hd : d₀.2 = 0)
    (hs : x ∈ U) (hp : (pay : Set ℕ) ⊆ U)
    (hx : price ≤ headroom t false d₀ x)
    (hc : ∀ i ∈ pay, credit i ≤ headroom t false d₀ i) :
    (F.slot K (d₀ + d)).AtLeast 1 := by
  refine h.lower bounds d₀ hd (insert x pay) (by rw [Finset.coe_insert]; exact Set.insert_subset hs hp) 1 ?_ hx ?_ ?_
  · rw [Finset.card_insert_of_notMem (fun hm => h.fresh (h.sub hm)), add_comm]
    simp
  · intro i hi hl
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (h.fresh hl).elim
    · exact hc i hi
  · intro i hi ne hl
    exact (hl (h.sub ((Finset.mem_insert.mp hi).resolve_left ne))).elim

theorem hot_all (h : F.Stock t a true Set.univ credit x K d leaves pay price)
    (bounds : F.Bounds t a) (d₀ : Twist P S) (hd : d₀.2 = 0)
    (hx : price ≤ headroom t true d₀ x)
    (hc : ∀ i ∈ leaves, credit i ≤ headroom t true d₀ i)
    (hw : ∀ i, i ≠ x → i ∉ leaves → 0 ≤ headroom t true d₀ i) :
    (F.slot K (d₀ + d)).AtMost 0 :=
  h.upper bounds d₀ hd ∅ (Set.subset_univ _) hx
    (fun i _ => hc i) (fun i _ => hw i)

/-! ### Leaves -/

open Finsupp (single)

omit [IsOrderedAddMonoid B] in
theorem nil (ok : t.OK) : F.Stock t a hot U credit x ∅ 0 ∅ ∅ 0 where
  fresh := by simp
  sub := Finset.Subset.rfl
  tree := by simpa using (LoomTree.nil (P := P) (a := a) x)
  skirts := Skirts.zero
  tab := ⟨0, Tab.nil ok _, by simp⟩

variable {y : ℕ} {s : S} {u v : B}

omit [IsOrderedAddMonoid B] in
private theorem of_pair (ne : x ≠ y) (sub : pay ⊆ {y}) (tr : LoomTree a (insert x pay) K)
    (hb : F.Tab t a hot U K (seam x y s) {x, y} pay (single x u + single y v))
    (hc : y ∈ U → v ≤ credit y) :
    F.Stock t a hot U credit x K (seam x y s) {y} pay u where
  fresh := by simpa
  sub := sub
  tree := tr
  skirts := Skirts.of_seam _ (.inl (Finset.mem_insert_self _ _))
  tab := by
    refine ⟨_, hb, ?_, ?_, ?_⟩
    · simp [ne.symm]
    · intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      simpa [ne]
    · intro i hx hy
      have ne' : i ≠ y := by simpa using hy
      simp [hx.symm, ne'.symm]

/-- A seam without cut. Negative price possible. -/
theorem free (ok : t.OK) (ne : x ≠ y) (h : Bid t hot U x y s u v)
    (hc : y ∈ U → v ≤ credit y) :
    F.Stock t a hot U credit x ∅ (seam x y s) {y} ∅ u := by
  refine of_pair ne (Finset.empty_subset _) ?_ (Tab.free ok ne h) hc
  simpa using (LoomTree.nil (P := P) (a := a) x)

/-- A seam cut. No-cost corner if `s=0` or `s=c` (`Bid.zero`). -/
theorem edge (ok : t.OK) (ne : x ≠ y) {c : S} (hc : 0 ≤ c)
    (ha : a x y c) (hb : a y x (turn c))
    (h : Bid t hot U x y s u v) (h' : Bid t hot U x y (s - c) u v)
    {p q : B} (hd : F.Debit t (seam x y c) (single x p + single y q))
    (hle : y ∈ U → v + q ≤ credit y) :
    F.Stock t a hot U credit x {seam x y c} (seam x y s) {y} {y} (u + p) :=
  of_pair ne Finset.Subset.rfl (LoomTree.edge ne hc ha hb)
    (Tab.edge ok ne hc hb h h' hd) hle

/-- Plain seam cut. -/
theorem plain (ok : t.OK) (ne : x ≠ y) {c : S} (hc : 0 ≤ c)
    (ha : a x y c) (hb : a y x (turn c))
    (h : Bid t hot U x y (-c) u v) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {p q : B} (hd : F.Debit t (seam x y c) (single x p + single y q))
    (hle : y ∈ U → v + q ≤ credit y) :
    F.Stock t a hot U credit x {seam x y c} 0 {y} {y} (u + p) := by
  rw [← map_zero (seam (P := P) (S := S) x y)]
  exact edge ok ne hc ha hb (Bid.zero ok hu hv) (by rwa [zero_sub]) hd hle

/-- Principal parts seam cut (ending twist). -/
theorem ending (ok : t.OK) (ne : x ≠ y) {c : S} (hc : 0 ≤ c)
    (ha : a x y c) (hb : a y x (turn c))
    (h : Bid t hot U x y c u v) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {p q : B} (hd : F.Debit t (seam x y c) (single x p + single y q))
    (hle : y ∈ U → v + q ≤ credit y) :
    F.Stock t a hot U credit x {seam x y c} (seam x y c) {y} {y} (u + p) :=
  edge ok ne hc ha hb h (by rw [sub_self]; exact Bid.zero ok hu hv) hd hle

include h

theorem add_free {d' q}
    (h' : F.Stock t a hot U credit x ∅ d' {y} ∅ q)
    (hy : y ∉ leaves) :
    F.Stock t a hot U credit x K (d + d') (insert y leaves) pay (price + q) := by
  simpa using h.add h' (Finset.disjoint_singleton_right.mpr hy)

theorem add_leaf {k d' q}
    (h' : F.Stock t a hot U credit x {k} d' {y} {y} q)
    (hy : y ∉ leaves) :
    F.Stock t a hot U credit x (insert k K) (d + d')
      (insert y leaves) (insert y pay) (price + q) := by
  simpa using h.add h' (Finset.disjoint_singleton_right.mpr hy)

end Stock

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
