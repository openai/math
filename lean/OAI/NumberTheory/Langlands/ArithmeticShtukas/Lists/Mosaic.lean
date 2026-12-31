module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ListsOrder
public import Mathlib.Data.Finset.Max

/-!
# Mosaics for lists

One interval for each outward-return word, with a polygon for each of
the factors appearing in that word. Plus one polygon for each high
block, oriented to point downward.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

open LatticeModifications

variable {n : ℕ} {E : Type} (d : Lists n E)

def fiber (p : d.LowPair) : Finset d.Low :=
  Finset.univ.filter fun l => d.pairOf l = p

lemma mem_fiber {p : d.LowPair} {l : d.Low} :
    l ∈ d.fiber p ↔ d.pairOf l = p := by simp [fiber]

lemma fiber_nonempty (o : d.Out) : (d.fiber o.1).Nonempty :=
  ⟨_, d.mem_fiber.mpr (d.pair_left o)⟩

def lower (o : d.Out) : d.Low := (d.fiber o.1).min' (d.fiber_nonempty o)

def upper (o : d.Out) : d.Low := (d.fiber o.1).max' (d.fiber_nonempty o)

variable [NeZero n]

/-- Polygon for a low outward-return pair in one factor. -/
def lowPoly (o : d.Out) : Polygon d.word where
  factor := (d.outLetter o).factor
  lo := (d.place (.inl (d.lower o))).castSucc
  hi := (d.place (.inl (d.upper o))).succ
  lt := by
    apply Nat.lt_succ_of_le
    exact Finset.min'_le _ _ (Finset.max'_mem _ (d.fiber_nonempty o))
  forward := true

lemma lowPoly_factor (o : d.Out) : (d.lowPoly o).factor = (d.outLetter o).factor := rfl
lemma lowPoly_forward (o : d.Out) : (d.lowPoly o).forward = true := rfl

lemma lowPoly_sep {o o' : d.Out} (h : o.1 < o'.1) :
    (d.lowPoly o).hi ≤ (d.lowPoly o').lo := by
  change d.upper o < d.lower o'
  apply d.lt_of_pair_lt
  rw [upper, lower, d.mem_fiber.mp (Finset.max'_mem _ _),
    d.mem_fiber.mp (Finset.min'_mem _ _)]
  exact h

lemma lowPoly_same {o o' : d.Out} (h : o.1 = o'.1) :
    (d.lowPoly o).lo = (d.lowPoly o').lo ∧ (d.lowPoly o).hi = (d.lowPoly o').hi := by
  rcases o with ⟨p, i⟩
  rcases o' with ⟨q, j⟩
  change p = q at h
  subst q
  exact ⟨rfl, rfl⟩

lemma lowPoly_holds {o : d.Out} {l : d.Low} (h : d.pairOf l = o.1) :
    (d.lowPoly o).Holds (d.place (.inl l)) := by
  refine ⟨?_, Nat.succ_le_succ ?_⟩
  · exact Finset.min'_le _ _ (d.mem_fiber.mpr h)
  · exact Finset.le_max' _ _ (d.mem_fiber.mpr h)

/-- Polygon for a high block. -/
def highPoly (b : d.Block) : Polygon d.word where
  factor := (d.blocks.get b).factor
  lo := ⟨d.low.length + b.val * n, by
    have := Nat.mul_le_mul_right n (Nat.le_of_lt b.isLt)
    rw [d.length_word]; unfold N; omega⟩
  hi := ⟨d.low.length + b.val * n + n, by
    have := Nat.mul_le_mul_right n b.isLt
    rw [Nat.succ_mul] at this
    rw [d.length_word]; unfold N; omega⟩
  lt := by
    exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (NeZero.ne n))
  forward := (d.blocks.get b).down

lemma highPoly_factor (b : d.Block) :
    (d.highPoly b).factor = (d.blocks.get b).factor := rfl

lemma highPoly_forward (b : d.Block) :
    (d.highPoly b).forward = (d.blocks.get b).down := rfl

lemma highPoly_len (b : d.Block) : (d.highPoly b).len = n := by
  simp [Polygon.len, highPoly]

lemma highPoly_holds (b : d.Block) (i : Fin n) :
    (d.highPoly b).Holds (d.place (.inr (d.pos (b, i)))) := by
  simp only [Polygon.holds_val, highPoly, place_high, pos_val]
  omega

lemma highPoly_sep {b b' : d.Block} (h : b < b') :
    (d.highPoly b).hi ≤ (d.highPoly b').lo := by
  have := Nat.mul_le_mul_right n h
  rw [Nat.succ_mul] at this
  simp only [Fin.le_def, highPoly]
  omega

lemma low_high_sep (o : d.Out) (b : d.Block) :
    (d.lowPoly o).hi ≤ (d.highPoly b).lo :=
  Nat.le_trans (d.upper o).isLt (Nat.le_add_right _ _)

/-- All polygons. -/
def poly : d.Out ⊕ d.Block → Polygon d.word :=
  Sum.elim d.lowPoly d.highPoly

lemma poly_sep (i j : d.Out ⊕ d.Block) (h : (d.poly i).factor = (d.poly j).factor) :
    i = j ∨ (d.poly i).hi ≤ (d.poly j).lo ∨ (d.poly j).hi ≤ (d.poly i).lo := by
  cases i <;> cases j <;> rename_i i j
  · rcases lt_trichotomy i.1 j.1 with g|g|g
    · exact .inr (.inl (d.lowPoly_sep g))
    · exact .inl (congrArg _ (d.out_ext g h))
    · exact .inr (.inr (d.lowPoly_sep g))
  · exact .inr (.inl (d.low_high_sep _ _))
  · exact .inr (.inr (d.low_high_sep _ _))
  · rcases lt_trichotomy i j with g|g|g
    · exact .inr (.inl (d.highPoly_sep g))
    · exact .inl (congrArg _ g)
    · exact .inr (.inr (d.highPoly_sep g))

lemma poly_injective : Function.Injective d.poly := by
  intro i j h
  have := d.poly_sep i j (congrArg _ h)
  rw [h] at this
  simpa only [not_le.mpr (d.poly j).lt, or_false] using this

lemma place_cases {P : Fin d.word.length → Prop}
    (left : ∀ o, P (d.place (.inl (d.lowPos (.inl o)))))
    (right : ∀ o, P (d.place (.inl (d.lowPos (.inr o)))))
    (high : ∀ b i, P (d.place (.inr (d.pos (b, i))))) (i : Fin d.word.length) : P i := by
  obtain ⟨l|k, rfl⟩ := d.place.surjective i
  · obtain ⟨o|o, rfl⟩ := d.lowPos.surjective l
    · exact left o
    · exact right o
  · obtain ⟨⟨b, j⟩, rfl⟩ := d.pos.surjective k
    exact high b j

private lemma left_factor (o : d.Out) :
    (d.poly (.inl o)).factor =
      (d.word.get (d.place (.inl (d.lowPos (.inl o))))).factor := by
  rw [d.get_place, letter_inl, get_lowPos]
  rfl

private lemma right_factor (o : d.Out) :
    (d.poly (.inl o)).factor =
      (d.word.get (d.place (.inl (d.lowPos (.inr o))))).factor := by
  rw [d.get_place, letter_inl, get_lowPos]
  rfl

private lemma high_factor (b : d.Block) (i : Fin n) :
    (d.poly (.inr b)).factor =
      (d.word.get (d.place (.inr (d.pos (b, i))))).factor := by
  rw [d.get_place, letter_inr, highLetter_pos]
  rfl

lemma poly_cover (i : Fin d.word.length) :
    ∃ b, (d.poly b).factor = (d.word.get i).factor ∧ (d.poly b).Holds i := by
  induction i using d.place_cases
  · exact ⟨_, d.left_factor _, d.lowPoly_holds (d.pair_left _)⟩
  · exact ⟨_, d.right_factor _, d.lowPoly_holds (d.pair_right _)⟩
  · exact ⟨_, d.high_factor _ _, d.highPoly_holds _ _⟩

private lemma low_active {o : d.Out} (i : Fin d.word.length)
    (h : (d.lowPoly o).Holds i) (e : (d.word.get i).factor = (d.lowPoly o).factor) :
    i = d.place (.inl (d.lowPos (.inl o))) ∨ i = d.place (.inl (d.lowPos (.inr o))) := by
  have k b (e' : (d.poly b).factor = (d.word.get i).factor) (g : (d.poly b).Holds i) :
      b = .inl o := by
    change (d.poly (.inl o)).Holds i at h
    rw [Polygon.holds_val] at h g
    rcases d.poly_sep b (.inl o) (e'.trans e) with eq|lt|lt
    · exact eq
    all_goals omega
  clear e h
  induction i using d.place_cases with
  | left p =>
    rw [Sum.inl.inj (k _ (d.left_factor p) (d.lowPoly_holds (d.pair_left p)))]
    exact .inl rfl
  | right p =>
    rw [Sum.inl.inj (k _ (d.right_factor p) (d.lowPoly_holds (d.pair_right p)))]
    exact .inr rfl
  | high b j =>
    cases k _ (d.high_factor b j) (d.highPoly_holds b j)

section Low
variable (o : d.Out)

/-- Outward edge in this polygon. -/
def lowLeft : (d.lowPoly o).Edge :=
  ((d.lowPoly o).exists_edge (d.lowPoly_holds (d.pair_left o))).choose

/-- Return edge in this polygon. -/
def lowRight : (d.lowPoly o).Edge :=
  ((d.lowPoly o).exists_edge (d.lowPoly_holds (d.pair_right o))).choose

lemma edge_lowLeft :
    (d.lowPoly o).edge (d.lowLeft o) = d.place (.inl (d.lowPos (.inl o))) :=
  ((d.lowPoly o).exists_edge (d.lowPoly_holds (d.pair_left o))).choose_spec

lemma edge_lowRight :
    (d.lowPoly o).edge (d.lowRight o) = d.place (.inl (d.lowPos (.inr o))) :=
  ((d.lowPoly o).exists_edge (d.lowPoly_holds (d.pair_right o))).choose_spec

lemma lowLeft_lt : d.lowLeft o < d.lowRight o := by
  have h : (d.lowPoly o).edge (d.lowLeft o) < (d.lowPoly o).edge (d.lowRight o) := by
    rw [edge_lowLeft, edge_lowRight, Fin.lt_def, place_low, place_low]
    exact d.lowPos_lt rfl
  simpa only [Fin.lt_def, Polygon.edge_val, lowPoly_forward, ↓reduceIte, Nat.add_lt_add_iff_left]
    using h

lemma step_lowLeft : (d.lowPoly o).step (d.lowLeft o) = (d.outLetter o).toStep n := by
  rw [Polygon.step, ite_eq_left (d.lowPoly_forward o), edge_lowLeft,
    get_place, letter_inl, get_lowPos, lowLetter_inl]

lemma step_lowRight : (d.lowPoly o).step (d.lowRight o) = (d.outLetter o).rev.toStep n := by
  rw [Polygon.step, ite_eq_left (d.lowPoly_forward o), edge_lowRight,
    get_place, letter_inl, get_lowPos, lowLetter_inr]

lemma low_factor_iff (i : (d.lowPoly o).Edge) :
    ((d.lowPoly o).step i).factor = (d.lowPoly o).factor ↔
      i = d.lowLeft o ∨ i = d.lowRight o := by
  constructor
  · rw [Polygon.step_factor]
    intro h
    have e := d.low_active _ ((d.lowPoly o).holds_edge i) h
    rwa [← edge_lowLeft, ← edge_lowRight,
      (d.lowPoly o).edge_injective.eq_iff, (d.lowPoly o).edge_injective.eq_iff] at e
  · rintro (rfl|rfl)
    · rw [step_lowLeft]; rfl
    · rw [step_lowRight]; rfl

lemma wt_low (i : (d.lowPoly o).Edge) :
    (d.lowPoly o).wt i =
      (if i = d.lowLeft o then (if (d.outLetter o).down then 1 else n-1) else 0) +
      (if i = d.lowRight o then (if (d.outLetter o).down then n-1 else 1) else 0) := by
  simp only [Polygon.wt, low_factor_iff]
  split
  · rename_i h
    rcases h with rfl|rfl
    · simp [step_lowLeft, (d.lowLeft_lt o).ne]
    · simp [step_lowRight, (d.lowLeft_lt o).ne']
      cases (d.outLetter o).down <;> simp
  · rename_i h
    rw [ite_eq_right (mt Or.inl h), ite_eq_right (mt Or.inr h), Nat.add_zero]

private lemma low_total : ∑ i, (d.lowPoly o).wt i = n := by
  simp only [wt_low, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have := NeZero.ne n
  split <;> omega

end Low

section High
variable (b : d.Block)

/-- Edges parameterized in the chronological (list) order. -/
def highEdge : Fin n ≃ (d.highPoly b).Edge :=
  (if (d.blocks.get b).down then Equiv.refl _ else Fin.revPerm).trans
    (finCongr (d.highPoly_len b).symm)

lemma highEdge_val (i : Fin n) :
    (d.highEdge b i).val = if (d.blocks.get b).down then i.val else i.rev.val := by
  unfold highEdge; split <;> rfl

lemma edge_high (i : Fin n) :
    (d.highPoly b).edge (d.highEdge b i) = d.place (.inr (d.pos (b, i))) := by
  ext
  rw [Polygon.edge_val, highEdge_val, place_high, pos_val, highPoly_forward, Fin.val_rev]
  split <;> simp only [highPoly] <;> omega

lemma step_high (j : (d.highPoly b).Edge) :
    (d.highPoly b).step j = (Letter.toStep n ⟨(d.blocks.get b).factor, true⟩) := by
  obtain ⟨i, rfl⟩ := (d.highEdge b).surjective j
  rw [Polygon.step, edge_high, get_place, letter_inr, highLetter_pos, highPoly_forward]
  rcases d.blocks.get b with ⟨_, _|_⟩ <;> rfl

lemma wt_high (j : (d.highPoly b).Edge) : (d.highPoly b).wt j = 1 := by
  simp only [Polygon.wt, step_high, highPoly_factor,
    Letter.toStep_factor, Letter.toStep_down, Letter.toStep_rank, ↓reduceIte]

private lemma high_total : ∑ i, (d.highPoly b).wt i = n := by
  simp [wt_high, Polygon.Edge, highPoly_len]

end High

lemma word_balance (e : E) : Mosaic.charge d.word e (Fin.last _) = 0 := by
  classical
  rw [Mosaic.charge_list, word, List.map_map]
  let f (a : Letter E) : ℤ := if a.factor = e then (a.toStep n).charge else 0
  have sum (w : List (Letter E)) :
      (w.map f).sum = (w.count ⟨e, false⟩ : ℤ) - w.count ⟨e, true⟩ := by
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.map_cons, List.sum_cons, ih, List.count_cons, List.count_cons]
      rcases a with ⟨x, _|_⟩ <;>
        by_cases h : x = e <;> simp [f, Step.charge, h] <;> omega
  change ((d.low ++ d.high).map f).sum = 0
  simp only [sum, List.count_append, count_low, count_high, sub_self]

/-- Mosaic for the determinant creator. -/
def mosaic (hn : 2 ≤ n) : Mosaic d.word where
  blocks := Finset.univ.map ⟨d.poly, d.poly_injective⟩
  two_le := hn
  rank := d.rank_word
  total := by
    intro _ h
    obtain ⟨o|b, _, rfl⟩ := Finset.mem_map.mp h
    · exact d.low_total o
    · exact d.high_total b
  separate := by
    intro _ h _ k e
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp k
    exact (d.poly_sep i j e).imp_left (congrArg _)
  cover := by
    intro i
    obtain ⟨p, h⟩ := d.poly_cover i
    exact ⟨_, Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩, h⟩
  balance := d.word_balance

variable (hn : 2 ≤ n)

/-- Block indexing. -/
def blocksEquiv : d.Out ⊕ d.Block ≃ (d.mosaic hn).Block :=
  Equiv.ofBijective
    (fun i => ⟨d.poly i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => d.poly_injective (congrArg Subtype.val h), by
      rintro ⟨_, h⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
      exact ⟨i, rfl⟩⟩

lemma blocksEquiv_low (o : d.Out) : (d.blocksEquiv hn (.inl o)).val = d.lowPoly o := rfl

lemma blocksEquiv_high (b : d.Block) : (d.blocksEquiv hn (.inr b)).val = d.highPoly b := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
