module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Size
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Match

/-!
# Weight and price

To compare dimensions of the sum of strips plus tail, assign each letter of
a split basis the "price" equal to its weight, boosted to q on the strip.
The summed price along a word exceeds (or equals) the tail cutoff exactly
for those basis vectors in our subspace.

The single-slot price histograms have cumulative counts in terms of branch
dimensions. Hence monotonicity by matching (replicate letters to account
for normalization).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}


namespace Price

open scoped Classical
variable {s : Stage k C q}

def price (d : Split s ι) (P : Submodule k (ι → C)) (a : d.Idx) : ℕ :=
  if d.b a ∈ P then q else d.wt a

lemma price_le (d : Split s ι) (P : Submodule k (ι → C)) (a : d.Idx) :
    price d P a ≤ q :=
  by unfold price; split; exact le_rfl; exact (d.wt_lt a).le

lemma hist [Fintype ι] [Nonempty ι] [FiniteDimensional k C] (d : Split s ι)
    {P : Submodule k (ι → C)} (h : d.Splits P) {n} (hn : n ≤ q) :
    ratio ι 1 (Nat.card {a // n ≤ price d P a}) =
      s.branchDim P n + finrank k ((s.J^n).restrictScalars k) := by
  have hc : Coord d.b (P ⊔ s.fil n) (fun a => n ≤ price d P a) :=
    (h.sup (d.fil n)).congr (by
      intro a; by_cases h : d.b a ∈ P <;> simp [price, h, hn])
  have hz : (s.fil (ι := ι) n).map (s.fil n).mkQ = ⊥ := by simp
  rw [← hc.finrank_eq_card, ← finrank_map_of_ker_le (s.fil n).mkQ (by
    rw [Submodule.ker_mkQ]; exact le_sup_right), Submodule.ker_mkQ, map_add,
    s.ratio_fil, Submodule.map_sup, hz, sup_bot_eq, ratio_apply, pow_one]
  rfl

variable (s)

/-- Coordinate condition, typically for a sum of strips plus tail. -/
def Priced (P : Pos q → Submodule k (ι → C)) (n : ℕ) (R : Submodule k (U k C q ι)) : Prop :=
  ∀ d : Pos q → Split s ι, (∀ i, (d i).Splits (P i)) →
    Coord (wordBasis d) R
      (fun a => (∃ i, (d i).b (a i) ∈ P i) ∨ n ≤ total d a)

lemma priced_tail (n : ℕ) : Priced s (ι := ι) (fun _ => ⊥) n (s.tail n) := by
  intro d _
  apply (coord_tail d n).congr
  simp [Basis.ne_zero]

variable {s} {P : Pos q → Submodule k (ι → C)} {n : ℕ} {R : Submodule k (U k C q ι)}

lemma Priced.dim (h : Priced s P n R) (hn : n ≤ q)
    (d : Pos q → Split s ι) (hd : ∀ i, (d i).Splits (P i)) :
    finrank k R = Nat.card {a : Letters d // n ≤ ∑ i, price (d i) (P i) (a i)} := by
  refine Coord.finrank_eq_card ((h d hd).congr ?_)
  intro a
  by_cases hm : ∃ i, (d i).b (a i) ∈ P i
  · refine ⟨fun _ => ?_, fun _ => .inl hm⟩
    obtain ⟨i, hi⟩ := hm
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    simpa [price, hi]
  · simp [price, not_exists.mp hm, total]

lemma branch_bot [Fintype ι] (n) : s.branchDim (ι := ι) ⊥ n = 0 := by
  simp [Stage.branchDim]

lemma branch_zero [Fintype ι] (P : Submodule k (ι → C)) : s.branchDim P 0 = 0 := by
  have z : P.map (s.fil 0).mkQ = ⊥ :=
    bot_unique (by
      rintro _ ⟨x, _, rfl⟩
      simp [s.fil_zero])
  rw [Stage.branchDim, z]; simp

variable {κ : Type} [FiniteDimensional k C] [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

lemma Priced.le (hn : n ≤ q)
    {Q : Pos q → Submodule k (κ → C)} {S : Submodule k (U k C q κ)}
    (hp : Priced s P n R) (hq : Priced s Q n S)
    (h : ∀ i m, 1 ≤ m → m ≤ q → s.branchDim (P i) m ≤ s.branchDim (Q i) m) :
    ratio ι (q+1) (finrank k R) ≤ ratio κ (q+1) (finrank k S) := by
  choose d hd using fun i => Split.single s (P i)
  choose e he using fun i => Split.single s (Q i)
  have hh (i m) (hm : m ≤ q) :
      ratio ι 1 (Nat.card {x // m ≤ price (d i) (P i) x}) ≤
      ratio κ 1 (Nat.card {y // m ≤ price (e i) (Q i) y}) := by
    rw [hist _ (hd i) hm, hist _ (he i) hm]
    apply add_le_add _ le_rfl
    cases m
    · rw [branch_zero, branch_zero]
    · exact h _ _ (Nat.succ_pos _) hm
  rw [hp.dim hn d hd, hq.dim hn e he, ratio_le]
  have cmp := Match.words (X := κ) (Y := ι)
    (fun i => price (d i) (P i)) (fun i => price (e i) (Q i)) (by
      intro i a
      rw [Nat.card_eq_fintype_card (α := κ), Nat.card_eq_fintype_card (α := ι)]
      simpa only [pow_one] using (ratio_le.mp (hh i _ (price_le _ _ a)))) n
  rwa [Nat.card_eq_fintype_card (α := κ), Nat.card_eq_fintype_card (α := ι),
    show Nat.card (Pos q) = q+1 by simp [Pos]] at cmp

end Price

namespace Stage
variable (s : Stage k C q)

/-- Relation in the two-strip test. -/
def strips (S : Slots k C q ι) (i j : Pos q) (n : ℕ) : Submodule k (U k C q ι) :=
  strip i (S i).H ⊔ strip j (S j).V ⊔ s.tail n

lemma priced_strips (S : Slots k C q ι) {i j : Pos q} (h : i ≠ j) (n) :
    Price.Priced s
      (fun t => if t = i then (S t).H else if t = j then (S t).V else ⊥)
      n (s.strips S i j n) := by
  intro d hd
  have hi : (d i).Splits (S i).H := by simpa using hd i
  have hj : (d j).Splits (S j).V := by simpa [h.symm] using hd j
  apply (((coord_strip d i hi).sup (coord_strip d j hj)).sup (coord_tail d n)).congr
  intro a
  refine or_congr ?_ Iff.rfl
  constructor
  · exact Or.rec (fun hh => ⟨i, by simpa⟩) (fun hh => ⟨j, by simpa [h.symm]⟩)
  · rintro ⟨t, ht⟩
    by_cases hi : t = i
    · subst t; left; simpa using ht
    by_cases hj : t = j
    · subst t; right; simpa [hi] using ht
    simp [hi, hj, Basis.ne_zero] at ht

variable {κ : Type} [FiniteDimensional k C] [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

lemma ratio_tail_le {n} (hn : n ≤ q) :
    ratio ι (q+1) (finrank k (s.tail (ι := ι) n)) ≤
      ratio κ (q+1) (finrank k (s.tail (ι := κ) n)) :=
  Price.Priced.le hn (Price.priced_tail s n) (Price.priced_tail s n)
    (by simp [Price.branch_bot])

lemma ratio_strips_le {n} (hn : n ≤ q)
    {S : Slots k C q ι} {T : Slot k C κ}
    (h : Better s T S) {i j : Pos q} (ne : i ≠ j) :
    ratio ι (q+1) (finrank k (s.strips S i j n)) ≤
      ratio κ (q+1) (finrank k (s.strips (fun _ => T) i j n)) := by
  apply Price.Priced.le hn (s.priced_strips _ ne _) (s.priced_strips _ ne _)
  intro t m h1 h2
  split
  · exact h.hor _ _ h1 h2
  split
  · exact h.ver _ _ h1 h2
  rw [Price.branch_bot, Price.branch_bot]

end Stage
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
