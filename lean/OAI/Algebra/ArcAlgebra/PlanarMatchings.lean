import OAI.Algebra.ArcAlgebra.BalancedWords

/-!
Planar matchings are reduced by deleting an adjacent pair. The reduction records how compatible
colorings and flip counts change.
-/

namespace OAI.Algebra.ArcAlgebra

noncomputable section

variable {n : ℕ}

/-- Full planar matching on indices < 2n. Extend by fixed points beyond the end. -/
@[ext]
structure PlanarMatching (n : ℕ) where
  mate : ℕ → ℕ
  fixed (k : ℕ) : mate k = k ↔ 2*n ≤ k
  inv (k : ℕ) : mate (mate k) = k
  planar (j k : ℕ) : ¬ (j < k ∧ k < mate j ∧ mate j < mate k)

namespace PlanarMatching

variable (A : PlanarMatching n) {i j k : ℕ}

lemma bound (h : k < 2*n) : A.mate k < 2*n := by
  by_contra! e
  have := (A.fixed _).mpr e
  rw [A.inv] at this; omega

def word : Word := fun i => decide (i < A.mate i)

lemma word_peak (hi : i+1 < 2*n) (h : A.word i = true)
    (k : A.word (i+1) = false) :
    A.mate i = i+1 := by
  simp [word] at h k
  have := A.fixed (i+1)
  have e : A.mate (i+1) < i+1 := by omega
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ e) with e|e
  · by_contra ne
    exact A.planar (A.mate (i+1)) i (by rw [A.inv]; omega)
  · exact (congrArg A.mate e.symm).trans (A.inv _)

def insertAdjacentPair (i : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k < i then skip i (f k)
  else if k = i then i+1
  else if k = i+1 then i
  else skip i (f (k-2))

private lemma insertAdjacentPair_left {f} : insertAdjacentPair i f i = i+1 := by
  simp [insertAdjacentPair]

private lemma insertAdjacentPair_right {f} : insertAdjacentPair i f (i+1) = i := by
  simp [insertAdjacentPair]

private lemma past {f} : insertAdjacentPair i f (skip i k) = skip i (f k) := by
  unfold skip insertAdjacentPair; split <;> simp_all [skip]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

def add (hi : i ≤ 2*n) : PlanarMatching (n+1) where
  mate := insertAdjacentPair i A.mate
  fixed k := by
    refine skip_cases k i ?_ ?_ ?_
    · rw [insertAdjacentPair_left]; omega
    · rw [insertAdjacentPair_right]; omega
    · intro j
      rw [past, (skip_strict _).injective.eq_iff, A.fixed]
      unfold skip; split <;> omega
  inv k := by
    refine skip_cases k i ?_ ?_ ?_ <;> simp only [insertAdjacentPair_left, insertAdjacentPair_right, past, A.inv, implies_true]
  planar j k := by
    refine skip_cases j i ?_ ?_ ?_
    · rw [insertAdjacentPair_left]; omega
    · rw [insertAdjacentPair_right]; omega
    · intro a; rw [past]
      refine skip_cases k i ?_ ?_ ?_
      · rw [insertAdjacentPair_left]; omega
      · rw [insertAdjacentPair_right]; omega
      · intro b; rw [past]; simpa only [(skip_strict i).lt_iff_lt] using A.planar a b

lemma word_add (hi : i ≤ 2*n) :
    (A.add hi).word = insertPair i false A.word := by
  funext k
  refine skip_cases k i ?_ ?_ ?_ <;>
    simp [word, add, insertAdjacentPair_left, insertAdjacentPair_right, past,
        (skip_strict i).lt_iff_lt]

lemma of_peak (B : PlanarMatching (n+1)) (hi : i ≤ 2*n) (e : B.mate i = i+1) :
    ∃ A, B = add A hi := by
  have g : B.mate (i+1) = i := by rw [←e, B.inv]
  have lifts (k) : ∃ l, B.mate (skip i k) = skip i l := by
    have b := B.inv (skip i k)
    generalize B.mate (skip i k) = t at b ⊢
    revert b
    refine skip_cases t i ?_ ?_ ?_
    · rw [e]; intro h; unfold skip at h; split at h <;> omega
    · rw [g]; intro h; unfold skip at h; split at h <;> omega
    · intro a _; exact ⟨_, rfl⟩
  let f := fun k => (lifts k).choose
  have lift (k) : skip i (f k) = B.mate (skip i k) := (lifts k).choose_spec.symm
  let A : PlanarMatching n := {
    mate := f
    fixed k := by
      rw [←(skip_strict i).injective.eq_iff, lift, B.fixed]
      unfold skip; split <;> omega
    inv k := (skip_strict i).injective (by rw [lift, lift, B.inv])
    planar j k := by
      have := B.planar (skip i j) (skip i k)
      simpa only [←lift, (skip_strict i).lt_iff_lt] using this }
  refine ⟨A, ?_⟩
  apply PlanarMatching.ext
  funext k
  change B.mate k = insertAdjacentPair i f k
  refine skip_cases k i ?_ ?_ ?_ <;> simp [insertAdjacentPair_left, insertAdjacentPair_right, past, e, g, lift]

def empty : PlanarMatching 0 where
  mate k := k
  fixed k := by omega
  inv _ := rfl
  planar _ _ := by omega

lemma unique (B : PlanarMatching 0) : B = empty := by
  ext k
  exact (B.fixed k).mpr (by omega)

lemma adjacent (B : PlanarMatching (n+1)) : ∃ i, i ≤ 2*n ∧ B.mate i = i+1 := by
  by_contra! h
  have pos (k) (hk : k < 2*(n+1)) : k < B.mate k := by
    induction k with
    | zero => have := B.fixed 0; omega
    | succ k ih =>
      specialize ih (by omega)
      by_contra! e
      exact h k (by omega) (B.word_peak hk (by simpa [word]) (by simpa [word]))
  have := B.bound (show 2*n+1 < 2*(n+1) by omega)
  have := pos (2*n+1) (by omega)
  omega

@[elab_as_elim] lemma induction
    {motive : (n : ℕ) → PlanarMatching n → Prop}
    (n : ℕ) (A : PlanarMatching n)
    (zero : motive _ empty)
    (step : ∀ n A i (hi : i ≤ 2*n),
      motive n A → motive (n+1) (add A hi)) :
    motive n A := by
  induction n with
  | zero => rwa [unique A]
  | succ n ih =>
    obtain ⟨i, hi, e⟩ := A.adjacent
    obtain ⟨A, rfl⟩ := A.of_peak hi e
    exact step n A i hi (ih A)

lemma dyckPath : DyckPath n A.word := by
  induction n, A using induction with
  | zero =>
    refine ⟨⟨fun k _ => by simp [empty, word], by simp⟩, ?_⟩
    intro k hk; rw [show k = 0 by omega]; simp
  | step n A i hi ih => rwa [word_add,dyckPath_insertPair hi]

lemma of_insertPair (B : PlanarMatching (n+1)) (hi : i ≤ 2*n) {x}
    (e : B.word = insertPair i false x) : ∃ A, B = add A hi :=
  B.of_peak hi (B.word_peak (by omega) (by simp [e]) (by simp [e]))

lemma inj (B : PlanarMatching n) (e : A.word = B.word) : A = B := by
  induction n, A using induction with
  | zero => exact (unique B).symm
  | step n A i hi ih =>
    rw [word_add] at e
    obtain ⟨B, rfl⟩ := B.of_insertPair hi e.symm
    rw [word_add, insertPair_eq] at e
    rw [ih B e.2]

lemma exists_of {x} (h : DyckPath n x) : ∃ A : PlanarMatching n, A.word = x := by
  induction n generalizing x with
  | zero => exact ⟨empty, empty.dyckPath.balanced.zero.trans h.balanced.zero.symm⟩
  | succ n ih =>
    obtain ⟨i, hi, p, rfl⟩ := h.peak
    obtain ⟨A, rfl⟩ := ih ((dyckPath_insertPair hi).mp h)
    exact ⟨_, word_add A hi⟩

end PlanarMatching

variable {x y p : Word} {i j k : ℕ} {t : Bool}

def alternate (k : ℕ) (t : Bool) := if k%2 = 0 then t else !t

def color (p : Word) (k : ℕ) := alternate k (p k)

lemma color_skip : color (insertPair i t p) (skip i k) = color p k := by
  simp [color, alternate, show skip i k % 2 = k % 2 by unfold skip; split <;> omega]

lemma color_insertPair : color (insertPair i t p) i = color (insertPair i t p) (i+1) := by
  simp only [color, insertPair_here, insertPair_there, alternate]; split_ifs <;> simp <;> omega

def PlanarMatching.Permits (A : PlanarMatching n) (p : Word) : Prop :=
  Terminates (2*n) p ∧ ∀ k, color p k = color p (A.mate k)

/-- The orientation fibre of word x. -/
def CompatibleLabel (n : ℕ) (x p : Word) : Prop := ∃ A : PlanarMatching n, A.word = x ∧ A.Permits p

lemma compatibleLabel_word (A : PlanarMatching n) : CompatibleLabel n A.word p ↔ A.Permits p := by
  constructor
  · rintro ⟨B, e, h⟩; rwa [B.inj A e] at h
  · exact fun h => ⟨_, rfl, h⟩

lemma compatibleLabel_insertPair (hi : i ≤ 2*n) : CompatibleLabel (n+1) (insertPair i false x) p ↔
    ∃ t p', p = insertPair i t p' ∧ CompatibleLabel n x p' := by
  constructor
  · rintro ⟨B, e, h0, h1⟩
    obtain ⟨A, rfl⟩ := B.of_insertPair hi e
    rw [PlanarMatching.word_add, insertPair_eq] at e
    have g : p i = !p (i+1) := by
      have g : color p i = color p (i+1) := by simpa [PlanarMatching.add,PlanarMatching.insertAdjacentPair_left] using h1 i
      simp only [color, alternate] at g
      split_ifs at g <;> first | omega | cases h : p (i+1) <;> simp_all
    obtain ⟨t, g1, g2⟩ : ∃ t, p i = !t ∧ p (i+1) = t := ⟨_, g, rfl⟩
    obtain ⟨a, rfl⟩ := insertPair_exists_iff.mpr ⟨g1, g2⟩
    rw [show 2*(n+1) = 2*n+2 by omega, terminates_insertPair hi] at h0
    exact ⟨_, _, rfl, A, e.2, h0, fun k => by
      simpa only [PlanarMatching.add, PlanarMatching.past, color_skip] using h1 (skip i k)⟩
  · rintro ⟨t, p, rfl, A, rfl, h, k⟩
    refine ⟨_, PlanarMatching.word_add A hi, ?_, ?_⟩
    · rwa [show 2*(n+1) = 2*n+2 by omega, terminates_insertPair hi]
    · intro j
      refine skip_cases j i ?_ ?_ ?_ <;> simp [PlanarMatching.add, PlanarMatching.insertAdjacentPair_left, PlanarMatching.insertAdjacentPair_right, PlanarMatching.past, color_skip, color_insertPair, ←k]

lemma compatibleLabel_insertPair' (hi : i ≤ 2*n) :
    CompatibleLabel (n+1) (insertPair i false x) (insertPair i t p) ↔ CompatibleLabel n x p := by
  rw [compatibleLabel_insertPair hi]
  constructor
  · rintro ⟨_, _, e, h⟩; rwa [← (insertPair_eq.mp e).2] at h
  · exact fun h => ⟨_, _, rfl, h⟩

lemma CompatibleLabel.dyckPath (h : CompatibleLabel n x p) : DyckPath n x := by
  obtain ⟨A, rfl, _⟩ := h; exact A.dyckPath

lemma DyckPath.compatibleLabel (h : DyckPath n x) : CompatibleLabel n x x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨A, rfl⟩ := PlanarMatching.exists_of h
    exact ⟨A, rfl, h.balanced.1, fun k => by rw [(A.fixed k).mpr (by omega)]⟩
  | succ n ih =>
    obtain ⟨i, hi, p, rfl⟩ := h.peak
    exact (compatibleLabel_insertPair' hi).mpr (ih ((dyckPath_insertPair hi).mp h))

lemma CompatibleLabel.balanced (h : CompatibleLabel n x p) : Balanced n p := by
  induction n generalizing x p with
  | zero =>
    obtain ⟨_, _, e, _⟩ := h
    exact ⟨e, by simp⟩
  | succ n ih =>
    obtain ⟨i, hi, q, rfl⟩ := h.dyckPath.peak
    obtain ⟨_, _, rfl, h'⟩ := (compatibleLabel_insertPair hi).mp h
    exact (balanced_insertPair hi).mpr (ih h')

lemma CompatibleLabel.dominates (h : CompatibleLabel n x p) : Dominates n x p := by
  induction n generalizing x p with
  | zero =>
    intro k hk; rw [show k = 0 by omega]; simp
  | succ n ih =>
    obtain ⟨i, hi, q, rfl⟩ := h.dyckPath.peak
    obtain ⟨_, _, rfl, h'⟩ := (compatibleLabel_insertPair hi).mp h
    exact dominates_insertPair hi (ih h')

lemma CompatibleLabel.evenCount_pair (h : CompatibleLabel n x p) :
    (evenCount n x - evenCount n p - flips n x p)%2 = 0 := by
  induction n generalizing x p with
  | zero => rw [h.balanced.zero,h.dyckPath.balanced.zero]; simp
  | succ n ih =>
    obtain ⟨i, hi, q, rfl⟩ := h.dyckPath.peak
    obtain ⟨t, p, rfl, h'⟩ := (compatibleLabel_insertPair hi).mp h
    specialize ih h'
    rw [flips_insertPair hi, evenCount_insertPair hi, evenCount_insertPair hi]
    cases t <;> split <;> simp only [bit, Bool.not_false, Bool.not_true] <;> omega

lemma CompatibleLabel.zero_flips (h : CompatibleLabel n x p) (e : flips n x p = 0) : p = x := by
  induction n generalizing x p with
  | zero => rw [h.balanced.zero,h.dyckPath.balanced.zero]
  | succ n ih =>
    obtain ⟨i, hi, q, rfl⟩ := h.dyckPath.peak
    obtain ⟨t, p, rfl, h'⟩ := (compatibleLabel_insertPair hi).mp h
    rw [flips_insertPair hi] at e
    have : 0 ≤ flips n q p := flips_nonneg
    cases t <;> simp only [bit] at e
    · rw [ih h' (by omega)]
    · omega

private lemma insertPair_iff_color_eq :
    (∃ s q, p = insertPair i s q) ↔ color p i = color p (i+1) := by
  constructor
  · rintro ⟨_, _, rfl⟩; exact color_insertPair
  · intro e
    refine ⟨p (i+1), insertPair_exists_iff.mpr ⟨?_, rfl⟩⟩
    simp only [color, alternate] at e
    split_ifs at e <;> first | omega | cases h : p (i+1) <;> simp_all

lemma insertPair_move (e : color (insertPair i t p) i = color p i) :
    insertPair i t p = insertPair (i+1) (!t) p := by
  simp only [color, insertPair_here] at e
  have : p i = !t := by unfold alternate at e; split at e <;> simpa using e.symm
  funext k
  refine skip_cases k i ?_ ?_ ?_
  · rw [insertPair_here, insertPair, ite_eq_left (by omega), this]
  · simp
  · intro j; rw [insertPair_skip]
    by_cases h : j = i
    · subst j; rw [show skip i i = i+1+1 by unfold skip; split <;> omega, insertPair_there, this]
    · rw [show skip i j = skip (i+1) j by unfold skip; split_ifs <;> omega, insertPair_skip]

lemma insertPair_move' (e : color (insertPair (i+1) t p) (i+1) = color p i) :
    insertPair (i+1) t p = insertPair i (!t) p := by
  apply Eq.symm
  refine (insertPair_move ?_).trans (by simp)
  refine Eq.trans ?_ e
  simp [color, alternate]
  split_ifs <;> simp <;> omega

structure MatchingReduction (n i : ℕ) (y z : Word) (k : ℕ) : Prop where
  dyckPath : DyckPath n z
  lt : k < 2*n
  compatibleLabel_iff : ∀ {t p}, CompatibleLabel (n+1) y (insertPair i t p) ↔
    CompatibleLabel n z p ∧ color (insertPair i t p) i = color p k
  flipCount_eq : ∀ {t p}, CompatibleLabel (n+1) y (insertPair i t p) →
    flips (n+1) y (insertPair i t p) + bit t = 1 + flips n z p

private lemma matchingReduction_adj {z} (hz : DyckPath n z)
    (hi : i ≤ 2*n) (hj : j ≤ 2*n)
    (h : i+1 = j ∨ j+1 = i) :
    MatchingReduction n i (insertPair j false z) z (min i j) := by
  have slide {t p} (e : color (insertPair i t p) i = color p (min i j)) :
      insertPair i t p = insertPair j (!t) p := by
    rcases h with rfl | rfl
    · exact insertPair_move (by simpa using e)
    · exact insertPair_move' (by simpa using e)
  have tint_eq {t p} (e : CompatibleLabel (n+1) (insertPair j false z) (insertPair i t p)) :
      color (insertPair i t p) i = color p (min i j) := by
    obtain ⟨_, _, eq, _⟩ := (compatibleLabel_insertPair hj).mp e
    rw [←color_skip (p := p) (i := i) (t := t)]
    rcases h with rfl | rfl
    · rw [color_insertPair, eq, color_insertPair, show skip i (min i (i+1)) = i+1+1 by unfold skip; split <;> omega]
    · rw [eq, show skip (j+1) (min (j+1) j) = j by unfold skip; split <;> omega, color_insertPair]
  refine ⟨hz, by omega, fun {t p} => ⟨?_, ?_⟩, ?_⟩
  · intro e
    have ht := tint_eq e
    rw [slide ht, compatibleLabel_insertPair' hj] at e
    exact ⟨e, ht⟩
  · rintro ⟨e, ht⟩; rwa [slide ht, compatibleLabel_insertPair' hj]
  · intro t p e
    rw [slide (tint_eq e), flips_insertPair hj]
    cases t <;> simp [bit] <;> omega

structure AdjacentInsertion (i j j' i' : ℕ) : Prop where
  layout : (i' ≤ j ∧ i = i' ∧ j' = j+2) ∨ (j ≤ i' ∧ j = j' ∧ i = i'+2)

lemma AdjacentInsertion.insertPair_exchange {i' j'} (h : AdjacentInsertion i j j' i') {s} :
    insertPair i t (insertPair j s p) = insertPair j' s (insertPair i' t p) := by
  rcases h.layout with ⟨h1,rfl,rfl⟩ | ⟨h1,rfl,rfl⟩
  · exact insertPair_swap h1
  · exact (insertPair_swap h1).symm

lemma AdjacentInsertion.factor {i' j'} (h : AdjacentInsertion i j j' i') {s q}
    (e : insertPair i t p = insertPair j' s q) : ∃ s' q', p = insertPair j s' q' := by
  have eq0 : skip i j = j' := by
    have := h.layout
    unfold skip; split <;> omega
  have eq1 : skip i (j+1) = j'+1 := by
    have := h.layout
    unfold skip; split <;> omega
  exact insertPair_iff_color_eq.mpr (by
    rw [←color_skip (i := i) (t := t) (k := j), ←color_skip (i := i) (t := t) (k := j+1), e, eq0,
        eq1]
    exact color_insertPair)

lemma AdjacentInsertion.color_eq {i' j'} (h : AdjacentInsertion i j j' i') {q} :
    color (insertPair i t p) i = color (insertPair i' t q) i' := by
  have := h.layout
  simp only [color, insertPair_here, alternate]
  rw [show i%2 = i'%2 by omega]

lemma MatchingReduction.insertPair_up {z : Word} {i' j' : ℕ} (h : MatchingReduction n i' y z k)
    (w : AdjacentInsertion i j j' i') (hj : j ≤ 2*n) :
    MatchingReduction (n+1) i (insertPair j' false y) (insertPair j false z) (skip j k) := by
  have hj' : j' ≤ 2*(n+1) := by have := w.layout; omega
  have factor {t p} (g : CompatibleLabel (n+1+1) (insertPair j' false y) (insertPair i t p)) :
      ∃ s p', p = insertPair j s p' := by
    obtain ⟨_, _, e, _⟩ := (compatibleLabel_insertPair hj').mp g
    exact w.factor e
  have tin {t s q} :
      color (insertPair i t (insertPair j s q)) i = color (insertPair j s q) (skip j k) ↔
        color (insertPair i' t q) i' = color q k := by
    rw [w.color_eq (q := q), color_skip]
  refine ⟨(dyckPath_insertPair hj).mpr h.dyckPath, ?_, fun {t p} => ⟨?_, ?_⟩, ?_⟩
  · have := h.lt; unfold skip; split <;> omega
  · intro e
    obtain ⟨s, q, rfl⟩ := factor e
    rwa [w.insertPair_exchange, compatibleLabel_insertPair' hj', h.compatibleLabel_iff,
        ←compatibleLabel_insertPair' (t := s) hj, ←tin (s := s)] at e
  · intro e
    obtain ⟨_, _, rfl, _⟩ := (compatibleLabel_insertPair hj).mp e.1
    rw [w.insertPair_exchange, compatibleLabel_insertPair' hj', h.compatibleLabel_iff]
    rwa [tin, compatibleLabel_insertPair' hj] at e
  · intro t p e
    obtain ⟨_, _, rfl⟩ := factor e
    rw [w.insertPair_exchange, compatibleLabel_insertPair' hj'] at e
    rw [w.insertPair_exchange, flips_insertPair hj', flips_insertPair hj]
    have := h.flipCount_eq e; omega

lemma matchingReduction (hy : DyckPath (n+1) y) (hi : i ≤ 2*n)
    (hne : ∀ x, y ≠ insertPair i false x) :
    ∃ z k, MatchingReduction n i y z k := by
  induction n generalizing y i with
  | zero =>
    obtain ⟨j, hj, p, rfl⟩ := hy.peak
    exact (hne p (by rw [show i = j by omega])).elim
  | succ n ih =>
    obtain ⟨j', hj', p, rfl⟩ := hy.peak
    have hp := (dyckPath_insertPair hj').mp hy
    by_cases adj : i+1 = j' ∨ j'+1 = i
    · exact ⟨_, _, matchingReduction_adj hp hi hj' adj⟩
    have : i ≠ j' := fun e => hne p (by rw [e])
    obtain ⟨i', j, hi', hj, w⟩ :
        ∃ i' j, i' ≤ 2*n ∧ j ≤ 2*n ∧ AdjacentInsertion i j j' i' := by
      rcases lt_or_gt_of_ne this with e|e
      · exact ⟨i, j'-2, by omega, by omega, ⟨by omega⟩⟩
      · exact ⟨i-2, j', by omega, by omega, ⟨by omega⟩⟩
    obtain ⟨_, _, b⟩ := ih hp hi' (fun x e =>
      hne (insertPair j false x) (by rw [e,w.insertPair_exchange]))
    exact ⟨_, _, b.insertPair_up w hj⟩

end

end OAI.Algebra.ArcAlgebra
