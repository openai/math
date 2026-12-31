module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CreatorLevels
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Weights
public import OAI.NumberTheory.Langlands.MosaicEuler
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CreatorFixed

/-!
# Basis factors of the creator

The flag Euler factors at low split flags are rank-one Euler factors,
and at high split flags are Vandermondes. By balancing high blocks,
this gives precisely the basis multiplier up to the creator's parity
and an overall low sign.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step FlagShape

variable {n : ℕ} {E K : Type} [Field K]

lemma basisAtom_single (z : E → Fin n → K) (s : Step n E)
    {I : s.Idx} {x : Fin n} (h : I.val = {x}) :
    basisAtom z s I = if s.down then 1 else atom (z s.factor) x := by
  have r : s.rank = 1 := by rw [← I.2, h, Finset.card_singleton]
  have v : ∀ f : Fin s.rank → K, vand f = 1 := by rw [r]; exact vand_one
  simp [basisAtom, v, h, atom]

lemma prod_atom_univ (g : Fin n → K) :
    ∏ i, atom g i = vand g * vand (-g) := by
  simp only [atom_eq]
  exact prod_cross _

/-- Exponent of the overall sign due to low pairs. -/
def lowParity (d : Lists n E) : ℕ :=
  ∑ o, if (d.outLetter o).down then 0 else n-1

private def highDown (z : E → Fin n → K) (a : Letter E) :=
  if a.down then vand (-z a.factor) else 1

private def highUp (z : E → Fin n → K) (a : Letter E) :=
  if a.down then 1 else vand (z a.factor)

variable [NeZero n] (z : E → Fin n → K) (d : Lists n E)

private lemma basis_colors (c : Choices d) :
    basisFactor z (home d (colors d c)) =
      (∏ o, atom (z (d.outLetter o).factor) (c.1 o)) *
      ∏ b : d.Block, (highDown z (d.blocks.get b) * highUp z (d.blocks.get b)) := by
  rw [basisFactor, ← d.place.prod_comp]
  simp only [basisAtom_single z _ (home_place d _ _)]
  simp only [d.get_place, Letter.toStep_factor, Letter.toStep_down]
  rw [prod_legs]
  simp only [letter_out, letter_back, letter_high, colors_out, colors_back, colors_high,
    Letter.rev_factor, Letter.rev_down]
  congr 1
  · apply Finset.prod_congr rfl
    intro o _
    cases (d.outLetter o).down <;> simp
  · conv_rhs =>
      rw [Finset.prod_mul_distrib, ← prod_blocks_rev d (highDown z),
        ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro b _
    rw [highDown, highUp, Letter.rev_factor, Letter.rev_down]
    cases (d.blocks.get b).down
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [Equiv.prod_comp, prod_atom_univ, mul_comm]
    · simp

omit [NeZero n] in
private lemma atom_neg (g : Fin n → K) (x : Fin n) :
    atom (-g) x = (-1) ^ (n-1) * atom g x := by
  let s := ({x} : Finset (Fin n))ᶜ
  have h : s.card = n-1 := by simp [s, Finset.card_compl]
  rw [atom, atom, Fix.eg, Fix.eg, Finset.prod_singleton, Finset.prod_singleton,
    ← h, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp [s, sub_eq_add_neg, add_comm]

omit [NeZero n] in
private lemma two_product (g : Fin n → K) (x : Fin n) :
    (∏ i, ∏ j, if i = x ∧ j ≠ x then g i - g j else 1) = atom g x := by
  rw [Finset.prod_eq_single x]
  · simp [atom_eq]
  · intro i _ hi; simp [hi]
  · simp

variable {d} {hn : 2 ≤ n} {c : Choices d} {l : (d.mosaic hn).Levels}

private lemma low_euler (h : MatchesLevel c l) (o : d.Out) :
    (lowLevel l o).euler (z (d.outLetter o).factor) =
      (-1) ^ (if (d.outLetter o).down then 0 else n-1) *
        atom (z (d.outLetter o).factor) (c.1 o) := by
  rw [Level.euler]
  simp only [h.low]
  have lr := d.lowLeft_lt o
  cases (d.outLetter o).down
  · rw [ite_eq_right (show false ≠ true by decide), ← atom_neg, ← two_product, Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    by_cases hi : i = c.1 o <;> by_cases hj : j = c.1 o <;>
      simp [hi, hj, lr, lr.not_gt, sub_eq_add_neg, add_comm]
  · rw [ite_eq_left rfl, pow_zero, one_mul, ← two_product]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    by_cases hi : i = c.1 o <;> by_cases hj : j = c.1 o <;>
      simp [hi, hj, lr, lr.not_gt]

private lemma high_euler (h : MatchesLevel c l) (b : d.Block) :
    (highLevel l b).euler (z (d.blocks.get b).factor) =
      ((c.2 b).sign : ℤ) *
        (highDown z (d.blocks.get b) * highUp z (d.blocks.get b)) := by
  rw [Level.euler, ← Equiv.prod_comp (c.2 b)]
  conv_lhs => arg 2; ext i; rw [← Equiv.prod_comp (c.2 b)]
  simp only [h.high, Fin.lt_def, d.highEdge_val]
  rw [highDown, highUp]
  cases (d.blocks.get b).down
  · simp only [Bool.false_eq_true, ↓reduceIte, ← Fin.lt_def, Fin.rev_lt_rev, one_mul]
    rw [← vand_perm, vand, Finset.prod_comm]
    rfl
  · simp only [↓reduceIte, ← Fin.lt_def, mul_one]
    rw [← vand_perm, vand]
    simp [sub_eq_add_neg, add_comm]

lemma MatchesLevel.euler (h : MatchesLevel c l) :
    (d.mosaic hn).euler z l = (-1) ^ lowParity d *
      (parity d c : ℤ) * basisFactor z ((d.mosaic hn).idxs l) := by
  rw [Mosaic.euler, ← (d.blocksEquiv hn).prod_comp, Fintype.prod_sum_type,
    h.idxs, basis_colors]
  change (∏ o, (lowLevel l o).euler (z (d.outLetter o).factor)) *
    (∏ b, (highLevel l b).euler (z (d.blocks.get b).factor)) = _
  simp only [low_euler z h, high_euler z h, Finset.prod_mul_distrib, lowParity, parity,
    Finset.prod_pow_eq_pow_sum]
  rw [mul_mul_mul_comm]
  simp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
