module

public import OAI.NumberTheory.Langlands.Stair
public import OAI.NumberTheory.Langlands.Stripe

/-!
# Chains for rows and columns, abstract step

We treat rows and columns in parallel. In either orientation (subgroups
shrinking or growing), take a chain indexed at integer steps; for
each step but the last a participant is assigned. On each step before
the last, the assigned participant carries at least the gain on that step.
In our application the step gain is one bit (or block of bits); the last
step may be an uncontrollable error.
-/

@[expose] public section
noncomputable section
namespace OAI.Combinatorics.Langlands.StairAux

open NumberTheory.Langlands

variable {G : Type} [AddCommGroup G]

def mass : StairSide → AddSubgroup G → ℝ
  | .line, A => Real.log A.index
  | .col, A => Real.log (Nat.card A)

/-- `Gain s X Y Z`: The gain from X to Y is contained in Z (modulo X). -/
def Gain : StairSide → AddSubgroup G → AddSubgroup G → AddSubgroup G → Prop
  | .line, X, Y, Z => X ⊓ Z ≤ Y
  | .col, X, Y, Z => Y ≤ X ⊔ Z

def Ordered : StairSide → (ℕ → AddSubgroup G) → ℕ → Prop
  | .line, X, n => Antitone X ∧ X 0 = ⊤ ∧ X (n + 1) = ⊥
  | .col, X, n => Monotone X ∧ X 0 = ⊥ ∧ X (n + 1) = ⊤

/-- Candidate staircase chain. The request `ys i` is a set of possible subgroups
for participant `i`, e.g., subgroup of a jittered row. -/
structure Plan (s : StairSide) {ι : Type} [Fintype ι] (ys : ι → Set (AddSubgroup G)) (n : ℕ)
    (cost : ℝ) where
  X : ℕ → AddSubgroup G
  who : ℕ → ι
  ordered : Ordered s X n
  edge : Real.log (Nat.card G) - mass s (X n) ≤ cost
  gain : ∀ j < n, ∀ Z ∈ ys (who j), Gain s (X j) (X (j + 1)) Z
  c : ℝ
  total : Real.log (Nat.card G) = Fintype.card ι * c
  mass_le : ∀ i, ∀ Z ∈ ys i, mass s Z ≤ c
  players : ∀ i, (ys i).Nonempty

section Lattice

variable {L R M ι : Type} [CompleteLattice L] [CommRing R] [AddCommGroup M]
  [Module R M] [Fintype ι] [Nonempty ι]

omit [CommRing R] [Module R M] [Nonempty ι] in
theorem atom_sum (U : M → L) (z : U 0 = ⊥) (add : ∀ x y, U (x + y) ≤ U x ⊔ U y)
    {X : L} (g : ι → M) (h : ∀ i, U (g i) ≤ X) :
    U (∑ i, g i) ≤ X := by
  classical
  suffices ∀ s : Finset ι, U (∑ i ∈ s, g i) ≤ X from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, z]; exact bot_le
  | insert i _ hi ih => rw [Finset.sum_insert hi]; exact (add ..).trans (sup_le (h _) ih)

/-- Abstract atom lemma. Use row/column cyclic subgroups for U, in the reversed
(row) or standard (column) subgroup lattice. `ys i` contains the intended
jitters of vector `f i`. Along the resulting chain each participant at their
step contributes at least the chain gain, regardless of jitter. -/
theorem chain (n : ℕ) (p : R) (pn : p ^ n = 0) (U : M → L) (z : U 0 = ⊥)
    (sm : ∀ (a : R) x, U (a • x) ≤ U x) (add : ∀ x y, U (x + y) ≤ U x ⊔ U y)
    (f : ι → M) (ys : ι → Set M)
    (jit : ∀ i, ∀ y ∈ ys i, ∃ c : ι → R, f i = y + ∑ j, c j • p • f j) :
    ∃ (X : ℕ → L) (who : ℕ → ι),
      Monotone X ∧ X 0 = ⊥ ∧ X (n * Fintype.card ι + 1) = ⊤ ∧
      (∀ j < n * Fintype.card ι, ∀ y ∈ ys (who j), X (j + 1) ≤ X j ⊔ U y) ∧
      ∀ i, U (f i) ≤ X (n * Fintype.card ι) := by
  classical
  let d := Fintype.card ι
  let e : ι ≃ Fin d := Fintype.equivFin _
  let time (a : ℕ) i := (n - a - 1) * d + (e i).val
  have lt (a : ℕ) (i) : time a i < (n - a - 1 + 1) * d := by
    rw [add_mul, one_mul]
    exact Nat.add_lt_add_left (e i).isLt _
  let X j := (⨆ (a : ℕ) (_ : a < n) (i : ι) (_ : time a i < j), U (p ^ a • f i)) ⊔
    ⨆ (_ : n * d < j), ⊤
  have tick (a : ℕ) (i) (j) (an : a < n) (t : time a i < j) :
      U (p ^ a • f i) ≤ X j :=
    le_sup_of_le_left <| le_iSup_of_le a <| le_iSup_of_le an <|
      le_iSup_of_le i <| le_iSup_of_le t le_rfl
  have end_tick (j) (h : n * d < j) : ⊤ ≤ X j := le_sup_of_le_right <| le_iSup_of_le h le_rfl
  let who j := e.symm ⟨j % d, Nat.mod_lt _ Fintype.card_pos⟩
  have seat (a : ℕ) (i) : who (time a i) = i := by
    apply e.injective
    apply Fin.ext
    unfold who time
    rw [e.apply_symm_apply]
    simp only [mul_comm _ d, Nat.mul_add_mod, Nat.mod_eq_of_lt (e i).isLt]
  refine ⟨X, who, ?_, ?_, top_unique (end_tick _ (Nat.lt_succ_self _)), ?_, ?_⟩
  · intro j j' h
    exact sup_le
      (iSup_le fun a ↦ iSup_le fun an ↦ iSup_le fun i ↦ iSup_le fun t ↦
        tick a i j' an (t.trans_le h))
      (iSup_le fun t ↦ end_tick _ (t.trans_le h))
  · simp [X]
  · intro j hj y hy
    refine sup_le
      (iSup_le fun a ↦ iSup_le fun an ↦ iSup_le fun i ↦ iSup_le fun t ↦ ?_)
      (iSup_le fun t ↦ False.elim ((not_lt_of_ge hj) t))
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ t) with early | eq
    · exact le_sup_of_le_left (tick a i _ an early)
    subst j
    rw [seat] at hy
    obtain ⟨c, h⟩ := jit i y hy
    rw [h, smul_add, Finset.smul_sum]
    refine (add ..).trans <| sup_le (le_sup_of_le_right (sm ..)) (le_sup_of_le_left ?_)
    apply atom_sum U z add
    intro j
    rw [smul_comm _ (c j), ← mul_smul _ p, ← pow_succ]
    apply (sm ..).trans
    rcases lt_or_eq_of_le (show a + 1 ≤ n from an) with early | eq
    · apply tick _ j _ early
      refine (lt _ j).trans_le ?_
      rw [show n - (a + 1) - 1 + 1 = n - a - 1 by omega]
      exact Nat.le_add_right ..
    · rw [eq, pn, zero_smul, z]; exact bot_le
  · intro i
    rcases Nat.eq_zero_or_pos n with eq | pos
    · have hp : (1 : R) = 0 := by rwa [eq, pow_zero] at pn
      rw [← one_smul R (f i), hp, zero_smul, z]
      exact bot_le
    · have lt0 : time 0 i < n * d := by
        simpa only [Nat.sub_zero, Nat.sub_add_cancel pos] using lt 0 i
      simpa only [pow_zero, one_smul] using tick 0 i _ pos lt0

end Lattice
end OAI.Combinatorics.Langlands.StairAux
