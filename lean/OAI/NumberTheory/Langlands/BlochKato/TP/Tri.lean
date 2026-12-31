module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ModularLattice
import Mathlib.Tactic.Linarith

/-!
# Triangular levels in modular lattices

For two antitone chains X,Y, starting at depth 0, `tri X Y` is their flag
sum: depth s tests against X i ⊔ Y j below the diagonal i+j=s.
We do not need any boundedness or continuity in the inputs.

Key elementary staircase argument for the triangular shape rule of RAD (P9).

* `tri_le`: below any slightly lowered diagonal, the pieces X i ⊓ Y j
  span. This is finite (explicit mesh, `Stairs`); in particular the
  lower bound via spans agrees with the upper bound via tests.
* `tri_sandwich`: length comparisons. If one knows pairwise meet lengths,
  one knows triangle lengths. Indeed triangles are strongly approximated
  by finite staircases; each new step meets the previous ones in their
  obvious neighbor intersection, so lengths follow by additivity.
  We give a general finite induction here, without fixing a length formalism
  or a specific continuity hypothesis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {L L' : Type*} [CompleteLattice L] [CompleteLattice L']

/-- The triangle (convolution) of two depth chains. -/
def tri (X Y : ℝ → L) (s : ℝ) : L :=
  X 0 ⊓ Y 0 ⊓ ⨅ i, ⨅ j, ⨅ (_ : 0 ≤ i), ⨅ (_ : 0 ≤ j), ⨅ (_ : i+j < s), (X i ⊔ Y j)

variable {X Y : ℝ → L} {s t i j : ℝ} {z : L}

theorem le_tri_iff : z ≤ tri X Y s ↔ z ≤ X 0 ∧ z ≤ Y 0 ∧
    ∀ i j, 0 ≤ i → 0 ≤ j → i+j < s → z ≤ X i ⊔ Y j := by
  simp only [tri, le_inf_iff, le_iInf_iff, and_assoc]

theorem le_tri (hx : z ≤ X 0) (hy : z ≤ Y 0)
    (h : ∀ i j, 0 ≤ i → 0 ≤ j → i+j < s → z ≤ X i ⊔ Y j) :
    z ≤ tri X Y s :=
  le_tri_iff.mpr ⟨hx,hy,h⟩

theorem tri_le_left : tri X Y s ≤ X 0 :=
  inf_le_left.trans inf_le_left

theorem tri_le_right : tri X Y s ≤ Y 0 :=
  inf_le_left.trans inf_le_right

theorem tri_le_split (hi : 0 ≤ i) (hj : 0 ≤ j) (hlt : i+j < s) :
    tri X Y s ≤ X i ⊔ Y j :=
  (le_tri_iff.mp le_rfl).2.2 i j hi hj hlt

theorem tri_mono {X' Y' : ℝ → L}
    (hx : ∀ i, 0 ≤ i → X i ≤ X' i)
    (hy : ∀ j, 0 ≤ j → Y j ≤ Y' j) (hle : s ≤ t) :
    tri X Y t ≤ tri X' Y' s :=
  le_tri (tri_le_left.trans (hx _ le_rfl)) (tri_le_right.trans (hy _ le_rfl))
    fun i j hi hj h => (tri_le_split hi hj (h.trans_le hle)).trans
      (sup_le_sup (hx i hi) (hy j hj))

theorem antitone_tri (X Y : ℝ → L) : Antitone (tri X Y) :=
  fun _ _ => tri_mono (fun _ _ => le_rfl) (fun _ _ => le_rfl)

theorem tri_nonpos (hs : s ≤ 0) : tri X Y s = X 0 ⊓ Y 0 :=
  le_antisymm (le_inf tri_le_left tri_le_right) <|
    le_tri inf_le_left inf_le_right fun _ _ hi hj h =>
      (h.not_ge (hs.trans (add_nonneg hi hj))).elim

theorem le_tri_of_slack (h : ∀ t < s, z ≤ tri X Y t) :
    z ≤ tri X Y s := by
  obtain ⟨r,hr⟩ := exists_lt s
  refine le_tri ((h r hr).trans tri_le_left) ((h r hr).trans tri_le_right) ?_
  intro i j hi hj hij
  obtain ⟨t,h₁,h₂⟩ := exists_between hij
  exact (h t h₂).trans (tri_le_split hi hj h₁)

theorem inf_le_tri (hx : Antitone X) (hy : Antitone Y) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hs : s ≤ i+j) : X i ⊓ Y j ≤ tri X Y s := by
  refine le_tri (inf_le_left.trans (hx hi)) (inf_le_right.trans (hy hj)) ?_
  intro a b ha hb h
  rcases le_total a i with h₁|h₁
  · exact (inf_le_left.trans (hx h₁)).trans le_sup_left
  · exact (inf_le_right.trans (hy (show b ≤ j by linarith))).trans le_sup_right

theorem tri_comm (X Y : ℝ → L) (s : ℝ) : tri X Y s = tri Y X s := by
  apply le_antisymm <;> refine le_tri tri_le_right tri_le_left ?_ <;>
    intro i j hi hj h <;> rw [sup_comm] <;> exact tri_le_split hj hi ((add_comm i j) ▸ h)

namespace Stairs

/-- Staircase of n+1 steps. -/
def diag (x y : ℕ → L) (n : ℕ) : L :=
  ⨆ i, ⨆ j, ⨆ (_ : i+j = n), (x i ⊓ y j)

variable {x y : ℕ → L} {n : ℕ}

theorem inf_le_diag {i j : ℕ} (h : i+j = n) : x i ⊓ y j ≤ diag x y n :=
  le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le h le_rfl))

theorem diag_le (h : ∀ i j, i+j = n → x i ⊓ y j ≤ z) :
    diag x y n ≤ z :=
  iSup_le fun i => iSup_le fun j => iSup_le (h i j)

theorem diag_zero : diag x y 0 = x 0 ⊓ y 0 := by
  refine le_antisymm (diag_le ?_) (inf_le_diag rfl)
  intro i j h
  rw [show i = 0 by omega, show j = 0 by omega]

theorem diag_succ : diag x y (n+1) =
    x 0 ⊓ y (n+1) ⊔ diag (fun i => x (i+1)) y n := by
  apply le_antisymm
  · apply diag_le
    rintro (_|i) j h
    · rw [show j = n+1 by omega]
      exact le_sup_left
    · exact le_sup_of_le_right
        (inf_le_diag (x := fun i => x (i+1)) (show i+j=n by omega))
  · exact sup_le (inf_le_diag (zero_add _))
      (diag_le fun i j h => inf_le_diag (show i+1+j=n+1 by omega))

private theorem meet_succ (hx : Antitone x) (hy : Antitone y) :
    x 0 ⊓ y (n+1) ⊓ diag (fun i => x (i+1)) y n = x 1 ⊓ y (n+1) := by
  have hr : diag (fun i => x (i+1)) y n ≤ x 1 :=
    diag_le fun i _ _ => inf_le_left.trans (hx (show 1 ≤ i+1 by omega))
  apply le_antisymm
  · exact le_inf (inf_le_right.trans hr) (inf_le_left.trans inf_le_right)
  · refine le_inf (inf_le_inf (hx (Nat.zero_le 1)) le_rfl) ?_
    exact le_trans (inf_le_inf le_rfl (hy (Nat.le_succ n)))
      (inf_le_diag (x := fun i => x (i+1)) (zero_add n))

theorem relation_diag {x' y' : ℕ → L'} (R : L → L' → Prop)
    (hsup : ∀ {a b a' b'}, R a a' → R b b' → R (a⊓b) (a'⊓b') → R (a⊔b) (a'⊔b'))
    (hx : Antitone x) (hy : Antitone y) (hx' : Antitone x') (hy' : Antitone y')
    (h : ∀ i j, R (x i ⊓ y j) (x' i ⊓ y' j)) :
    R (diag x y n) (diag x' y' n) := by
  induction n generalizing x x' with
  | zero => rw [diag_zero, diag_zero]; exact h _ _
  | succ n ih =>
    rw [diag_succ, diag_succ (x := x')]
    apply hsup (h _ _)
    · apply ih
      · exact fun _ _ h => hx (Nat.succ_le_succ h)
      · exact fun _ _ h => hx' (Nat.succ_le_succ h)
      · exact fun i j => h (i+1) j
    · rw [meet_succ hx hy, meet_succ hx' hy']
      exact h _ _

theorem le_diag [IsModularLattice L] (hx : Antitone x) (hy : Antitone y)
    (ha : z ≤ x 0) (hb : z ≤ y 0)
    (h : ∀ i j, 0 < i → 0 < j → i+j = n+1 → z ≤ x i ⊔ y j) :
    z ≤ diag x y n := by
  induction n generalizing x z with
  | zero => rw [diag_zero]; exact le_inf ha hb
  | succ n ih =>
    rw [diag_succ]
    let v := x 0 ⊓ y (n+1)
    have hstep : z ≤ v ⊔ x 1 := by
      unfold v
      rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le _ (hx (Nat.zero_le 1))]
      exact le_inf (h _ _ (by omega) (by omega) (by omega)) ha
    have hrec : z ≤ v ⊔ (x 1 ⊓ (z ⊔ v)) := by
      rw [← sup_inf_assoc_of_le _ le_sup_right]
      exact le_inf hstep le_sup_left
    refine hrec.trans (sup_le_sup le_rfl (ih ?_ inf_le_left ?_ ?_))
    · exact fun _ _ h => hx (Nat.succ_le_succ h)
    · exact inf_le_right.trans (sup_le hb (inf_le_right.trans (hy (Nat.zero_le _))))
    · intro i j hi hj hij
      exact inf_le_right.trans <| sup_le
        (h (i+1) j (by omega) hj (by omega))
        ((inf_le_right.trans (hy (show j ≤ n+1 by omega))).trans le_sup_right)

/-- A staircase with mesh `δ`, on diagonal `n * δ`. -/
def level (X Y : ℝ → L) (δ : ℝ) (n : ℕ) : L :=
  diag (fun i => X (i * δ)) (fun i => Y (i * δ)) n

variable {δ : ℝ}

theorem level_le (h : ∀ i j : ℕ, i+j = n → X (i * δ) ⊓ Y (j * δ) ≤ z) :
    level X Y δ n ≤ z :=
  diag_le h

private theorem restrict (hx : Antitone X) (hδ : 0 ≤ δ) :
    Antitone (fun i : ℕ => X (i * δ)) :=
  fun _ _ h => hx (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hδ)

theorem level_le_tri (hx : Antitone X) (hy : Antitone Y)
    (hδ : 0 ≤ δ) (hs : s ≤ n * δ) :
    level X Y δ n ≤ tri X Y s :=
  level_le fun i j h => inf_le_tri hx hy
    (mul_nonneg (Nat.cast_nonneg _) hδ) (mul_nonneg (Nat.cast_nonneg _) hδ)
    (by rwa [← add_mul, ← Nat.cast_add, h])

theorem tri_le_level [IsModularLattice L]
    (hx : Antitone X) (hy : Antitone Y)
    (hδ : 0 ≤ δ) (hs : n = 0 ∨ (n+1 : ℝ) * δ < s) :
    tri X Y s ≤ level X Y δ n := by
  refine le_diag (restrict hx hδ) (restrict hy hδ)
    (by simpa using (@tri_le_left L _ X Y s)) (by simpa using (@tri_le_right L _ X Y s)) ?_
  intro i j hi hj hij
  exact tri_le_split (mul_nonneg (Nat.cast_nonneg _) hδ)
    (mul_nonneg (Nat.cast_nonneg _) hδ) (by
      rw [← add_mul, ← Nat.cast_add, hij, Nat.cast_add, Nat.cast_one]
      exact hs.resolve_left (by omega))

theorem exists_mesh (h : t < s) :
    ∃ (δ : ℝ) (n : ℕ), 0 ≤ δ ∧ n * δ = max t 0 ∧ (n = 0 ∨ (n+1 : ℝ) * δ < s) := by
  rcases le_or_gt t 0 with ht|ht
  · exact ⟨0,0,le_rfl,by simp [ht],.inl rfl⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (t/(s-t))
  have hs := sub_pos.mpr h
  have hn' : (0 : ℝ) < n := (div_pos ht hs).trans hn
  have h₀ : (n:ℝ) * (t/n) = t := mul_div_cancel₀ _ hn'.ne'
  refine ⟨t/n,n, (div_pos ht hn').le, by rwa [max_eq_left ht.le], .inr ?_⟩
  rw [add_mul, h₀, one_mul, ← lt_sub_iff_add_lt']
  exact (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hs).mp hn])

end Stairs

variable [IsModularLattice L]

theorem tri_le (hx : Antitone X) (hy : Antitone Y) (ht : t < s)
    (h : ∀ i j, 0 ≤ i → 0 ≤ j → i+j = max t 0 → X i ⊓ Y j ≤ z) :
    tri X Y s ≤ z := by
  obtain ⟨δ,n,hδ,he,hn⟩ := Stairs.exists_mesh ht
  refine (Stairs.tri_le_level hx hy hδ hn).trans (Stairs.level_le ?_)
  intro i j hij
  exact h _ _ (mul_nonneg (Nat.cast_nonneg _) hδ) (mul_nonneg (Nat.cast_nonneg _) hδ)
    (by rwa [← add_mul, ← Nat.cast_add, hij])

/-- Transfer from intersection lengths to triangle lengths, abstract finite version:
given a relation on all pairwise intersections that respects adding steps
(e.g., "compact finite-length, lengths agree"), the triangles are arbitrarily
closely approximated from above by related pairs. -/
theorem tri_sandwich [IsModularLattice L'] {X' Y' : ℝ → L'}
    (R : L → L' → Prop)
    (hsup : ∀ {a b a' b'}, R a a' → R b b' → R (a⊓b) (a'⊓b') → R (a⊔b) (a'⊔b'))
    (hx : Antitone X) (hy : Antitone Y) (hx' : Antitone X') (hy' : Antitone Y')
    (h : ∀ i j, 0 ≤ i → 0 ≤ j → R (X i ⊓ Y j) (X' i ⊓ Y' j))
    (ht : t < s) :
    ∃ a b, R a b ∧ tri X Y s ≤ a ∧ a ≤ tri X Y t ∧
      tri X' Y' s ≤ b ∧ b ≤ tri X' Y' t := by
  obtain ⟨δ,n,hδ,he,hn⟩ := Stairs.exists_mesh ht
  have ht' : t ≤ n * δ := he.symm ▸ le_max_left _ _
  refine ⟨_,_,?_, Stairs.tri_le_level hx hy hδ hn, Stairs.level_le_tri hx hy hδ ht',
    Stairs.tri_le_level hx' hy' hδ hn, Stairs.level_le_tri hx' hy' hδ ht'⟩
  exact Stairs.relation_diag R hsup (Stairs.restrict hx hδ) (Stairs.restrict hy hδ)
    (Stairs.restrict hx' hδ) (Stairs.restrict hy' hδ) (fun i j =>
      h _ _ (mul_nonneg (Nat.cast_nonneg _) hδ) (mul_nonneg (Nat.cast_nonneg _) hδ))

omit [IsModularLattice L] in
theorem tri_scale (X Y : ℝ → L) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    tri (fun i => X (a*i)) (fun j => Y (a*j)) s = tri X Y (a*s) := by
  apply le_antisymm
  · refine le_tri ?_ ?_ ?_
    · simpa only [mul_zero] using (tri_le_left (X := fun i => X (a*i)))
    · simpa only [mul_zero] using (tri_le_right (Y := fun j => Y (a*j)))
    · intro i j hi hj hij
      nth_rewrite 1 [← mul_div_cancel₀ i ha.ne']
      nth_rewrite 1 [← mul_div_cancel₀ j ha.ne']
      exact tri_le_split (div_nonneg hi ha.le) (div_nonneg hj ha.le)
        (by rwa [← add_div, div_lt_iff₀ ha, mul_comm s])
  · exact le_tri (by simpa only [mul_zero] using tri_le_left)
      (by simpa only [mul_zero] using tri_le_right) fun i j hi hj hij =>
        tri_le_split (mul_nonneg ha.le hi) (mul_nonneg ha.le hj)
          (by rwa [← mul_add, mul_lt_mul_iff_right₀ ha])

end OAI.NumberTheory.Langlands.BlochKato.TP
