module

public import OAI.NumberTheory.BSD.C11.D.Surface.Knots
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Generic samples of lines have separated crossings
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C11.D.Surface
open Classical Finset
open scoped BigOperators

/-- Indicator on propositions (hiding decidability). -/
public def ind (p : Prop) : ℝ := if p then 1 else 0

public lemma ind_true {p} (h : p) : ind p = 1 := ite_eq_left h
public lemma ind_false {p} (h : ¬p) : ind p = 0 := ite_eq_right h
public lemma ind_nonneg (p) : 0 ≤ ind p := by unfold ind; split <;> simp

variable {T ι : Type} [AddCommGroup T] [Fintype ι] [DecidableEq ι]

/-- A bad event traps one of the samples in a small set determined by the others. -/
public lemma expect_ind_le_of_trap (G : AddSubgroup T) [Fintype G]
    (bad : (ι → T) → Prop)
    (trap : ι → (ι → T) → Finset T) (M : ℕ)
    (h : ∀ b, bad b → ∃ i, ∀ f : ι → T, (∀ j, j ≠ i → b j = f j) → b i ∈ trap i f)
    (hM : ∀ i f, (trap i f).card ≤ M) :
    (𝔼 b : ι → G, ind (bad fun i => b i)) ≤
      Fintype.card ι * ((M : ℝ) / Fintype.card G) := by
  let p (i : ι) (b : ι → G) :=
    ∀ f : ι → T, (∀ j, j ≠ i → (b j : T) = f j) → (b i : T) ∈ trap i f
  calc
    _ ≤ 𝔼 b, ∑ i, ind (p i b) := by
      refine expect_le_expect fun b _ => ?_
      by_cases hb : bad (fun i => b i)
      · obtain ⟨i, hi⟩ := h _ hb
        exact le_trans (le_of_eq ((ind_true hb).trans
          (ind_true (p := p i b) hi).symm))
          (single_le_sum (fun j _ => ind_nonneg (p j b)) (mem_univ i))
      · rw [ind_false hb]
        exact sum_nonneg fun _ _ => ind_nonneg _
    _ ≤ _ := by
      rw [expect_sum_comm, ← card_univ, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ (fun i _ => ?_)
      have : (𝔼 b, ind (p i b)) = 𝔼 t : G, 𝔼 b, ind (p i (b + Pi.single (M := fun _ => G) i t)) := by
        refine (Fintype.expect_const (ι := G) _).symm.trans ?_
        exact expect_congr rfl fun t _ =>
          (Fintype.expect_equiv (Equiv.addRight (Pi.single (M := fun _ => G) i t))
            _ _ (fun _ => rfl)).symm
      rw [this, expect_comm]
      refine expect_le univ_nonempty fun b _ => ?_
      rw [Fintype.expect_eq_sum_div_card]
      unfold ind
      rw [sum_boole]
      gcongr
      refine le_trans ?_ (hM i (fun j => b j))
      refine card_le_card_of_injOn (fun t : G => (↑(b i + t) : T)) ?_ ?_
      · intro t ht
        have := (mem_filter.mp ht).2 (fun j => b j) (fun j hj => by simp [hj])
        simpa using this
      · exact fun _ _ _ _ e => add_left_cancel (Subtype.ext e)

public lemma prob_hit (G : AddSubgroup T) [Fintype G]
    (r : ι → ℤ) (S : Finset T) (z : T) :
    (𝔼 b : ι → G, ind (¬Avoid r (fun i => (b i : T)) S z)) ≤
      Fintype.card ι * ((S.card : ℝ) / Fintype.card G) := by
  refine expect_ind_le_of_trap G (fun b => ¬Avoid r b S z)
    (fun i _ => S.image (· - r i • z)) _ ?_ (fun _ _ => card_image_le)
  intro b hb
  unfold Avoid at hb
  push Not at hb
  obtain ⟨i, hi⟩ := hb
  exact ⟨i, fun _ _ => mem_image.mpr ⟨_, hi, add_sub_cancel_right ..⟩⟩

variable [Sites T]

public lemma prob_dirty (G : AddSubgroup T) [Fintype G]
    (r : ι → ℤ) (S : Finset T) (R : ℕ) (hr : ∀ i, |r i| ≤ R) :
    (𝔼 b : ι → G, ind (¬Clean r (fun i => (b i : T)) S)) ≤
      let n := Fintype.card ι
      n * (((n + (S.card : ℝ)) * (n * (2 * (R : ℝ))^2)) / Fintype.card G) := by
  let P : ι ⊕ S → ℤ := Sum.elim r (fun _ => 0)
  let d (f : ι → T) : ι ⊕ S → T := Sum.elim f Subtype.val
  let trap (i : ι) (f : ι → T) :=
    univ.biUnion fun ℓ =>
      univ.biUnion fun j =>
        (knots (P ℓ) (d f ℓ) (r j) (f j)).image
          (fun z => d f ℓ + P ℓ • z - r i • z)
  dsimp only
  norm_cast
  refine expect_ind_le_of_trap G (fun b => ¬Clean r b S) trap _ ?_ ?_
  · intro b hb
    have : ¬ ∀ ℓ, Separated (P ℓ) (d b ℓ) r b :=
      fun h => hb ⟨fun i => h (.inl i), fun s hs => h (.inr ⟨s,hs⟩)⟩
    simp only [Separated, Pairwise, disjoint_left] at this
    push Not at this
    obtain ⟨ℓ,i,j,hij,z,hi,hj⟩ := this
    refine ⟨i, fun f hf => mem_biUnion.mpr ⟨ℓ, mem_univ _, mem_biUnion.mpr
      ⟨j, mem_univ _, mem_image.mpr ⟨z, ?_⟩⟩⟩⟩
    have hd : d b ℓ = d f ℓ := by
      cases ℓ with
      | inl k =>
        refine hf k ?_
        rintro rfl
        simp [P, knots_self] at hi
      | inr => rfl
    rw [← hd, ← hf _ hij.symm, eq_of_knot hi]
    exact ⟨hj, add_sub_cancel_right ..⟩
  · intro i f
    rw [← card_univ, ← show #(univ (α := ι ⊕ S)) = #(univ (α := ι)) + S.card by simp]
    refine card_biUnion_le_card_mul _ _ _ fun ℓ _ =>
      card_biUnion_le_card_mul _ _ _ fun j _ => card_image_le.trans ?_
    rw [← Int.ofNat_le, card_knots]
    push_cast
    apply sq_le_sq.mpr
    have hP : |P ℓ| ≤ R := by cases ℓ <;> simp [P, hr]
    linarith [hr j, abs_sub (P ℓ) (r j), le_abs_self (2 * (R : ℤ))]

end OAI.NumberTheory.BSD.C11.D.Surface
