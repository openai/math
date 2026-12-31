module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Rank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Layers
import Mathlib.Tactic.Linarith

/-!
# Interpolation on a diagonally dominant grid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X Y : B.N}
local notation "R" => B.R.active.wr

local notation "Δ" => B.W.Delay
local notation "K" => B.W.coeff
local notation "rk" => B.W.crk
local notation "ρ" => B.W.rank

variable [B.Central] {ι : Type} {A C : B.N}

/-- A grid with one row and column per sample. The diagonal fills
depth `t` and the off-diagonal is later. -/
structure Grid (col : ι → B.W.Mat C A) (row : ι → B.W.Mat A C)
    (s : Finset ι) (t d : ℝ) : Prop where
  nonneg : 0 ≤ t
  diag : ∀ i ∈ s, ∃ f : B.W.Mat C C,
    K (col i ≫ₐ row i) d = K (f ≫ₐ B.W.scalar t C) d ∧ (K f d).Epic
  off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ r, t < r ∧ Δ (col i ≫ₐ row j) r

private lemma uniform {P : ι → ℝ → Prop} (s : Finset ι)
    (h : ∀ i ∈ s, ∃ u : ℝ, 0 < u ∧ ∀ δ, δ ≤ u → P i δ) :
    ∃ u : ℝ, 0 < u ∧ ∀ δ, δ ≤ u → ∀ i ∈ s, P i δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨v,hv,ve⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨w,hw,we⟩ := ih (fun i hi => h _ (Finset.mem_insert_of_mem hi))
    refine ⟨_, lt_min hv hw, fun δ hδ j hj => ?_⟩
    rw [le_min_iff] at hδ
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ve δ hδ.1
    · exact we δ hδ.2 _ hj

namespace Grid
variable {col : ι → B.W.Mat C A} {row : ι → B.W.Mat A C}
    {s : Finset ι} {t d : ℝ}

private lemma margin (h : Grid col row s t d) :
    ∃ δ, 0 < δ ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Δ (col i ≫ₐ row j) (t+δ) := by
  let p i δ := ∀ j ∈ s, i ≠ j → Δ (col i ≫ₐ row j) (t+δ)
  suffices ∃ u : ℝ, 0 < u ∧ ∀ δ, δ ≤ u → ∀ i ∈ s, p i δ by
    obtain ⟨u,hu,e⟩ := this
    exact ⟨u,hu,e _ le_rfl⟩
  apply uniform
  intro i hi
  refine uniform (P := fun j δ => i ≠ j → Δ (col i ≫ₐ row j) (t+δ)) s ?_
  intro j hj
  by_cases ne : i = j
  · exact ⟨1,one_pos,fun _ _ l => (l ne).elim⟩
  obtain ⟨r,hr,late⟩ := h.off _ hi _ hj ne
  exact ⟨_,sub_pos.mpr hr, fun _ hδ _ => late.mono (by linarith)⟩

lemma diagonal (h : Grid col row s t d) (X : B.N) :
    Diagonal (fun i => K (R (col i) X) d) (fun j => K (R (row j) X) d) s t d where
  nonneg := h.nonneg
  killed z hz := (B.W.period_scalar z _).delay.mono hz
  diag i hi := by
    obtain ⟨f,e,ep⟩ := h.diag i hi
    rw [← B.W.coeff_seq, ← Active.wr_seq, coeff_shift e X, Active.wr_seq,
      B.scalar_wr, B.W.coeff_seq, (epi_shift ep X).range_seq, B.W.coeff_scalar]
  margin := by
    obtain ⟨δ,hδ,e⟩ := h.margin
    refine ⟨δ,hδ,fun i hi j hj ne => ?_⟩
    rw [← B.W.coeff_seq, ← Active.wr_seq, tau_range]
    exact (dWr (e i hi j hj ne) X).range_le d

private lemma budget (h : Grid col row s t d) (X : B.N) :
    len B.C (B.W.eval d (A ⊗ₒ X)) -
      s.card * (len B.C).rk (tau t (B.W.eval d (C ⊗ₒ X))) ≤
    (max d 0 * ρ A - s.card * ((max d 0 - t)*ρ C)) * ρ X := by
  rw [← B.W.coeff_scalar, ← Wires.crk, mass_shift, B.W.len_eval]
  have e := crk_reach h.nonneg (B.W.period_scalar t (C ⊗ₒ X)).reaches d
  rw [B.R.rank_tensor] at e
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg s.card)]

lemma estimate (h : Grid col row s t d)
    (f : B.W.Mat (A ⊗ₒ X) (A ⊗ₒ Y))
    (g : ι → B.W.Mat (C ⊗ₒ X) (C ⊗ₒ Y))
    (comm : ∀ i ∈ s, ∀ j ∈ s,
      K (R (col i) X ≫ₐ f ≫ₐ R (row j) Y) d =
        K (R (col i) X ≫ₐ R (row j) X ≫ₐ g j) d) :
    rk d f ≤ ∑ j ∈ s, rk d (g j) +
      (max d 0 * ρ A - s.card * ((max d 0 - t)*ρ C)) * (ρ X + ρ Y) := by
  simp only [B.W.coeff_seq] at comm
  have e := interpolate (c := fun i => K (R (col i) X) d)
    (r := fun j => K (R (row j) X) d)
    (fun j => K (R (row j) Y) d) (K f d) (fun j => K (g j) d) comm
  rw [mul_add]
  exact e.trans (add_le_add_right (add_le_add
    ((h.diagonal X).loss.1.trans (h.budget X))
    ((h.diagonal Y).loss.2.trans (h.budget Y))) _)

end Grid

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
