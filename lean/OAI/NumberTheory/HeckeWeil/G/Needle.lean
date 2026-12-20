module
public import OAI.NumberTheory.HeckeWeil.G.ArrayBar
public import OAI.NumberTheory.HeckeWeil.G.Padding

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Screen

open AR Web
open Dup (Pad)
open scoped unitInterval

variable {F : Frame} {A : F} {W : Web F} {n : ℕ}

/-- One register in a row of identical registers. -/
def needle (A : F) : {n : ℕ} → Fin n → Pad A (powReg A n)
  | 0 => Fin.elim0
  | n + 1 => Fin.cases (Pad.left A (powReg A n))
      (fun i => (needle A i).trans (Pad.right A (powReg A n)))

/-- Cylinder point in one slot of a repeated register. -/
def pin (x : W A) (i : Fin n) := (needle A i).flow x

lemma pin_zero (x : W A) (n : ℕ) :
    pin x (0 : Fin (n + 1)) = x ⊗ᵍ W.o (powReg A n) :=
  Pad.flow_left ..

lemma pin_succ (x : W A) (i : Fin n) :
    pin x i.succ = W.o A ⊗ᵍ pin x i := by
  rw [pin, needle]
  simp only []
  rw [Fin.cases_succ, Pad.flow_trans, Pad.flow_right]; rfl

variable [Lat W]

lemma len_pin (x : W A) (i : Fin n) : len (pin x i) = len x := Pad.len_flow ..

lemma pair_pin [TrivialCenter W] (x : W A) (i j : Fin n) (hij : i ≠ j) :
    pair (pin x i) (pin x j) = (len x) ^ 2 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rw [pin_zero, pin_succ, pair_ten]; simp [o, len_pin, sq]
    · rw [pin_zero, pin_succ, pair_ten]; simp [o, len_pin, sq]
    · rw [pin_succ, pin_succ, pair_ten, ih _ _ (mt (congrArg Fin.succ) hij)]
      simp [o]

variable [Conic W]

lemma pin_flat [TrivialCenter W] (x : W A) (n : ℕ) :
    ∃ S, ConeFlat S ∧ ∀ i : Fin n, pin x i ∈ S := by
  induction n with
  | zero => exact ⟨_, coneFlat_zero, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨S, hs, hx, -⟩ := exists_maxFlat_pair x x
    obtain ⟨T, ht, hm⟩ := ih
    refine ⟨_, ten_flat hs.flat ht, fun i => ?_⟩
    cases i using Fin.cases
    · exact ⟨_, hx, _, ht.zero_mem, (pin_zero _ _).symm⟩
    · exact ⟨_, hs.flat.zero_mem, _, hm _, (pin_succ _ _).symm⟩

omit [Lat W] [Conic W] in
/-- Variable tensor power. -/
def row : {n : ℕ} → (Fin n → W A) → W (powReg A n)
  | 0, _ => 0
  | _ + 1, x => x 0 ⊗ᵍ row (fun i => x i.succ)

omit [Lat W] [Conic W] in
lemma row_zero : row (fun _ : Fin n => W.o A) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row, ih]; exact W.ten_zero ..

omit [Lat W] [Conic W] in
lemma pin_row (x : W A) (i : Fin n) :
    pin x i = row (fun j => if i = j then x else 0) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases
    · rw [pin_zero, row]
      simp only [Ne.symm (Fin.succ_ne_zero _), ↓reduceIte]
      rw [row_zero]
    · rw [pin_succ, ih, row]
      simp [o]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Conic W] in
lemma bar_row (x : ι → Fin n → W A) (z : W A)
    (h : ∀ j, bar (fun i => x i j) = z) :
    bar (fun i => row (x i)) = powPt z n := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    simp only [row]
    rw [bar_ten, h, ih _ (fun j => h j.succ), powPt_succ]

lemma bar_pin [NeZero n] (x : W A) :
    bar (fun i : Fin n => pin x i) = powPt (dil (n : ℝ)⁻¹ x) n := by
  simp only [pin_row]
  apply bar_row
  intro j
  let t : I := ⟨(n : ℝ)⁻¹, by positivity,
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))⟩
  have h := bar_chord 0 x (fun i => if i = j then 1 else 0) t (by
    rw [Fintype.expect_eq_sum_div_card]; simp [apply_ite, t])
  simp only [apply_ite (chord 0 x), chord_zero, chord_one] at h
  rw [h, chord_zero_left]

section
variable {κ Z : Type*} [Fintype κ] [Nonempty κ] [Cat Z]

omit [Nonempty ι] in
lemma bar_fst (x : ι → Z) : bar (fun i : ι × κ => x i.1) = bar x := by
  apply bar_eq_of_test
  intro f; rw [← Finset.univ_product_univ, Finset.expect_product]; simp

omit [Nonempty κ] in
lemma bar_snd (x : κ → Z) : bar (fun i : ι × κ => x i.2) = bar x := by
  apply bar_eq_of_test
  intro f; rw [← Finset.univ_product_univ, Finset.expect_product]; simp

end

end OAI.NumberTheory.HeckeWeil.G.Screen
