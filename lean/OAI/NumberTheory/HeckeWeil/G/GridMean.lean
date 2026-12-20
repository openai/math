module
public import OAI.NumberTheory.HeckeWeil.G.Needle
public import OAI.NumberTheory.HeckeWeil.G.CrossGrid
public import OAI.NumberTheory.HeckeWeil.G.Replicate

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Screen

open AR Web
open Dup (Pad)

variable {F : Frame} {A B : F} {W : Web F} [Lat W] [Conic W]

/-- Scaled barycenter of grid events. -/
def average (x : W A) (y : W B) (b : Bool) (n : ℕ) :=
  dil n (bar (fun i : Fin n × Fin n => event b (pin x i.1) (pin y i.2)))

/-- Scaled barycenter of predictors. -/
def prediction (x : W A) (y : W B) (b : Bool) (n : ℕ) :=
  dil n (bar (fun i : Fin n × Fin n => fit b (pin x i.1) (pin y i.2)))

lemma prediction_eq (x : W A) (y : W B) (b : Bool) (n : ℕ) [NeZero n] :
    (powRecode F n).zip A B ▷ᵍ prediction x y b n = powPt (fit b x y) n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [prediction, fit, len_pin]
  rw [← (shift_isometry _).map_bar, bar_ten, ← dil_bar, ← dil_bar,
    bar_fst (pin x), bar_snd (pin y), bar_pin, bar_pin, dil_shift hn.le, ← ten_dil,
    dil_comm n (rateAt b (len y)), dil_comm n (rateAt b (len x))]
  simp only [← powPt_dil, dil_inv_dil hn]
  rw [powPt_shift, powPt_ten, Lat.act_shift]

variable [AllTight W] [TrivialCenter W] {x : W A} {y : W B} {n : ℕ}

lemma cells (hx : IsInd x) (hy : IsInd y) (n : ℕ) :
    ∃ S, MaxFlat S ∧ ∀ i j : Fin n, Cell S (pin x i) (pin y j) := by
  obtain ⟨_, hs, hi⟩ := pin_flat x n
  obtain ⟨_, ht, hj⟩ := pin_flat y n
  obtain ⟨S, hsub, hS⟩ := (ten_flat hs ht).exists_max
  refine ⟨S, hS, fun i j =>
    ⟨hS, Pad.flow_ind _ hx, Pad.flow_ind _ hy,
      hsub ⟨_, hi i, _, ht.zero_mem, rfl⟩, hsub ⟨_, hs.zero_mem, _, hj j, rfl⟩⟩⟩

lemma centered_pin (hx : IsInd x) (i j : Fin n) :
    pair (pin x i) (pin x j) - len (pin x i) * len (pin x j) =
      if i = j then len x - (len x) ^ 2 else 0 := by
  rw [len_pin, len_pin]; split
  · subst j; rw [pin, Pad.pair_flow, hx.pair_len hx, inf_idem, sq]
  · rw [pair_pin _ _ _ ‹_›, sq, sub_self]

lemma avg_error (hx : IsInd x) (hy : IsInd y) (b : Bool) (n : ℕ) [NeZero n] :
    dist ((powRecode F n).zip A B ▷ᵍ average x y b n) (powPt (fit b x y) n) =
      Real.sqrt ((len x - (len x) ^ 2) * (len y - (len y) ^ 2)) := by
  obtain ⟨S, hS, h⟩ := cells hx hy n
  rw [← Real.sqrt_sq dist_nonneg, ← prediction_eq, dist_act, average, prediction,
    dist_dil (by positivity), mul_pow]
  congr 1
  rw [dist_sq_bar hS (fun i => (h _ _).mem_event b) (fun i => (h _ _).mem_fit b)
    ((len x - (len x) ^ 2) * (len y - (len y) ^ 2))]
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [← sq, mul_div_cancel₀ _ (by positivity)]
  intro i j
  rw [(h _ _).orth (h ..), centered_pin hx, centered_pin hy]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [Prod.ext_iff, h₁, h₂]

end OAI.NumberTheory.HeckeWeil.G.Screen
