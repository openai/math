module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Iterate

/-! Smooth box prices by Kirszbraun extension. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Box

open Finset

variable {n b : ℕ}

lemma two_cells {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℝ) (x y : ι) :
    (∑ i : ι, dist (if i = x then a else 0) (if i = y then a else 0) ^ 2)
      = if x ≠ y then 2 * a ^ 2 else 0 := by
  by_cases e : x = y
  · simp [e]
  rw [ite_eq_left e, two_mul]
  calc
    _ = ∑ i : ι, ((if i = x then a ^ 2 else 0) + if i = y then a ^ 2 else 0) := by
      refine sum_congr rfl (fun i _ => ?_)
      split_ifs with h t t
      · exact (e (h.symm.trans t)).elim
      · simp
      · simp
      · simp
    _ = _ := by simp [sum_add_distrib]

/-- Coordinates for one-hot symbols and word spikes. -/
abbrev Pins (n b : ℕ) := (Fin n × Symbol b) ⊕ Word n b

/-- Ambient space of the spiked placement. -/
abbrev Wheel (n b : ℕ) := EuclideanSpace ℝ (Pins n b)

/-- Placement by concatenated one-hot symbols plus orthogonal spike per word. -/
def loc (c t : ℝ) (x : Word n b) : Wheel n b :=
  WithLp.toLp 2 (Sum.elim
    (fun ij => if ij.2 = x ij.1 then Real.sqrt (c / 2) else 0)
    (fun i => if i = x then t else 0))

lemma loc_sq {c : ℝ} (c0 : 0 ≤ c) (t : ℝ) (x y : Word n b) :
    dist (loc c t x) (loc c t y) ^ 2 = c * H x y + if x ≠ y then 2 * t ^ 2 else 0 := by
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [loc, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, two_cells,
    Real.sq_sqrt (by positivity : 0 ≤ c / 2)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, H, hammingDist]
  ring

lemma loc_one (c : ℝ) (x : Word n b) : dist (loc c 1 x) (loc c 0 x) = 1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_sum_type]
  simp [loc]

variable [Laws]

/-- Transfer to a smooth price: distances dominated by spiked placement; extend to unspiked
sites by Kirsz. -/
lemma polish (p : Price ℚ (Word n b)) {A : ℝ}
    (hop_cap : ∀ x y, hop p x y ≤ A ^ 2 / n * H x y + 1) :
    ∃ q : Price ℚ (Word n b), Smooth A q ∧
      ∀ x y, p.d x y ≤ q.d x y + 2 := by
  let c := A ^ 2 / n
  have c0 : 0 ≤ c := by unfold c; positivity
  let f : Word n b ⊕ Word n b → Wheel n b := Sum.elim (loc c 1) (loc c 0)
  have cap (x y) : p.d x y ≤ dist (f (.inl x)) (f (.inl y)) := by
    by_cases e : x = y
    · rw [e, d_self]; exact dist_nonneg
    apply le_of_sq_le_sq _ dist_nonneg
    apply (hop_cap x y).trans
    simp only [f, Sum.elim_inl, loc_sq c0, ite_eq_left e]
    exact add_le_add le_rfl (by norm_num)
  obtain ⟨q, d, h⟩ := kirsz p f Sum.inl Sum.inl_injective cap
  refine ⟨q.pull Sum.inr, fun x y => ?_, fun x y => ?_⟩
  · rw [hop, Price.d_pull]
    apply (pow_le_pow_left₀ (d_nn ..) (h ..) 2).trans
    simp [f, loc_sq c0, c]
  · have ok x : q.d (.inl x) (.inr x) ≤ 1 := (h ..).trans_eq (loc_one c x)
    rw [Price.d_pull, ← d]
    linarith [d_rect q (.inl x) (.inr x) (.inr y) (.inl y),
      d_comm q (.inr y) (.inl y), ok x, ok y]

omit [Laws] in
lemma walk (r m : ℕ) (cover : n ≤ r * m) {x : Word n b}
    {P : ℕ → Word n b → Prop} (base : P 0 x)
    (step : ∀ i y, P i y → ∀ a : Ports n b m, P (i + 1) (y + a.val)) (y : Word n b) :
    P r y := by
  have h i z (w : wt z ≤ i * m) : P i (x + z) := by
    induction i generalizing z with
    | zero =>
      have : z = 0 := by simpa [wt_eq, H] using w
      simpa [this]
    | succ i ih =>
      rw [Nat.succ_mul] at w
      obtain ⟨u, v, uw, vw, rfl⟩ := cut z w
      rw [← add_assoc]
      exact step _ _ (ih _ uw) ⟨_, vw⟩
  exact add_neg_cancel_left x y ▸ h r (-x + y) ((max_wt _).trans cover)

/-- Initial rough bound, within adjacency by edge cap and otherwise by diameter. -/
lemma prepay (p : Price ℚ (Word n b)) (r m : ℕ) (rp : 0 < r)
    (cover : n ≤ r * m)
    (step : ∀ x (a : Ports n b m), p.d x (x + a.val) ≤ 1) (x y) :
    hop p x y ≤ ((r : ℝ) ^ 2) ^ 2 / n * H x y + 1 := by
  by_cases near : H x y ≤ m
  · obtain ⟨a, rfl⟩ : ∃ a, x + a = y := ⟨_, add_neg_cancel_left x y⟩
    rw [H_step] at near
    apply (pow_le_pow_left₀ (d_nn ..) (step x ⟨a, near⟩) 2).trans
    rw [one_pow]
    exact le_add_of_nonneg_left (by positivity)
  have diam : p.d x y ≤ r :=
    walk r m cover (x := x) (P := fun i y => p.d x y ≤ i)
      (by simp [d_self]) (fun _ z hz a => by
        rw [Nat.cast_add, Nat.cast_one]
        exact (d_tri p x z _).trans (add_le_add hz (step z a))) y
  have far := Nat.lt_of_not_ge near
  have np : 0 < n := (Nat.zero_le m).trans_lt (far.trans_le (max_h ..))
  apply (pow_le_pow_left₀ (d_nn ..) diam 2).trans
  apply le_add_of_le_of_nonneg _ zero_le_one
  field_simp
  exact_mod_cast cover.trans (Nat.mul_le_mul (by nlinarith) far.le)

end Box
end OAI.NumberTheory.HeckeWeil.Flats.Euc
