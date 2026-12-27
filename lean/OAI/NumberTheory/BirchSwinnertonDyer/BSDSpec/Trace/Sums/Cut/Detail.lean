module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Sampling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.PowerLog

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

namespace Cut

open scoped BSD.H.Restrict

/-! ### Balancing the estimates at one scale -/

variable {p Z β X Y W s z k : ℝ}

def term (X Y p : ℝ) := X^(-(1/2:ℝ)) * Y^((p-2)/2)

lemma term_pos (hX : 0 < X) (hY : 0 < Y) (p : ℝ) : 0 < term X Y p := by
  unfold term; positivity

lemma term_width (hX : 0 < X) (hY : 0 < Y) (Z β : ℝ) :
    √(H Y β) * term X Y (P Z - 1) = term X Y (U Z β) := by
  unfold term H U
  powerlog; ring

private lemma balance (hp : 2 ≤ p) (hX : 0 < X) (hY : 0 < Y) :
    min (1/Y) (term X Y p) ≤ X^(-1/p) := by
  have hp0 : 0 < p := by linarith
  unfold term
  rcases le_total Y (X^(1/p)) with h|h
  · refine (min_le_right ..).trans ?_
    calc
      _ ≤ X^(-(1/2:ℝ)) * (X^(1/p))^((p-2)/2) := by gcongr
      _ = _ := by powerlog; field_simp; ring
  · refine (min_le_left ..).trans ?_
    powerlog h ⊢
    linear_combination h

private lemma segment {a b l r y t : ℝ} (hl : l ≤ y) (hr : y ≤ r)
    (h₁ : a + b*l ≤ t) (h₂ : a + b*r ≤ t) :
    a + b*y ≤ t := by
  rcases le_total 0 b with hb|hb
  · exact le_trans (by gcongr) h₂
  · exact (add_le_add le_rfl (mul_le_mul_of_nonpos_left hl hb)).trans h₁

private lemma breaks {x y : ℝ} (hr : Range Z β) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 2 ≤ s)
    (h₀ : s*z ≤ -s/2*x + ((s-2)*((U Z β-2)/2) + P Z - 3)*y)
    (h₁ : s*z ≤ -x + (P Z - 1 - s)*y)
    (h₂ : z ≤ -y) : z ≤ -gamma Z β s * x := by
  have hs0 : 0 < s := by linarith
  have hp : 0 < P Z - 1 := by linarith [hr.two_P]
  have hu : 0 < U Z β := by linarith [hr.two_U]
  generalize hg : gamma Z β s = e
  obtain ⟨ha,hb,hc⟩ :
      e ≤ 1/2 ∧ e ≤ (1+(1-β)/s)/U Z β ∧ e ≤ 1/(P Z - 1) := by
    simpa only [gamma,le_min_iff] using hg.ge
  have hi : -x + (P Z - 1 - s)*(x/U Z β) ≤ s*(-e*x) := by
    calc
      _ = s*(-((1+(1-β)/s)/U Z β)*x) := by field_simp; unfold U; ring
      _ ≤ _ := by gcongr
  rcases le_total y (x/U Z β) with hl|hl
  · apply (mul_le_mul_iff_right₀ hs0).mp
    refine h₀.trans (segment hy hl ?_ ?_)
    · linear_combination s*x*ha
    · exact le_trans (by apply le_of_eq; field_simp; ring) hi
  rcases le_total y (x/(P Z - 1)) with hm|hm
  · apply (mul_le_mul_iff_right₀ hs0).mp
    refine h₁.trans (segment hl hm hi ?_)
    calc
      _ = s*(-(1/(P Z - 1))*x) := by field_simp; ring
      _ ≤ _ := by gcongr
  · linear_combination h₂ + hm + x*hc

private lemma balance_moment (hr : Range Z β)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hs : 2 ≤ s) (hW : 0 < W)
    (h₀ : z^s ≤ (W * term X Y (U Z β))^(s-2) * (W * term X Y (P Z - 1))^2)
    (h₁ : z^s ≤ (W/Y)^(s-2) * (W * term X Y (P Z - 1))^2)
    (h₂ : z ≤ W/Y) : z ≤ W * X ^ (-gamma Z β s) := by
  rcases le_or_gt z 0 with hz|hz
  · exact hz.trans (by positivity)
  unfold term at h₀ h₁
  powerlog h₀ h₁ h₂ ⊢
  rw [← sub_le_iff_le_add']
  apply breaks hr (log_nonneg hX) (log_nonneg hY) hs
  · linear_combination h₀
  · linear_combination h₁
  · linear_combination h₂

private lemma budget_eq (Z β X k : ℝ) :
    oscBudget Z β X k = term X k (P Z - 1) + X ^ (-1 / (P Z - 1)) + (k*X) ^ (-1 / U Z β) := by
  unfold oscBudget term
  rw [show P Z - 1 - 2 = P Z - 3 by ring]

private lemma balance_low (hr : Range Z β) (hX : 0 < X) (hY : 0 < Y) (hk : Y ≤ k) :
    Y/k * term X Y (P Z - 1) ≤ oscBudget Z β X k := by
  have hk0 := hY.trans_le hk
  rw [budget_eq]
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (by positivity)) (by positivity)
  unfold term
  have hp : 0 ≤ (P Z - 1) := by linarith [hr.two_P]
  powerlog hk ⊢
  linear_combination (P Z - 1) / 2 * hk

private lemma combine_min {x a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : min x a ≤ u) (hb : min x b ≤ v) :
    min x (a+b) ≤ u + v := by
  rcases min_le_iff.mp ha with h|h
  · exact (min_le_left ..).trans (h.trans (le_add_of_nonneg_right hv))
  rcases min_le_iff.mp hb with i|i
  · exact (min_le_left ..).trans (i.trans (le_add_of_nonneg_left hu))
  exact (min_le_right ..).trans (add_le_add h i)

private lemma balance_high (hr : Range Z β) (hX : 0 < X) (hk : 0 < k) (hy : k ≤ Y) :
    min (1/Y) ((1 + √(H Y β)/√k) * term X Y (P Z - 1)) ≤ oscBudget Z β X k := by
  have hY := hk.trans_le hy
  have ht := term_pos hX hk (P Z - 1)
  rw [budget_eq, add_mul, one_mul, div_mul_eq_mul_div, term_width hX hY]
  apply combine_min (by positivity) (by positivity)
  · rcases le_total 2 (P Z - 1) with h|h
    · exact (balance h hX hY).trans (le_add_of_nonneg_left ht.le)
    refine (min_le_right ..).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    unfold term
    gcongr _ * ?_
    exact rpow_le_rpow_of_nonpos hk hy (by linarith)
  · have e : term X Y (U Z β) / √k = term (k*X) Y (U Z β) := by
      unfold term; powerlog; ring
    rw [e]
    exact balance hr.two_U (by positivity) hY

/-! ### Oscillation via subdivision -/

variable {g : ℝ → ℂ} {n : ℕ} {a b : Fin n → ℝ}

private lemma grid_piece {D : ℝ} (hD : 0 ≤ D)
    (ha : Grid n a b) (hg : Short g) {m : ℝ}
    (hs : Function.support g ⊆ Ioc m (m+D)) :
    size 2 (inc (hat g) a b) ≤ 20 * (√n + √D) * l2 g := by
  obtain ⟨l,r,hlr,hw,u,v⟩ := ha.cells
  have hn := ha.pos
  have e (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Icc (l i) (r i)) :
      size 2 (fun i => hat g (t i)) ≤ 5 * √(2*n + D) * l2 g := by
    rw [size_two]
    refine sample_hat (m := m) hg hD ?_ (by positivity) hlr hw ht
    intro x hx
    obtain ⟨lo,hi⟩ := hs hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold inc
  refine (size_sub _ _ (by norm_num)).trans ((add_le_add (e b v) (e a u)).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ l2_nonneg
  have m : √(2*n + D) ≤ 2*(√n + √D) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_sqrt hD, sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
      sqrt_nonneg D, sqrt_nonneg (n:ℝ)]
  linarith

lemma grid_pack {D C : ℝ} (hD : 0 < D)
    (ha : Grid n a b) (hg : Short g) (hp : Packs g D C) :
    size 2 (inc (hat g) a b) ≤ 20 * (√n + √D) * C := by
  obtain ⟨k,G,hG,hs,he,hsum⟩ := hp.split hg hD
  have e : inc (hat g) a b = fun i => ∑ j, inc (hat (G j)) a b i := by
    rw [he, hat_sum (fun j _ => (hG j).integrable)]
    funext i; rw [inc, ← Finset.sum_sub_distrib]; rfl
  rw [e]
  apply (size_sum _ (by norm_num) _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  obtain ⟨_,h⟩ := hs j
  exact grid_piece hD.le ha (hG j) h

lemma detail (hr : Range Z β) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hW : 0 < W)
    (hg : Short g) (hs : ∀ x ∈ Function.support g, |x| ≤ 2*Y)
    (hp : Packs g (H Y β) (W / 24 * term X Y (P Z - 1)))
    (hc : ∀ x, ‖hat g x‖ ≤ W/Y/2) :
    Strength Z β X (hat g) W := by
  have hx : 0 < X := by positivity
  have hy : 0 < Y := by positivity
  have hD : 0 < H Y β := by unfold H; positivity
  have ht := term_pos hx hy (P Z - 1)
  have htu := term_pos hx hy (U Z β)
  have hl := hp.l2_le hg hD
  have hw (x) : ‖hat g x‖ ≤ W * term X Y (U Z β) / 2 := by
    apply (hat_le g x).trans
    apply (hp.l1 hg hD).trans
    rw [mul_left_comm, term_width hx hy]; nlinarith
  refine ⟨hg.hat_contDiff.continuous.measurable,fun x => ?_,?_,?_,?_⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (balance hr.two_U hx hy) hW.le) (by positivity))
    rcases le_total (1/Y) (term X Y (U Z β)) with h|h
    · rw [min_eq_left h, ← div_eq_mul_one_div]
      exact hc x
    · rw [min_eq_right h]
      exact hw x
  · intro s hs' l r hlen
    have core (C) (hC : 0 ≤ C) (hb : ∀ x, ‖hat g x‖ ≤ C/2) :
        scalar s (hat g) (Ioc l r) ^ s ≤ C^(s-2) * (W * term X Y (P Z - 1))^2 := by
      apply (scalar_l2 hs' hg.hat_mem (fun x => (hb x).trans (half_le_self hC))).trans
      gcongr
      · exact l2_nonneg
      · apply hg.hat_l2_le.trans; nlinarith
    exact balance_moment hr hX hY hs' hW
      (core _ (by positivity) hw) (core _ (by positivity) hc)
      ((scalar_bound (by linarith) (by positivity) hlen (fun x _ => hc x)).trans
        (half_le_self (by positivity)))
  · intro n a b ha
    have hp0 := hr.two_P
    have hi := (pulse_disjoint ha hg hy hs).trans
      (mul_le_mul_of_nonneg_left hl (by positivity))
    have hp' : 0 < P Z := by linarith
    apply (rpow_le_rpow_iff size_nn (by positivity) hp').mp
    apply (size_sup (by norm_num) hp0 (inc_le hc)).trans
    apply (mul_le_mul_of_nonneg_left (rpow_le_rpow size_nn hi (by norm_num)) (by positivity)).trans
    apply le_of_eq
    unfold term
    powerlog
    field_simp; ring
  · intro n a b ha
    have hn : 0 < (n:ℝ) := by exact_mod_cast ha.pos
    rcases le_total Y (n:ℝ) with h|h
    · apply (pulse_grid ha hg hy hs).trans
      calc
        _ ≤ 24 * Y / √n * (W / 24 * term X Y (P Z - 1)) := by
          refine mul_le_mul (by gcongr; norm_num) hl l2_nonneg (by positivity)
        _ = √n * (W * (Y/n * term X Y (P Z - 1))) := by
          field_simp; rw [sq_sqrt hn.le]
        _ ≤ _ := by gcongr; exact balance_low hr hx hy h
    · rcases min_le_iff.mp (balance_high hr hx hn h) with h'|h'
      · apply (size_uniform (by positivity) (inc_le hc)).trans
        rw [div_eq_mul_one_div W]; gcongr
      · apply (grid_pack hD ha hg hp).trans
        calc
          _ ≤ 24 * (√n + √(H Y β)) * (W / 24 * term X Y (P Z - 1)) := by gcongr; norm_num
          _ = √n * (W * ((1+√(H Y β)/√n) * term X Y (P Z - 1))) := by field_simp
          _ ≤ _ := by gcongr

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
