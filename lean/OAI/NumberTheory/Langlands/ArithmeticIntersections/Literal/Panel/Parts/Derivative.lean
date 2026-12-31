module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Entry

/-!
# Local derivative rank for jet matrices

In addition to the low-rank **approximations** used for the interior
comparisons, obtain the exact rank-one observation for both types of
matrices (including transpose of pole). This uses `jet_shift`:
about origin x.z the variable jet of positive length n has derivative
supported on the last row, since for lower rows `Small.compare` gives
variation at most quadratic. Translate back: common output vector.

Local result on regions with the indicated guards. No global
meromorphic claim here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Parts

open Pin
variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p} {x : Pt P} {b : Pin p}

private lemma quadratic {f : Pt P → K} (hf : b.On x f) (a : K)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : Pin p, ∀ y, dist y x ≤ ‖b.a‖ * ‖t.a‖ → dist a (f y) ≤ C * ‖t.a‖^2) :
    b.coef x f 1 = 0 := by
  rw [coef]
  suffices h0 : diskCoeff (fun u => f (b.ball x u)) 1 = 0 by rw [h0, zero_div]
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε he => ?_
  have hp : 0 < C+1 := by positivity
  obtain ⟨t,ht⟩ := pin_small p (div_pos he hp)
  have hg : b.On x (fun y => f y - a) := hf.sub (on_const _)
  have bd := diskCoeff_radius hg t.lt_one (c := C * ‖t.a‖^2) (fun u hu => by
    rw [← dist_eq_norm,dist_comm]
    exact h t _ (by rw [dist_ball]; gcongr)) 1
  rw [diskCoeff_sub hf (on_const (x := x) (b := b) a),diskCoeff_const,
    ite_eq_right (by decide), sub_zero, pow_one, sq, ← mul_assoc] at bd
  rw [zero_add]
  exact ((mul_le_mul_iff_left₀ t.pos).mp bd).trans
    ((mul_le_mul_of_nonneg_right (by linarith : C ≤ C+1) t.pos.le).trans
      ((lt_div_iff₀' hp).mp ht).le)

section

variable {f : Pt P → Cp p} {G : Set (Pt P)} {M : ℝ} {E : Subfield (Cp p)}
    (h : Control G M E f) (g : Guard b G) (hx : x ∈ G)
include h g hx

private lemma moving (c : K) (n i : ℕ) :
    b.On x (fun y => b.jet y c n f i) := by
  have hb (u) : b.ball x u ∈ G := g hx (b.ball_mem ..)
  exact reg_jet (b.reg_ball x) (fun u => h.small g (hb u))
    (fun _ => h.reg disk_divides (b.reg_ball_at (b.reg_ball x) _)
      (fun u => g (hb u) (b.ball_mem ..))) c n i

private lemma zero {i n : ℕ} (hi : i < n) :
    b.coef x (fun y => b.jet y x.z (n+1) f i) 1 = 0 := by
  have hs := h.small g hx
  refine quadratic (moving h g hx ..) (b.coef x f i)
    (mul_nonneg hs.nonneg (pow_nonneg b.R_pos.le n)) ?_
  intro t y hd
  have hy := g hx (hd.trans (mul_le_of_le_one_right b.pos.le t.lt_one.le))
  exact (h.small g hy).compare hs.reg t ((dist_comm ..).trans_le hd) hi.le (by omega)

private lemma linear (n k : ℕ) :
    b.coef x (fun y => b.jet y 0 (n+1) f k) 1 =
      b.coef x (fun y => b.jet y x.z (n+1) f n) 1 * shiftCoeff (-x.z) n k := by
  rw [show (fun y => b.jet y 0 (n+1) f k) = _ from funext fun _ => b.jet_shift 0 x.z _ _,
    coef_sum (fun _ _ => (moving h g hx ..).mul (on_const _)),
    Finset.sum_eq_single_of_mem n (by simp)]
  · rw [coef_mul_const (moving h g hx ..),zero_sub]
  · intro i hi ne
    rw [Finset.mem_range] at hi
    rw [coef_mul_const (moving h g hx ..),zero h g hx (by omega),zero_mul]

end

/-- Take one column of the manuscript matrix of positive length.
(For pole, matrix transposed.) We give its entries analytically
on a disk around x and their linear coefficients. Rank at most one:
output vector independent of column. -/
theorem derivative (x : Pt P) (α β : K) (ha : α ≠ 0)
    (l : Letter P) (hx : x ∈ l.region) (i j n : ℕ) :
    ∃ (b : Pin p) (s : K), ∀ k, ∃ g : Pt P → K, b.On x g ∧
      (∀ y, dist y x ≤ ‖b.a‖ → Entry α β l i j (n+1) k y (g y)) ∧
      b.coef x g 1 = s * (shiftCoeff (-x.z) n k * α⁻¹ ^ k) := by
  obtain ⟨b,hb⟩ := pin_small p l.pos
  obtain ⟨_,hc⟩ := (l.control hb).exists
  have g := l.guard hb
  let f := l.entry b i j
  let w := weight α β l i j
  have h := hc i j
  refine ⟨b,b.coef x (fun y => b.jet y x.z (n+1) f n) 1 * w, fun k =>
    ⟨_,((moving h g hx 0 (n+1) k).mul (on_const w)).mul (on_const (α⁻¹ ^ k)),
      fun y hy => entry_jet ha hb (g hx hy),?_⟩⟩
  have hm := moving h g hx 0 (n+1) k
  rw [coef_mul_const (hm.mul (on_const w)),coef_mul_const hm, linear h g hx,
    mul_right_comm _ _ w, mul_assoc]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Parts
