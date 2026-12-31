module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract.Defs

/-!
# Signed orbits and Walsh cubes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract

open Finset

variable {d : ℕ}

def weight (s : Bits d) : ℝ := ∑ j, sign (s j)

lemma abs_weight (s : Bits d) : |weight s| ≤ d := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  have h : ∀ b, |sign b| = 1 := by intro b; cases b <;> simp [sign]
  simp [h]

def shift (b : Bits d) : Equiv.Perm (Bits d) where
  toFun s j := b j == s j
  invFun s j := b j == s j
  left_inv s := by ext j; change ((b j == (b j == s j)) = s j); cases b j <;> cases s j <;> rfl
  right_inv s := by ext j; change ((b j == (b j == s j)) = s j); cases b j <;> cases s j <;> rfl

lemma shift_comm (b s : Bits d) : shift b s = shift s b := by
  funext j
  change (b j == _) = (s j == _)
  cases b j <;> cases s j <;> rfl

lemma sign_shift (b s : Bits d) (j) : sign (shift b s j) = sign (b j) * sign (s j) := by
  change sign (b j == _) = _
  cases b j <;> cases s j <;> simp [sign]

lemma weight_shift (b s : Bits d) :
    weight (shift b s) = ∑ j, sign (b j) * sign (s j) := by simp [weight, sign_shift]

private lemma flip (j : Fin d) :
    ∃ e : Equiv.Perm (Bits d), ∀ s, sign (e s j) = -sign (s j) ∧
      weight (e s) = weight s - 2*sign (s j) := by
  refine ⟨shift (fun k => k != j), fun s => ⟨by rw [sign_shift]; cases s j <;> simp [sign], ?_⟩⟩
  rw [weight_shift]
  have h : ∀ k, sign (k != j) * sign (s k) =
      sign (s k) - if k = j then 2*sign (s j) else 0 := by
    intro k
    by_cases h : k = j
    · subst k; simp only [bne_self_eq_false, ite_eq_left]; change -1 * _ = _; ring
    · simp [h, sign]
  simp [h, weight, sum_sub_distrib]

private def clamp (u z : ℝ) := max (-(u + 2)) (min z (u + 2))

private lemma clamp_diff {u : ℝ} (hu : 0 ≤ u) (z : ℝ) (b : Bool) :
    2 * (u - |z|) ≤ u * (sign b * clamp u z + (-sign b) * clamp u (z - 2*sign b)) := by
  rcases le_total |z| u with h|h
  · have hc {t} (ht : |t| ≤ u+2) : clamp u t = t := by
      rw [clamp, min_eq_left (abs_le.mp ht).2, max_eq_right (abs_le.mp ht).1]
    have h' : |z - 2*sign b| ≤ u+2 := by
      refine (abs_sub ..).trans (add_le_add h ?_)
      cases b <;> simp [sign]
    rw [hc (by linarith), hc h']
    cases b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> linarith [abs_nonneg z]
  · have hm : Monotone (clamp u) := by
      intro x y h; exact max_le_max_left _ (min_le_min_right _ h)
    refine (show _ ≤ (0:ℝ) by linarith).trans (mul_nonneg hu ?_)
    cases b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte]
    · linarith [hm (show z ≤ z - 2 * -1 by linarith)]
    · linarith [hm (show z - 2 * 1 ≤ z by linarith)]

private lemma clamped (j : Fin d) {u : ℝ} (hu : 0 ≤ u) :
    (∑ s : Bits d, (u - |weight s|)) ≤ u * ∑ s : Bits d, sign (s j) * clamp u (weight s) := by
  obtain ⟨e,h⟩ := flip j
  let f := fun s : Bits d => sign (s j) * clamp u (weight s)
  have hs (s : Bits d) : 2*(u - |weight s|) ≤ u * (f s + f (e s)) := by
    simpa only [f, (h s).1, (h s).2] using clamp_diff hu (weight s) (s j)
  have hsum := sum_le_sum (s := univ) fun s _ => hs s
  rw [← mul_sum, ← mul_sum, sum_add_distrib, Equiv.sum_comp e] at hsum
  change _ ≤ u * ∑ s, f s
  linarith

/-- A crude Khintchine estimate via summation by parts against a clamped ramp. -/
lemma weight_sum (hd : 0 < d) : (Fintype.card (Bits d) : ℝ) * √(d : ℝ) ≤
    4 * ∑ s : Bits d, |weight s| := by
  let u := √(d : ℝ)
  have hu : 1 ≤ u := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d from hd))
  have hu0 : 0 ≤ u := by linarith
  have huu : u^2 = d := Real.sq_sqrt (by positivity)
  have hs := sum_le_sum (s := univ) fun (j : Fin d) _ => clamped j hu0
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, sum_comm,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sum] at hs
  have ht : (d : ℝ) * ((Fintype.card (Bits d) : ℝ) * u - ∑ s : Bits d, |weight s|) ≤
      3 * d * (∑ s : Bits d, |weight s|) := by
    rw [mul_sum (a := 3 * (d : ℝ))]
    refine hs.trans (sum_le_sum fun s _ => ?_)
    rw [← sum_mul]
    calc
      _ ≤ u * (|weight s| * |clamp u (weight s)|) := by
        gcongr 1
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ u * (|weight s| * (3*u)) := by
        gcongr
        exact abs_le.mpr ⟨le_max_of_le_left (by linarith),
          max_le (by linarith) (min_le_of_right_le (by linarith))⟩
      _ = _ := by rw [← huu]; ring
  change _ * u ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  linarith

lemma seminorm_sum {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (p : Seminorm ℝ X) (s : Finset ι) (f : ι → X) : p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (map_add_le_add ..).trans (by gcongr)

variable {G E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : G → E → E} {W : Set E} {C : ℝ} {q : Seminorm ℝ (Bits d → E)}

/-- The whole signed permutation orbit controls a Walsh coordinate. -/
lemma Family.walsh (h : Family T W C q) (y : E) (j : Fin d) :
    √(d : ℝ) * q (fun i => sign (i j) • y) ≤ 4 * q (fun i => weight i • y) := by
  let x : Bits d → E := fun i => sign (i j) • y
  let L : ℝ := ∑ s : Bits d, |weight s|
  have hl : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  let f : Bits d → Bits d → E := fun s i => |weight (shift s i)| • x i
  have hf (s : Bits d) : q (f s) = q (fun i => weight i • y) := by
    refine Eq.trans (congrArg q ?_) (h.symm (shift s)
      (fun i => if weight (shift s i) < 0 then !(i j) else i j) weight y)
    funext i
    dsimp only [f, x]
    rw [smul_smul, mul_comm]
    split
    · rename_i hneg; rw [abs_of_neg hneg]; cases i j <;> simp [sign]
    · rename_i hp; rw [abs_of_nonneg (not_lt.mp hp)]
  have hfx : ∑ s, f s = L • x := by
    funext i
    rw [Finset.sum_apply, Pi.smul_apply]
    dsimp only [f]
    rw [← sum_smul]
    simp_rw [shift_comm _ i]
    rw [Equiv.sum_comp (shift i) (fun s => |weight s|)]
  have hs := seminorm_sum q univ f
  simp only [hfx, map_smul_eq_mul, Real.norm_of_nonneg hl, hf, sum_const,
    card_univ, nsmul_eq_mul] at hs
  have hN : (0:ℝ) < Fintype.card (Bits d) := by exact_mod_cast (Fintype.card_pos (α := Bits d))
  apply le_of_mul_le_mul_left _ hN
  rw [← mul_assoc]
  have hd : 0 < d := Fin.pos j
  refine (mul_le_mul_of_nonneg_right (weight_sum hd) (apply_nonneg ..)).trans ?_
  change 4 * L * q x ≤ _
  linarith

lemma Family.lower (h : Family T W C q) {y : E} (hy : y ∈ W) :
    d ≤ q (fun i => weight i • y) := by
  let i : Bits d := fun _ => true
  let x : Bits d → E := fun s => weight s • y
  let z : Bits d → E := fun s => (sign (s == i) * weight s) • y
  have hz : q z = q x := h.symm 1 _ _ _
  have hx : x + z = (2*(d:ℝ)) • Pi.single i y := by
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, x, z]
    by_cases hs : s = i
    · subst s; simp [weight, i, sign, two_mul, add_smul]
    · simp [hs, sign]
  have ha := map_add_le_add q x z
  rw [hz, hx, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at ha
  change _ ≤ q x
  nlinarith [(h.unit y hy i).1, show 0 ≤ (d:ℝ) by positivity]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract
