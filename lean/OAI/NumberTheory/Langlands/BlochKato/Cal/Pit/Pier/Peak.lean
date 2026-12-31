module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Leap

/-!
# Travel peaks

Positive itinerary syntax. A peak center is
offset + count · stride + bias · radius.
This aligns all biased readings and prices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter

abbrev stride := wave 0.41

structure Peak where
  offset : ℝ
  count : ℕ
  bias : ℕ
  path : 0 < count + bias

namespace Peak

def far : Peak := ⟨0,0,1,by norm_num⟩
def low : Peak := ⟨0,1,0,by norm_num⟩
/-- Arc #i+1 from a medium center. -/
def onward (x : ℝ) (i : ℕ) : Peak := ⟨x,i+1,0,by omega⟩

/-- Extend a peak by n other steps. -/
def extend (P Q : Peak) (n : ℕ) : Peak :=
  ⟨P.offset+n*Q.offset,P.count+n*Q.count,P.bias+n*Q.bias,by have := P.path; omega⟩

abbrev joint (P Q) := extend P Q 1

variable (P : Peak) (μ : Mission)

def center (k : ℕ) := P.offset + P.count * stride k + P.bias * radius μ k

@[simp] lemma far_center (k) : far.center μ k = radius μ k := by simp [far,center]
@[simp] lemma low_center (k) : low.center μ k = stride k := by simp [low,center]

lemma onward_center (x i k) :
    (onward x i).center μ k = x + ↑(i+1) * stride k := by simp [onward,center]

lemma extend_center (Q n k) :
    (extend P Q n).center μ k = P.center μ k + n * Q.center μ k := by
  simp only [center,extend,Nat.cast_add,Nat.cast_mul]
  ring

lemma joint_center (Q k) :
    (joint P Q).center μ k = P.center μ k + Q.center μ k := by
  rw [joint,extend_center,Nat.cast_one,one_mul]

lemma radius_bounds (k) :
    2 * wave 0.85 k ≤ radius μ k ∧
    radius μ k ≤ 2 * (wave 0.85 k + Real.log (stud μ.D)) := by
  obtain ⟨l,h⟩ := stretch_bounds μ.D 0.85 k
  have i := Real.log_le_log (EE_pos ..) l
  have j := Real.log_le_log (reach_pos μ k) h
  rw [Real.log_mul (EE_pos ..).ne' (stud_pos _).ne',EE,Real.log_exp] at j
  rw [EE,Real.log_exp] at i
  exact ⟨by unfold radius; gcongr,by unfold radius; gcongr⟩

lemma radius_size :
    ∀ᶠ k in home.f, stride k ≤ wave 0.85 k ∧ stride k ≤ radius μ k ∧
      radius μ k ≤ 4 * wave 0.85 k := by
  filter_upwards [wave_gap (show (0.41:ℝ) < 0.85 by norm_num) 1,
    (wave_top (by norm_num : (0:ℝ)<0.85)) (eventually_ge_atTop (Real.log (stud μ.D)))]
    with k q p
  rw [one_mul] at q
  have := radius_bounds μ k
  have := log_stud μ.D
  change Real.log _ ≤ wave 0.85 k at p
  exact ⟨q,by unfold stride; linarith,by linarith⟩

lemma high : ∀ᶠ k in home.f, beyond k + 1 ≤ P.center μ k := by
  filter_upwards [radius_size μ,base_pos,
    wave_gap (show (0.408:ℝ) < 0.41 by norm_num) (7+|P.offset|)] with k r b e
  have a : 1 ≤ (P.count:ℝ) + P.bias := by exact_mod_cast P.path
  have s : 0 ≤ stride k := Real.rpow_nonneg (by positivity) _
  have := le_mul_of_one_le_left s a
  have := mul_le_mul_of_nonneg_left r.2.1 (Nat.cast_nonneg P.bias)
  have := le_mul_of_one_le_right (abs_nonneg P.offset) b
  change (7+_) * base k ≤ stride k at e
  unfold center beyond
  linarith [neg_le_abs P.offset]

lemma fits : ∀ᶠ k in home.f, P.center μ k + 1 ≤ k := by
  filter_upwards [radius_size μ, wave_gap (show (0.85:ℝ) < 1 by norm_num)
    (|P.offset|+P.count+4*(P.bias:ℝ)+1),
    (wave_top (show (0:ℝ) < 0.85 by norm_num)).eventually (eventually_ge_atTop 1)]
    with k r e b
  change _ ≤ (k:ℝ)^(1:ℝ) at e
  rw [Real.rpow_one] at e
  unfold center
  have := mul_le_mul_of_nonneg_left r.1 (Nat.cast_nonneg P.count)
  have := mul_le_mul_of_nonneg_left r.2.2 (Nat.cast_nonneg P.bias)
  have := le_mul_of_one_le_right (abs_nonneg P.offset) b
  linarith [le_abs_self P.offset]

lemma offset_small :
    ∀ᶠ k in home.f, |P.offset + P.count * stride k| + 1 ≤ wave 0.5 k := by
  filter_upwards [wave_gap (show (0.41:ℝ) < 0.5 by norm_num) (|P.offset|+P.count+1),
    (wave_top (show (0:ℝ) < 0.41 by norm_num)).eventually (eventually_ge_atTop 1)]
    with k e b
  have := le_mul_of_one_le_right (abs_nonneg P.offset) b
  have n := abs_add_le P.offset (P.count * wave 0.41 k)
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans b))] at n
  unfold stride
  linarith

structure High (k) : Prop where
  high : beyond k + 1 ≤ P.center μ k
  fits : P.center μ k + 1 ≤ k
  quiet : |P.offset + P.count * stride k| + 1 ≤ wave 0.5 k

lemma ready : ∀ᶠ k in home.f, P.High μ k := by
  filter_upwards [P.high μ,P.fits μ,P.offset_small] with k a b c
  exact ⟨a,b,c⟩

abbrev turn (j : Bool) : ℤ := if j then P.bias else -(P.bias:ℤ)

abbrev window (r : Width) (j : Bool) (k) := r.span (outward j (P.center μ k))

variable {P μ} {r : Width} {k : ℕ}

lemma High.pos (h : P.High μ k) : 0 < P.center μ k := by
  linarith [h.high,Arc.beyond_nn k]

lemma High.visible (h : P.High μ k) {z : Step μ k} (m : Masked μ z) {j}
    (t : pitch μ z ∈ P.window μ r j k) :
    Visible μ (P.turn j) z := by
  have d : |pitch μ z - outward j (P.center μ k)| ≤ 1 :=
    (r.diff t).trans (by linarith [r.small])
  constructor
  · exact m
  · unfold outward at d
    split at d <;> exact abs_le.mpr
      ⟨by linarith [h.pos,h.fits,(abs_le.mp d).1],
       by linarith [h.pos,h.fits,(abs_le.mp d).2]⟩
  · have q := h.quiet
    change |- pitch μ z + ↑(P.turn j)*radius μ k| ≤ _
    obtain ⟨d,e⟩ := abs_le.mp d
    have := le_abs_self (P.offset + P.count * stride k)
    have := neg_le_abs (P.offset + P.count * stride k)
    cases j <;> simp [outward,turn,center] at d e ⊢
      <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma immense (P : Peak) (μ : Mission) :
    home.N 0.407 (fun k => (Real.exp (P.center μ k))⁻¹) :=
  (Run.N.inv (by norm_num) (by norm_num : (0.407:ℝ) < 0.408)).lower (by
    filter_upwards [P.high μ] with k d
    refine ⟨(inv_pos.mpr (Real.exp_pos _)).le, inv_anti₀ (EE_pos ..) ?_⟩
    change Real.exp (base k) ≤ _
    have := Arc.beyond_nn k
    unfold beyond at *
    exact Real.exp_le_exp.mpr (by linarith))

lemma far_immense (μ : Mission) :
    home.N 0.84 (fun k => (Real.exp (radius μ k))⁻¹) :=
  (Run.N.inv (by norm_num) (by norm_num : (0.84:ℝ) < 0.85)).lower
    (.of_forall fun k => ⟨(inv_pos.mpr (Real.exp_pos _)).le, inv_anti₀ (EE_pos ..)
      (Real.exp_le_exp.mpr
        ((le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) (by norm_num)).trans
          (radius_bounds μ k).1))⟩)

end Peak

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
