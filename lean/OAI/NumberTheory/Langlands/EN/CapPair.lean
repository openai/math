module

public import OAI.NumberTheory.Langlands.CapMetric
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Pairing between lower and upper caps

A useful bound even for local states and one-sided caps. If
`x` emits to zero and zero emits to `y`, a diagonal version of `y`
can be placed at the same distance from `x` in either of two factors.
Replace `x` by the midpoint of these two copies; the pairing can only
increase, yet the norm of `x` shrinks. Iterate.
-/

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {B : ALab K}
variable {x y : State G B.lab}

public lemma shear_additive {A : ALab K} (f : A.Hom B) (x y : A.prod B) :
    let g : A.prod B → A.prod B := shear B f.toMap
    g (x+y) = g x + g y :=
  Prod.ext rfl (by
    change x.2 + y.2 + f (x.1 + y.1) = (x.2 + f x.1) + (y.2 + f y.1)
    rw [map_add, add_add_add_comm])

noncomputable def diagGate (B : ALab K) := shear B (.id _)

noncomputable def diag (B : ALab K) (y : State G B.lab) :=
  push (diagGate B) (y ⊗ₑ 0)

lemma high_diag (hy : High (.reg B) y 0) :
    High (.reg (B.prod B)) (diag B y) 0 :=
  let h : High (.reg (B.prod B)) (y ⊗ₑ (0 : State G B.lab)) 0 := hy.prod (caps_zero G B).high
  h.push_add (B.prod B) (diagGate B) (shear_additive (.id B))

lemma dist_diag (hx : Low B (.id _) x 0) (y : State G B.lab) :
    dist (x ⊗ₑ 0) (diag B y) = dist x y := by
  have h := hx.emit.eq
  rw [anchor_zero] at h
  rw [← h, diag, diagGate, dist_push, dist_tens_tens_right]

lemma swap_diag (hy : High (.reg B) y 0) :
    push (.swap ..) (diag B y) = diag B y := by
  -- g then swap then g⁻¹: (a,b) ↦ (a+b,-b).
  have hs : Carries (shear B (.id _)) (0 ⊗ₑ y) (0 ⊗ₑ y) := by
    simpa only [anchor_zero] using hy.emit.carries
  have hn : Carries (negGate B) (0 : State G B.lab) 0 := push_zero ..
  have h := (((Carries.swap y 0).trans hs).trans (.swap ..)).trans ((Carries.refl y).prod hn)
  rw [diag, eq_push_iff (diagGate B), ← push_trans, ← push_trans]
  refine h.congr fun z => ?_
  simp only [diagGate, Gate.trans_apply, Gate.swap_apply, Gate.prod_apply, shear_apply,
    shear_symm_apply, Gate.refl_apply, Map.id_apply, negGate_apply]
  exact Prod.ext (add_comm (z.1 : B) z.2) (by
    show -(z.2 : B) = (z.1 : B) - ((z.2 : B) + (z.1 : B))
    abel)

noncomputable def spread (B : ALab K) (x : State G B.lab) :
    State G (B.lab.prod B.lab) :=
  interp (x ⊗ₑ 0) (0 ⊗ₑ x) (1/2)

lemma low_spread (hx : Low B (.id _) x 0) : Low (B.prod B) (.id _) (spread B x) 0 :=
  Low.interp (hx.prod (caps_zero G B).low) ((caps_zero G B).low.prod hx) _

lemma norm_spread_sq (B : ALab K) (x : State G B.lab) :
    dist (spread B x) 0 ^ 2 = (1/2) * dist x 0 ^ 2 := by
  rw [spread, interp_tens, dist_tens_zero_sq,
    dist_interp_right _ _ (by norm_num) (by norm_num),
    dist_interp_left _ _ (by norm_num) (by norm_num),
    dist_comm 0 x]
  ring

lemma norm_diag (B : ALab K) (y : State G B.lab) : dist (diag B y) 0 = dist y 0 := by
  rw [diag, dist_push_zero, ← zero_tens_zero G B.lab B.lab, dist_tens_tens_right]

lemma pairing_step (hx : Low B (.id _) x 0) (hy : High (.reg B) y 0) :
    pairing x y ≤ pairing (spread B x) (diag B y) := by
  have d : dist (0 ⊗ₑ x) (diag B y) = dist x y := by
    rw [← dist_push (.swap ..), push_swap, swap_diag hy, dist_diag hx]
  have h := dist_interp_sq_le (x ⊗ₑ 0) (0 ⊗ₑ x) (diag B y) (t := 1/2) (by norm_num) (by norm_num)
  rw [dist_diag hx, d, dist_tens_sq, dist_comm 0 x] at h
  rw [pairing, pairing, norm_spread_sq, norm_diag, spread]
  linear_combination h / 2

lemma pairing_bound (n : ℕ) (hx : Low B (.id _) x 0) (hy : High (.reg B) y 0) :
    pairing x y ≤ (√(1/2))^n * (dist x 0 * dist y 0) := by
  induction n generalizing B with
  | zero =>
    rw [pow_zero, one_mul]
    exact (le_abs_self _).trans (abs_pairing_le ..)
  | succ n ih =>
    have h := ih (low_spread hx) (high_diag hy)
    refine (pairing_step hx hy).trans (h.trans_eq ?_)
    have d : dist (spread B x) 0 = √(1/2) * dist x 0 := by
      apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
      rw [norm_spread_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    -- `(B.prod B).lab` defeq `B.lab.prod B.lab`.
    rw [d, norm_diag, pow_succ]
    ring

open _root_.Filter

/-- A lower cap of zero and an upper cap of zero force nonpositive pairing. -/
public lemma pairing_nonpos (hx : Low B (.id _) x 0) (hy : High (.reg B) y 0) :
    pairing x y ≤ 0 := by
  have hs : √(1/2) < 1 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one, Real.sq_sqrt (by norm_num)]
    norm_num
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hs).mul_const
    (dist x 0 * dist y 0)
  rw [zero_mul] at ht
  exact ge_of_tendsto' ht (fun n => pairing_bound n hx hy)

public lemma pairing_le_high (hx : Low B (.id _) x 0) {t : ℝ} (hy : High (.reg B) y t) :
    pairing x y ≤ t * lon x := by
  have hy' := hy.warm (-t)
  rw [add_neg_cancel] at hy'
  have h := pairing_nonpos hx hy'
  rw [pairing_comm, pairing_warm, pairing_comm, neg_mul, ← sub_eq_add_neg, sub_nonpos] at h
  exact h

public lemma Low.lon_nonneg (hx : Low B (.id _) x 0) : 0 ≤ lon x := by
  have h := pairing_nonpos hx (high_anchor G _ (neg_nonpos.mpr zero_le_one))
  rwa [pairing_anchor, neg_one_mul, neg_nonpos] at h

public lemma Low.le_lon {t : ℝ} (hx : Low B (.id _) x t) : t * rate G B.lab ≤ lon x := by
  have hx' := hx.warm (-t)
  rw [add_neg_cancel] at hx'
  have h := hx'.lon_nonneg
  rwa [lon_warm, neg_mul, ← sub_eq_add_neg, sub_nonneg] at h

public lemma High.lon_le {t : ℝ} (hy : High (.reg B) y t) : lon y ≤ t * rate G B.lab := by
  have h := pairing_le_high (low_anchor G B (.id _) zero_le_one) hy
  rwa [lon_anchor, pairing_comm, pairing_anchor, one_mul, one_mul] at h

public lemma Caps.norm_sq_le {t : ℝ} (hx : Caps B x 0 t) :
    dist x 0 ^ 2 ≤ t * lon x := by
  rw [← pairing_self]
  exact pairing_le_high hx.low hx.high

public lemma Caps.dist_anchor_sq_le {s t : ℝ} (hx : Caps B x s t) :
    dist x (anchor G B.lab s) ^ 2 ≤ (t-s) * (lon x - s * rate G B.lab) := by
  have hx' := hx.warm (-s)
  rw [add_neg_cancel] at hx'
  have h := hx'.norm_sq_le
  rw [lon_warm, neg_mul] at h
  rw [← dist_warm _ _ (-s), warm_anchor, add_neg_cancel, anchor_zero]
  simpa only [sub_eq_add_neg] using h

public lemma Caps.dist_anchor_le {s t : ℝ} (hx : Caps B x s t) :
    dist x (anchor G B.lab s) ≤ (t-s) * √(rate G B.lab) := by
  have h := sub_nonneg.mpr hx.le
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt (rate_nonneg ..),
    sq (t-s), mul_assoc]
  refine hx.dist_anchor_sq_le.trans (mul_le_mul_of_nonneg_left ?_ h)
  rw [sub_mul]
  exact sub_le_sub_right hx.high.lon_le _

public lemma Caps.eq_anchor {s : ℝ} (hx : Caps B x s s) : x = anchor G B.lab s := by
  simpa using hx.dist_anchor_le

public lemma Capped.eq_zero (hx : Capped B x) (h : rate G B.lab = 0) : x = 0 := by
  obtain ⟨s,t,hx⟩ := hx
  simpa [anchor_of_rate_zero h, h] using hx.dist_anchor_le

end OAI.NumberTheory.Langlands.EN
