module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Tuning
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Cable
import OAI.NumberTheory.Langlands.Digit.Geometry.Distance

/-! Sliding and Frobenius bounds on catalysts of the same row. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open Digit Fr

variable {p : ℕ} [Fact p.Prime]
variable {a b t a' b' : ℝ}

lemma cat_log (h : Digit.Band p a b t) :
    -Real.log b ≤ -Real.log a ∧ -Real.log a ≤ -Real.log b + logP p := by
  have hb := h.pos.trans h.lt
  have e := Real.log_le_log hb h.fits
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Real.log_mul hp.ne' h.pos.ne'] at e
  exact ⟨neg_le_neg (Real.log_le_log h.pos h.lt.le), by unfold logP; linarith⟩

variable [CatalystAPI] [ShapeAPI p]

section
variable {l : ℕ} {c : unitBall (Cp p)} {d : Notes p l →+ DepthRing p (b*t)}
    {e : Notes p l →+ DepthRing p (b'*t)}

attribute [local instance] meshPPower

omit [ShapeAPI p] in
lemma periodic_le {X Y : DShell p (Notes p l)} (hx : FPeriodic X) (hy : FPeriodic Y)
    (w : ℝ) (h : ∀ u ∈ Set.Ioc w (w + logP p), X u ≤ Y u) : X ≤ Y := by
  intro u
  have hm := h _ (toIocMod_mem_Ioc (logP_pos p) w u)
  rw [← self_sub_toIocDiv_zsmul, hx, hy, frobRaw_le] at hm
  exact hm

lemma Tuned.cat_sub (h : Digit.Band p a b t) (h' : Digit.Band p a' b' t)
    (ha : a ≤ a') (hb : b' ≤ b) (hd : Tuned d c) (he : Tuned e c) :
    catalyst a b t d ≤ catalyst a' b' t e := by
  have pos := h'.pos.trans h'.lt
  have lo := neg_le_neg (Real.log_le_log pos hb)
  have hi := neg_le_neg (Real.log_le_log h.pos ha)
  apply periodic_le (fPeriodic_periodize _ _) (fPeriodic_periodize _ _) (-Real.log b)
  intro u hu
  change catalyst a b t d u ≤ catalyst a' b' t e u
  rw [catalyst_eq _ hu, catalyst_pad e lo (hi.trans (cat_log h).2) (cat_log h').1 hu]
  unfold catalystBand
  by_cases hv : u ∈ Set.Ioc (-Real.log b') (-Real.log a')
  · have hv' := Set.Ioc_subset_Ioc lo hi hv
    rw [Set.piecewise_eq_of_mem _ _ _ hv, Set.piecewise_eq_of_mem _ _ _ hv']
    have small : t * Real.exp (-u) ≤ b'*t := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((Real.le_log_iff_exp_le pos).mp (by linarith [hv.1]))
        h.nonneg
    exact (hd.eq he (small.trans (mul_le_mul_of_nonneg_right hb h.nonneg)) small).le
  · rw [Set.piecewise_eq_of_notMem _ _ _ hv]
    by_cases hw : u ∈ Set.Ioc (-Real.log b) (-Real.log a)
    · rw [Set.piecewise_eq_of_mem _ _ _ hw]; exact readLat_le_std ..
    · rw [Set.piecewise_eq_of_notMem _ _ _ hw]

omit [ShapeAPI p] in
lemma cat_window (h : Digit.Band p a b t) :
    (physical p _).Window 0 t (catalyst a b t d) :=
  (catalyst_bounds h d ..).window (catalyst_shell h d)

lemma slide_bound (h : Digit.Band p a b t) (h' : Digit.Band p a' b' t)
    (ha : a' ≤ a) (hb : b' ≤ b) (fit : b ≤ p * a')
    (hd : Tuned d c) (he : Tuned e c) :
    (physical p _).dSq (catalyst a b t d) (catalyst a' b' t e) ≤
      2*t^2*((Real.log b - Real.log b') + (Real.log a - Real.log a')) := by
  have hu : Digit.Band p a' b t := ⟨h'.pos, lt_of_le_of_lt ha h.lt, fit, h.nonneg⟩
  let G := physical p (Notes p l)
  let X := catalyst a b t d
  let Y := catalyst a' b' t e
  let Z := catalyst a' b t d
  have hx : G.Window 0 t X := cat_window h
  have hy : G.Window 0 t Y := cat_window h'
  have hz : G.valid Z := catalyst_shell hu d
  have rk := G.rank_triangle hx.valid hz hy.valid
  rw [G.rank_comm X Z,
      G.rank_eq_cost_sub hz hx.valid
        (G.gap_of_le hz hx.valid (hd.cat_sub hu h ha le_rfl hd)),
      G.rank_eq_cost_sub hz hy.valid
        (G.gap_of_le hz hy.valid (hd.cat_sub hu h' le_rfl hb he))] at rk
  unfold G X Y Z at rk
  rw [cost_catalyst hu hd.unit, cost_catalyst h hd.unit, cost_catalyst h' he.unit,
    Real.log_div (hu.pos.trans hu.lt).ne' h'.pos.ne',
    Real.log_div (hu.pos.trans hu.lt).ne' h.pos.ne',
    Real.log_div (h'.pos.trans h'.lt).ne' h'.pos.ne'] at rk
  apply (hx.dSq_upper hy h.nonneg).trans
  rw [sub_zero]
  exact (mul_le_mul_of_nonneg_left rk (mul_nonneg (by norm_num) h.nonneg)).trans
    (le_of_eq (by ring))

omit [ShapeAPI p] in
lemma periodic_eq {X Y : DShell p (Notes p l)} (hx : FPeriodic X) (hy : FPeriodic Y)
    (w : ℝ) (h : ∀ u ∈ Set.Ioc w (w + logP p), X u = Y u) : X = Y :=
  le_antisymm (periodic_le hx hy w (fun u hu => (h u hu).le))
    (periodic_le hy hx w (fun u hu => (h u hu).ge))

lemma lag_exact (h : Digit.Band p a b t) (h' : Digit.Band p a' b' t)
    (ha : -Real.log a' = -Real.log a - logP p)
    (hb : -Real.log b' = -Real.log b - logP p) {c' : unitBall (Cp p)}
    (hd : Tuned d c) (he : Tuned e c')
    (hc : depthMk p (logP p) c' = depthMk p (logP p) (c^p))
    (ht : b'*t ≤ logP p) :
    catalyst a b t d = catalyst a' b' t e := by
  have hpd : FPeriodic (catalyst a b t d) := fPeriodic_periodize _ _
  have hpe : FPeriodic (catalyst a' b' t e) := fPeriodic_periodize _ _
  apply periodic_eq hpd hpe (-Real.log b')
  intro u hu
  have hv : u + logP p ∈ Set.Ioc (-Real.log b) (-Real.log b + logP p) :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hi : u ∈ Set.Ioc (-Real.log b') (-Real.log a') ↔
      u + logP p ∈ Set.Ioc (-Real.log b) (-Real.log a) :=
    by simp [ha, hb, sub_lt_iff_lt_add, le_sub_iff_add_le]
  have f := hpd 1 (u + logP p)
  rw [one_smul, add_sub_cancel_right, catalyst_eq _ hv] at f
  rw [f, catalyst_eq _ hu]
  unfold catalystBand
  by_cases hband : u ∈ Set.Ioc (-Real.log b') (-Real.log a')
  · rw [Set.piecewise_eq_of_mem _ _ _ hband,
      Set.piecewise_eq_of_mem _ _ _ (hi.mp hband)]
    have eq : t * Real.exp (-u) = p*(t*Real.exp (-(u + logP p))) := by
      rw [show -u = logP p + -(u+logP p) by ring, Real.exp_add, exp_logP]
      ring
    have small : t * Real.exp (-(u + logP p)) ≤ b*t := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Real.le_log_iff_exp_le (h.pos.trans h.lt)).mp (by linarith [hv.1])) h.nonneg
    have small' : p * (t*Real.exp (-(u + logP p))) ≤ b'*t := by
      rw [← eq, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Real.le_log_iff_exp_le (h'.pos.trans h'.lt)).mp (by linarith [hu.1])) h.nonneg
    rw [eq, hd.frob he hc small small' (small'.trans ht)]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hband,
      Set.piecewise_eq_of_notMem _ _ _ (hi.not.mp hband), frobRaw_std]

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
