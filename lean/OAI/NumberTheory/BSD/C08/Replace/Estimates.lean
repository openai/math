module
public import OAI.NumberTheory.BSD.Prob.Law.Defs
import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C08.Replace

/-- Transport along a progression to bound negative slope tails, avoiding quantiles.
Here `m` is box mass, `D` the upper slot radix depth for a step `m`, and `P` a potential:
the upper endpoint put, so differences bound rank missed by evaluation
and hence negative slope mass. -/
theorem bound_put
    (S : ℝ → Law) (m D ρ : ℝ) (hm : 0 < m) (hd : 0 ≤ D) (hr : 0 ≤ ρ)
    (P : ℝ → ℝ) (hp : ∀ w, 0 ≤ P w)
    (hneg : ∀ w, (S w).mass - (S w).tail' 0 ≤ ρ * (P (w-m) - P w))
    (hstep : ∀ w, (S w).put (0-D) ≤ (S (w+m)).put 0)
    (hlim : Tendsto (fun w => (S w).put 0) atTop (𝓝 0)) (w : ℝ) :
    (S w).put 0 ≤ D * (ρ * P (w-m)) := by
  let F t := (S t).put 0 - D * (ρ * P (t-m))

  have step (t) : F t ≤ F (t + m) := by
    dsimp [F]
    rw [add_sub_cancel_right]
    have hD : 0-D ≤ 0 := sub_le_self _ hd
    cash only [hd, hneg t, hstep t, ((S t).call_sub_mem hD).1,
      (S t).call_add_put_sub (0-D) 0]
  have prog (k : ℕ) : F w ≤ F (w + k*m) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact ih.trans (step _)
  have climb : Tendsto (fun k : ℕ => w + k*m) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hm)
  exact sub_nonpos.mp (show F w ≤ 0 from ge_of_tendsto' (hlim.comp climb) (fun k =>
    (prog k).trans (sub_le_self _ (mul_nonneg hd (mul_nonneg hr (hp _))))))

/-! Rank deficiencies (ambient minus upper endpoint) in period / two-prime estimates.
Here `r` multiplier, `c` spectator rank, `L` upper endpoint slope law.
Only nonnegative widths needed. -/

/-- Deficiency on the width-W tape, W ≥ 0. -/
def dt (L : Law) (r c W : ℝ) : ℝ :=
  r * W * c - r * L.call (-W)

/-- Deficiency on slots of mass w. -/
def ds (L : Law) (r c w : ℝ) : ℝ :=
  r * w * c - r * w * L.mass

theorem ds_sum (L : Law) (r c : ℝ) {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ∑ i, ds L r c (w i) = ds L r c (∑ i, w i) := by
  rw [ds, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rfl

theorem dt_diff (L : Law) (r c W w : ℝ) :
    dt L r c (w + W) - ds L r c w - dt L r c W =
      r * (L.put (-W) - L.put (-(w+W))) := by
  cash only [L.call_sub_put (-W), L.call_sub_put (-(w+W))] unfold [dt, ds]

theorem period_defect (L : Law) {r : ℝ} (hr : 0 ≤ r) (c W w : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    dt L r c (w + W) - ds L r c w - dt L r c (-ε + W) ≤ r * (L.put (-W) + ε * c) := by
  have h : dt L r c W - dt L r c (-ε+W) ≤ r * ε * c := by
    have he : -W ≤ -(-ε+W) := by cash
    cash only [hr, L.call_anti he] unfold [dt]
  cash only [hr, h, dt_diff L r c W w, L.put_nonneg (-(w+W))]

theorem split_defect (L : Law) {r : ℝ} (hr : 0 ≤ r) (c W a b : ℝ) (ha : 0 ≤ a) :
    dt L r c (a+W) + dt L r c (b+W) - dt L r c (a+b+W) - dt L r c W ≤ r * L.put (-W) := by
  rw [add_assoc a]
  have h : -(a+(b+W)) ≤ -(b+W) := by cash
  cash only [hr, dt_diff L r c W a, dt_diff L r c (b+W) a,
    L.put_mono h, L.put_nonneg (-(a+W))]

end OAI.NumberTheory.BSD.C08.Replace
