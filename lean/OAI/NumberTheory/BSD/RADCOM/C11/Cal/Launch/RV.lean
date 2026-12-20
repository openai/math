module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Market.Step
import Mathlib.Analysis.SpecificLimits.Basic

-- Finite weighted expectations along a limit.
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open Filter Topology

namespace Lot

variable {l : Lot} (v : l.Valid)

theorem avg_zero : l.avg (fun _ => 0) = 0 := by simp [avg]

theorem avg_sub (f g : l.ι → ℝ) :
    l.avg (fun o => f o - g o) = l.avg f - l.avg g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

include v

theorem Valid.avg_nonneg {f : l.ι → ℝ} (h : ∀ o, 0 ≤ f o) : 0 ≤ l.avg f :=
  (v.const 0).ge.trans (v.mono h)

theorem Valid.cs (f g : l.ι → ℝ) :
    l.avg (fun o => f o * g o) ^ 2 ≤
    l.avg (fun o => f o ^ 2) * l.avg (fun o => g o ^ 2) :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => mul_nonneg (v.nonneg _) (sq_nonneg _))
    (fun _ _ => mul_nonneg (v.nonneg _) (sq_nonneg _))
    (fun _ _ => le_of_eq (by ring))

end Lot

namespace RV

abbrev Var (l : ℕ → Lot) := ∀ n, (l n).ι → ℝ

variable {l : ℕ → Lot} {v : ∀ n, (l n).Valid} {u : Filter ℕ} {f g : Var l}

def B4 (_v : ∀ n, (l n).Valid) (u : Filter ℕ) (f : Var l) : Prop :=
  ∃ C, ∀ᶠ n in u, (l n).avg (fun o => f n o ^ 4) ≤ C

theorem B4.const (c : ℝ) : B4 v u (fun _ _ => c) :=
  ⟨_, Eventually.of_forall fun n => ((v n).const (c^4)).le⟩

private theorem four : Even 4 := ⟨2, rfl⟩

theorem B4.smaller (hg : B4 v u g) (le : ∀ n o, |f n o| ≤ |g n o|) : B4 v u f := by
  obtain ⟨c,h⟩ := hg
  refine ⟨c, h.mono fun n hn => le_trans ((v n).mono fun o => ?_) hn⟩
  simpa only [four.pow_abs] using pow_le_pow_left₀ (abs_nonneg _) (le n o) 4

theorem B4.abs (hf : B4 v u f) : B4 v u (fun n o => |f n o|) :=
  hf.smaller (fun _ _ => (abs_abs _).le)

theorem B4.add (hf : B4 v u f) (hg : B4 v u g) : B4 v u (fun n o => f n o + g n o) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨2^(4-1:ℕ) * (a+b), (ha.and hb).mono fun n h => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h.1 h.2) (by positivity))
  rw [← Lot.avg_add, ← Lot.avg_mul]
  refine (v n).mono fun o => ?_
  have r := abs_add_le (f n o) (g n o)
  simpa only [four.pow_abs] using
    (pow_le_pow_left₀ (abs_nonneg _) r 4).trans (add_pow_le (abs_nonneg _) (abs_nonneg _) 4)

theorem B4.mul (hf : B4 v u f) (z : ℝ) : B4 v u (fun n o => z * f n o) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨z^4 * a, ha.mono fun n hn => ?_⟩
  simp only [mul_pow, Lot.avg_mul]
  exact mul_le_mul_of_nonneg_left hn (four.pow_nonneg _)

theorem B4.dot (hf : B4 v u f) (hg : Tendsto (fun n => (l n).avg (fun o => g n o ^ 2)) u (𝓝 0)) :
    Tendsto (fun n => (l n).avg (fun o => f n o * g n o)) u (𝓝 0) := by
  obtain ⟨a,ha⟩ := hf
  refine (Metric.tendsto_nhds.mpr fun ε pos => ?_)
  have h := (hg.const_mul (a+1)).eventually
    (gt_mem_nhds (show (a+1)*0 < ε^2 by rw [mul_zero]; positivity))
  refine (ha.and h).mono fun n hn => ?_
  rw [Real.dist_eq, sub_zero]
  apply lt_of_pow_lt_pow_left₀ 2 pos.le
  rw [sq_abs]
  refine lt_of_le_of_lt ((v n).cs _ _) (lt_of_le_of_lt ?_ hn.2)
  refine mul_le_mul_of_nonneg_right ?_ ((v n).avg_nonneg fun _ => sq_nonneg _)
  refine le_trans ?_ (add_le_add hn.1 ((v n).const _).le)
  rw [← Lot.avg_add]
  exact (v n).mono fun o => by nlinarith [sq_nonneg (f n o ^ 2 - 1)]

/-- Approximation to a centered variable. -/
structure Pair (v : ∀ n, (l n).Valid) (u : Filter ℕ) (f g : Var l) : Prop where
  left : B4 v u f
  right : B4 v u g
  mean (n) : (l n).avg (f n) = 0
  error : Tendsto (fun n => (l n).avg (fun o => (g n o - f n o)^2)) u (𝓝 0)

namespace Pair

variable {f' g' : Var l} (h : Pair v u f g)

theorem refl (hf : B4 v u f) (z : ∀ n, (l n).avg (f n) = 0) : Pair v u f f :=
  ⟨hf, hf, z, by simpa [Lot.avg_zero] using (tendsto_const_nhds (x := (0:ℝ)) (f := u))⟩

include h

theorem congr (e : ∀ n o, f n o = f' n o) (d : ∀ n o, g n o = g' n o) :
    Pair v u f' g' :=
  (show f = f' by ext; apply e) ▸ (show g = g' by ext; apply d) ▸ h

theorem add (p : Pair v u f' g') :
    Pair v u (fun n o => f n o + f' n o) (fun n o => g n o + g' n o) where
  left := h.left.add p.left
  right := h.right.add p.right
  mean n := by rw [Lot.avg_add, h.mean, p.mean, add_zero]
  error := by
    have lim := (h.error.add p.error).const_mul 2
    rw [add_zero, mul_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun n => (v n).avg_nonneg fun _ => sq_nonneg _) (fun n => ?_)
    rw [← Lot.avg_add, ← Lot.avg_mul]
    refine (v n).mono fun o => ?_
    linarith only [sq_nonneg ((g n o - f n o) - (g' n o - f' n o))]

theorem mul (z : ℝ) : Pair v u (fun n o => z * f n o) (fun n o => z * g n o) where
  left := h.left.mul z
  right := h.right.mul z
  mean n := by rw [Lot.avg_mul, h.mean, mul_zero]
  error := by
    simpa only [← mul_sub, mul_pow, Lot.avg_mul, mul_zero] using h.error.const_mul (z^2)

theorem sub (p : Pair v u f' g') :
    Pair v u (fun n o => f n o - f' n o) (fun n o => g n o - g' n o) := by
  simpa [sub_eq_add_neg] using h.add (p.mul (-1))

theorem limit : Tendsto (fun n => (l n).avg (g n)) u (𝓝 0) := by
  simpa only [one_mul, Lot.avg_sub, h.mean, sub_zero] using (B4.const (v := v) 1).dot h.error

theorem abs : Tendsto (fun n => (l n).avg (fun o => |g n o - f n o|)) u (𝓝 0) := by
  have t : Tendsto (fun n => (l n).avg (fun o => |g n o - f n o|^2)) u (𝓝 0) := by
    simpa using h.error
  simpa only [one_mul] using (B4.const (v := v) 1).dot t

theorem moment (p : Pair v u f' g') :
    Tendsto (fun n => (l n).avg (fun o => g n o * g' n o - f n o * f' n o)) u (𝓝 0) := by
  have t := (h.left.dot p.error).add (p.right.dot h.error)
  rw [add_zero] at t
  refine t.congr fun n => ?_
  rw [← Lot.avg_add]
  exact Lot.avg_congr fun _ => by ring

end Pair
end RV
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
