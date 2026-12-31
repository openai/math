module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Dock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StripMix

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

/-!
# The trail and its samples

V C8.3 needs stationary solutions changing very slowly across the long period.
Here a trail is a merely continuous path of stationary solutions, obtained
via a locally Lipschitz retraction. We can still sample it on the slow clock:
before applying the retraction, smooth on a mesoscopic window (moving average
over ⌈√n⌉ octaves). With period n, this gives samples of exact solutions
changing by o(n⁻¹ᐟ²) between adjacent octaves and freezing to precisely
the path members locally.

We use uppercase N for regularity, n for period (in octaves).
-/

open scoped Accelerate FastAdditive FastGear
open Solve Filter Topology

@[expose] public section

theorem panel_compact : IsCompact panel := cube_compact.prod isCompact_Icc

/-- Allowance for going from a Trail (at `tickets d`) via a splice and an exact
cycle back to a Cyclic sequence (at d⁴). -/
def tickets (d : ℕ) : ℕ := fee (fee (d^4 + d))

/-- A trail of stationary solutions. -/
structure Trail (N : ℕ) where
  w : Panel → Input N
  r : Input N → Canvas (fee N)
  cont (z) : z ∈ panel → ContinuousAt w z
  warm (z) : z ∈ panel → Warm r (w z)

namespace Trail

variable {N : ℕ} (p : Trail N)

/-- Frames along the trail. -/
def f (z : Panel) := (p.r (p.w z)).frame

theorem usable (z) (hz : z ∈ panel) : Usable N (p.f z) :=
  (p.warm z hz).usable.self_of_nhds

theorem continuousOn : Gear.ContinuousOn 1 (fee N) p.f panel :=
  fun z hz => tendsto_iff_norm_sub_tendsto_zero.mp
    ((p.warm z hz).cont.comp (p.cont z hz)).continuousWithinAt

/-- Clock sign: positive patch j corresponds to time -j log 2. -/
def tick (i : ℤ) : ℝ := -(i:ℝ) * beat

def label (n : ℕ) (u : X 4) (i : ℤ) : Panel :=
  (u, hand n (tick i))

end Trail
end

public section
namespace Trail

private def width (n : ℕ) := ⌈Real.sqrt n⌉₊

variable {N : ℕ} (p : Trail N)

private def avg (n : ℕ) (u : X 4) (i : ℤ) : Input N :=
  ∑ l ∈ Finset.range (width n), (width n : ℝ)⁻¹ • p.w (label n u (i+l))

/-- The smoothed samples. -/
def atom (n : ℕ) (u : X 4) (i : ℤ) : Canvas (fee N) :=
  p.r (p.avg n u i)

section Fixed
variable {n : ℕ} {u : X 4}

theorem label_mem (n) (hu : u ∈ cube) (i) : label n u i ∈ panel :=
  ⟨hu, hand_mem ..⟩

theorem label_period (hk : 0 < n) (u) (i) : label n u (i+n) = label n u i := by
  refine Prod.ext rfl ?_
  have : tick (i+n) = tick i - duration n := by unfold tick duration; push_cast; ring
  simp only [label, this]
  exact (hand_periodic hk).sub_eq _

theorem atom_period (hk : 0 < n) (u) (i) : p.atom n u (i+n) = p.atom n u i := by
  simp only [atom, avg, add_right_comm i (n:ℤ), label_period hk]

private theorem avg_cont (n) (hu : u ∈ cube) (i) :
    ContinuousAt (fun y => p.avg n y i) u :=
  tendsto_finsetSum _ fun _ _ => tendsto_const_nhds.smul
    ((p.cont _ (label_mem n hu _)).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds))

end Fixed

/-! ## Slowly varying samples in the long-period limit -/
variable {n : ℋ ℕ} {u : ℋ (X 4)} {j : ℋ ℤ} {z : Panel}

theorem posN (hn : Large n) : Ev (0 < n) :=
  hn.eventually (eventually_gt_atTop 0)

theorem sqrt_up (hn : Large n) : Tendsto (fun [Cur] => Real.sqrt n) curU atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)

theorem label_limit (n : ℋ ℕ) (hu : Ev (u ∈ cube)) (j : ℋ ℤ) :
    ∃ z ∈ panel, Cv (label n u j) z :=
  exists_cv_mem panel_compact (hu.mono fun h => label_mem _ h _)

private theorem shift {i : ℋ ℤ} (hi : Cv ((i:ℝ)/n) 0) :
    Cv (label n u (j+i) - label n u j) 0 := by
  refine (show Cv (u-u) 0 by simp).prodMk_nhds (hand_sub ?_)
  rw [← neg_zero]
  refine hi.neg.congr' ?_
  evt []
  unfold tick duration
  rw [← sub_mul, mul_div_mul_right _ _ beat_pos.ne', Int.cast_add, ← neg_div]
  congr 1
  abel

theorem label_shift (hn : Large n) (i : ℤ) :
    Cv (label n u (j+i) - label n u j) 0 :=
  shift (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn))

variable (hn : Large n)
include hn

private theorem length : Cv ((width n : ℝ) / Real.sqrt n) 1 :=
  tendsto_nat_ceil_div_atTop.comp (sqrt_up hn)

private theorem within {l : ℋ ℕ} (hl : Ev (l ≤ width n)) : Cv ((l:ℝ)/n) 0 := by
  have h : Cv ((width n : ℝ) / n) 0 := by
    refine ((length hn).div_atTop (sqrt_up hn)).congr' ?_
    evt []; rw [div_div, Real.mul_self_sqrt (by positivity)]
  refine squeeze_zero' (by evt []; positivity) ?_ h
  evt [hl]
  gcongr

variable (hz : z ∈ panel) (c : Cv (label n u j) z)
include hz c

private theorem short {l : ℋ ℕ} (hl : Ev (l ≤ width n)) :
    Cv (p.w (label n u (j+l))) (p.w z) := by
  have h : Cv (((l:ℤ):ℝ)/n) 0 := by simpa using within hn hl
  apply (p.cont _ hz).tendsto.comp
  simpa using (shift (u := u) (j := j) h).add c

private theorem avg_cv : Cv (p.avg n u j) (p.w z) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have e : Ev (∀ l : ℕ, l ≤ width n → p.w (label n u (j+l)) ∈ Metric.ball (p.w z) ε) :=
    Ev.forall_imp.mpr fun _ h =>
      (p.short hn hz c h).eventually (Metric.ball_mem_nhds _ he)
  evt [e, posN hn] with e h
  have hw : (width n : ℝ) ≠ 0 := by unfold width; positivity
  exact (convex_ball _ _).sum_mem (fun _ _ => by positivity)
    (by simp [hw]) (fun l hl => e _ (Finset.mem_range.mp hl).le)

/-- Difference of adjacent averages: endpoint difference divided by width. -/
private theorem avg_step :
    Cv (Real.sqrt n • (p.avg n u (j+1) - p.avg n u j)) 0 := by
  have h₁ := p.short hn hz c (Ev.all le_rfl)
  have h₂ := (p.cont _ hz).tendsto.comp c
  have h := ((length hn).inv₀ one_ne_zero).smul (h₁.sub h₂)
  rw [sub_self, smul_zero] at h
  refine h.congr' ?_
  evt []
  simp only [Function.comp, avg, ← Finset.smul_sum, inv_div,
    ← smul_sub, ← Finset.sum_sub_distrib, smul_smul, ← div_eq_mul_inv]
  congr 1
  simpa only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, ← add_assoc,
    add_right_comm j _ (1:ℤ)] using
    (Finset.sum_range_sub (fun l => p.w (label n u (j+l))) (width n)).symm

theorem atom_cv : Cv (p.atom n u j) (p.r (p.w z)) :=
  (p.warm _ hz).cont.tendsto.comp (p.avg_cv hn hz c)

theorem atom_usable : Ev (Usable N (p.atom n u j).frame) :=
  (p.avg_cv hn hz c).eventually (p.warm _ hz).usable

omit hz c

theorem atom_cont :
    Ev (∀ u ∈ cube, ∀ i, ContinuousAt (fun y => p.atom n y i) u) := by
  refine Ev.forall_imp.mpr fun u hu => Ev.forall_iff.mpr fun j => ?_
  obtain ⟨z, hz, c⟩ := label_limit n hu j
  evt [hu, (p.avg_cv hn hz c).eventually (p.warm _ hz).near] with hu h
  exact h.cont.tendsto.comp (p.avg_cont _ hu _)

/-- Samples vary by o(1/√n) under fixed shifts. -/
theorem atom_step (hu : Ev (u ∈ cube)) (i : ℤ) :
    Cv (Real.sqrt n • (p.atom n u (j+i) - p.atom n u j)) 0 := by
  simp only [add_comm _ i]
  refine StripMix.cv_shift (y := fun k => Real.sqrt n • (p.atom n u k - p.atom n u j)) ?_ ?_ i
  · intro k
    simp only [← smul_sub, sub_sub_sub_cancel_right]
    obtain ⟨z, hz, c⟩ := label_limit n hu k
    have c' : Cv (label n u (k+1)) z := by
      simpa using (label_shift (u := u) (j := k) hn 1).add c
    exact (p.warm _ hz).slow (p.avg_cv hn hz c') (p.avg_cv hn hz c) (p.avg_step hn hz c)
  · simp

end Trail
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
