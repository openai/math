module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track.Center

/-!
# Clock locking

Given locked epochs (`Synchronized`), the total discrepancy of
clock rates of two slots is bounded by
* discrepancies within this epoch (relative pricing!);
* discrepancy in the squared contraction ratio, times total
  clock duration of a child;
* discrepancy on child slots, times a squared contraction.

Apply on any finite interval of epochs.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track

open Analysis.AsymptoticField StableCascade.PhysicalCascade Locking Filter StableCascade.Calendar
open ReturningProfiles (Decays)
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [p : Params] [Calendar] [Almanac] [Markers] [Cinema]
variable {i : ℕ} {x x' : Track i} {σ : ℕ}

/-- A pair of histories, with billing. -/
public structure Pair (x x' : Track i) (σ : ℕ) where
  δ : ℕ → ℝ
  decay : Decays δ
  pos (b) : 0 < δ b
  anti : Antitone δ
  matchesAt (e) : Match x.toHistory e x'.toHistory (e+σ) (δ e)

public theorem hasPair (h : Synchronized x.toHistory x'.toHistory σ) :
    Nonempty (Pair x x' σ) := by
  obtain ⟨δ, hd, h⟩ := h
  obtain ⟨r, hr, C, hC, hle⟩ := Decays.geometric_iff.mp hd
  refine ⟨fun b => C * r ^ b, Decays.geometric_iff.mpr ⟨r, hr, C, hC, fun _ => le_rfl⟩,
    fun _ => mul_pos hC (pow_pos hr.1 _), fun _ _ hab => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.1.le hr.2.le hab) hC.le, fun e => ?_⟩
  exact ⟨(h e).toNear.mono x.good (hle e), fun _ hj _ hu _ =>
    ((h e).speed _ hj _ hu _).trans (hle e)⟩

@[scoped trop_rule] public theorem δ_charge (q : Pair x x' σ) (b) :
    Trop.Trigger (q.δ b) (0 < q.δ b) := q.pos b

section
variable (x)

@[expose] public def mass (b e j : ℕ) : ℝ :=
  (x.date e (j+1) - x.date e j) / x.ℓ b ^ 2

private theorem mass_self (b j) : x.mass b b j = (x.spot b 0 j).duration := by
  rw [mass, x.date_step, mul_div_cancel_left₀ _ (pow_ne_zero _ (x.pos b).ne')]

private theorem mass_child (b e j) :
    x.mass b e j = (x.out b).l ^ 2 * x.mass (b+1) e j := by
  rw [mass, mass, x.len_step, mul_pow, ← mul_div_assoc, mul_div_mul_left _
    _ (pow_ne_zero _ (x.out b).ne)]

open Finset in
private theorem mass_total {b k} (h : b ≤ k) :
    ∑ e ∈ Ico b k, ∑ j ∈ Finset.range (K i), x.mass b e j ≤ 3 := by
  simp only [mass, ← sum_div, sum_range_sub, x.endpt, x.zero, sum_Ico_sub x.τ h]
  rw [div_le_iff₀ (sq_pos_of_pos (x.pos b))]
  exact (sub_le_sub_right (x.starts k).2.le _).trans (x.remaining b).2

public theorem shrink_out [Separated p] [Funded i] (b) :
    (x.out b).l ≤ 1/8 :=
  (x.good.out_len b).2.trans (by bank [])

end

namespace Pair

variable (q : Pair x x' σ)

private def err (_q : Pair x x' σ) (b e j : ℕ) : ℝ :=
  |x.mass b e j - x'.mass (b+σ) (e+σ) j|

open Finset

private theorem current (b) :
    ∑ j ∈ range (K i), q.err b b j ≤ q.δ b * 2 := by
  have total : ∑ j ∈ range (K i), (x.spot b 0 j).duration ≤ 2 :=
    (x.good.span b).2
  apply le_trans _ (mul_le_mul_of_nonneg_left total (q.pos b).le)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [err, x.mass_self, x'.mass_self]
  exact (q.matchesAt b).step 0 (Nat.zero_le _) j (mem_range.mp hj).le

variable [Separated p] [Funded i]

private theorem charge (b e) {j} (hj : j < K i) :
    q.err b e j ≤
      q.δ b * x.mass (b+1) e j +
        (1/8)^2 * q.err (b+1) e j := by
  let a := (x.out b).l
  let a' := (x'.out (b+σ)).l
  have ap : 0 < a := Frame.pos _
  have ap' : 0 < a' := Frame.pos _
  have d : |a^2 - a'^2| ≤ q.δ b := by
    rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos ap ap')]
    bank [ap, ap', x.shrink_out b, x'.shrink_out (b+σ), (q.matchesAt b).out.len]
  have hp : 0 ≤ x.mass (b+1) e j :=
    div_nonneg (sub_nonneg.mpr (x.date_le e hj)) (sq_nonneg _)
  rw [err, x.mass_child, x'.mass_child, add_right_comm b σ]
  apply (abs_sub_le _ (a'^2 * x.mass (b+1) e j) _).trans
  rw [← sub_mul, abs_mul, abs_of_nonneg hp, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg a')]
  exact add_le_add (mul_le_mul_of_nonneg_right d hp)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ap'.le (x'.shrink_out (b+σ)) 2) (abs_nonneg _))

public theorem clock (b k) :
    ∑ e ∈ Ico b k, ∑ j ∈ range (K i),
      |x.mass b e j - x'.mass (b+σ) (e+σ) j| ≤ 32 * q.δ b := by
  change ∑ e ∈ Ico b k, ∑ j ∈ range (K i), q.err b e j ≤ _
  rcases lt_or_ge k b with h|h
  · rw [Ico_eq_empty_of_le h.le, sum_empty]
    pay []
  induction h using Nat.decreasingInduction with
  | self =>
    rw [Ico_self, sum_empty]
    pay []
  | of_succ b h ih =>
    rw [sum_eq_sum_Ico_succ_bot h]
    apply (add_le_add (q.current b)
      (sum_le_sum fun e _ => sum_le_sum fun _ hj => q.charge b e (mem_range.mp hj))).trans
    simp only [sum_add_distrib, ← mul_sum]
    refine (add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left (x.mass_total h) (q.pos _).le)
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)))).trans ?_
    linarith only [q.anti (Nat.le_succ b), q.pos b]

end Pair

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track
end

/-!
# Exponential comparison for positions

Extract the locks in child insertions and slot boosts from the
within-epoch placement locks.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track

open Analysis.AsymptoticField StableCascade.PhysicalCascade Locking Set Filter StableCascade.Calendar
open ReturningProfiles (Decays)
open scoped Analysis.VectorCalculus.FastVector

namespace Pair

private theorem convex_dist {y z y' z' : R3} {C u : ℝ} (hu : u ∈ Icc 0 1)
    (hy : dist y y' ≤ C) (hz : dist z z' ≤ C) :
    dist ((1-u) • y + u • z) ((1-u) • y' + u • z') ≤ C := by
  rw [dist_eq_norm] at hy hz ⊢
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  exact convex_cost hu hy hz

variable [Scale] [p : Params] [Calendar] [Almanac] [Markers] [Cinema]
variable {i : ℕ} {x x' : Track i} {σ : ℕ}
variable (q : Pair x x' σ) {b e j : ℕ} {u : ℝ}
variable [Snapshots i]

public theorem sway_lock (e) (hj : j < K i) (hu : u ∈ Icc 0 1) :
    dist (x.sway e (x.when e j u)) (x'.sway (e+σ) (x'.when (e+σ) j u)) ≤ q.δ e := by
  have knot {j} (hj : j ≤ K i) :
      dist (x.sway e (x.date e j)) (x'.sway (e+σ) (x'.date (e+σ) j)) ≤ q.δ e := by
    rw [x.sway_date _ hj, x'.sway_date _ hj, dist_eq_norm]
    have h := ((q.matchesAt e).place 0 (Nat.zero_le _) j hj).center
    rwa [show (x.place e 0 j).l = 1 from (x.good.rig e).len_zero j hj, mul_one] at h
  rw [x.sway_mix _ hj hu, x'.sway_mix _ hj hu]
  exact convex_dist hu (knot hj.le) (knot hj)

public theorem impulse_lock (hb : b ≤ e) (hj : j ≤ K i) :
    dist (x.impulse b e j) (x'.impulse (b+σ) (e+σ) j) ≤ q.δ b := by
  have hb' : b+σ ≤ e+σ := by omega
  rcases le_total (b + maxAge) e with he|he
  · rw [x.impulse_retired he, x'.impulse_retired (by omega), dist_self]
    exact (q.pos _).le
  rw [x.impulse_local hb he hj, x'.impulse_local hb' (by omega) hj, Nat.add_sub_add_right]
  have ha : e-b ≤ maxAge := by omega
  rw [dist_eq_norm]
  exact ((q.matchesAt e).impulse _ ha _ hj).trans (q.anti hb)

private theorem offset_date (hb : b < e) (he : e ≤ b + maxAge) (hj : j ≤ K i) :
    dist (x.insert b (x.date e j)).c (x'.insert (b+σ) (x'.date (e+σ) j)).c ≤
      q.δ b * (x.out b).l := by
  have hb' : b+σ < e+σ := by omega
  rw [← x.len_insert b (x.date e j), dist_eq_norm, x.at_date hb he hj,
    x'.at_date hb' (by omega) hj, Nat.add_sub_add_right]
  exact (((q.matchesAt e).arm (e-b) (by omega) j hj).weaken (q.anti hb.le)).center

public theorem offset_lock (hb : b < e) (hj : j < K i) (hu : u ∈ Icc 0 1) :
    dist (x.insert b (x.when e j u)).c (x'.insert (b+σ) (x'.when (e+σ) j u)).c ≤
      q.δ b * (x.out b).l := by
  rcases le_or_gt e (b + maxAge) with he|he
  · have hb' : b+σ < e+σ := by omega
    rw [x.offset_mix hb hj hu, x'.offset_mix hb' hj hu]
    exact convex_dist hu (q.offset_date hb he hj.le) (q.offset_date hb he hj)
  · have h := (x.strict.monotone he).trans (x.plate_sub hj (x.when_mem _ hj hu)).1
    have h' := (x'.strict.monotone (show b+σ + maxAge < e+σ by omega)).trans
      (x'.plate_sub hj (x'.when_mem _ hj hu)).1
    rw [x.offset_retired h, x'.offset_retired h', add_right_comm b σ]
    exact q.offset_date (by unfold maxAge; omega) le_rfl le_rfl

public theorem insert_lock (hb : b < e) (hj : j < K i) (hu : u ∈ Icc 0 1) :
    Locks (x.insert b (x.when e j u)) (x'.insert (b+σ) (x'.when (e+σ) j u)) (q.δ b) where
  len := by
    rw [x.len_insert, x'.len_insert]
    exact (q.matchesAt b).out.len
  rot := by
    rw [x.rot_insert, x'.rot_insert]
    exact (q.matchesAt b).out.rot
  center := by
    rw [← dist_eq_norm, x.len_insert]
    exact q.offset_lock hb hj hu
  boost := by
    have zero (x : Track i) b t : (x.insert b t).u = 0 := by simp [insert, slot, F]
    rw [zero, zero, sub_self, norm_zero, x.len_insert]
    pay [(x.out b).pos]

end Pair

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track
