module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Drift division
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Drift

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Transport division

For polarization, the momentum pairing dominates differentiation
along the short rays. This file gives the estimate and a finite
parametrix with arbitrarily small residual. We apply:

* to estimate hard-mode stresses from a divergence law;
* to produce an approximate phase shift due to one primary.

It matters that one can use the better width-along-ray cost on
through-crossings, even if paying more in building the parametrix.
-/

section
open ZoomCalc Spool

variable [Request] [Design] [Forecast] [Zoom]

abbrev Page := Place → KC
abbrev Flow := Place → Fin 4 → KC

section
variable (c : Chance) (v : Flow)

/-- Velocity applied to an envelope. -/
def drift (u : Page) (z : Place) : KC :=
  v z ⬝ᵥ (fun i => c.dp i u z)

/-- Velocity applied to a modulated wave. -/
def along (P : Chance.Covector) (u : Page) (z : Place) : KC :=
  v z ⬝ᵥ (fun i => c.der P i u z)

def symbol (P : Chance.Covector) (z : Place) : KC :=
  KC.I * (v z ⬝ᵥ (fun i => (P z i : KC)))

theorem along_eq (P : Chance.Covector) (u : Page) (z : Place) :
    along c v P u z = drift c v u z + symbol v P z * u z := by
  simp only [along, drift, symbol, dotProduct, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Chance.der, smul_eq_mul, mul_add, ← mul_assoc, mul_left_comm]

/-- Speed budget d through a patch. -/
def Speed (s : Set Place) (d : ℝ) : Prop :=
  ∀ {u : Page} {p}, Hol u s → (∀ z ∈ s, Price p (u z)) →
    ∀ z ∈ s, Price (p-d) (drift c v u z)

/-- Law including a possible lower-order multiplier, with remainder. -/
structure Balance (s : Set Place) (d q p e : ℝ)
    (k b u : Page) : Prop where
  speed : Speed c v s d
  wins : q < -d
  low : ∀ z ∈ s, Low q (k z)
  hol : Hol u s
  initial : ∃ w, ∀ z ∈ s, Price w (u z)
  source : ∀ z ∈ s, Price p (b z)
  allowance : p ≤ e
  equation : ∀ z ∈ s, ∃ r : KC, Price (-d) r ∧
    Price e (drift c v u z + k z * u z + r * u z - b z)
end

variable {c : Chance} {v : Flow} {s : Set Place} {d q p e : ℝ} {k b u : Page}

namespace Balance
variable (h : Balance c v s d q p e k b u)
include h

private theorem stage {w a} (g : ∀ z ∈ s, Price w (u z)) (ha : a ≤ w-d-q ∧ a ≤ e-q) :
    ∀ z ∈ s, Price a (u z - b z / k z) := by
  intro z hz
  obtain ⟨r,hr,err⟩ := h.equation z hz
  have m := h.speed h.hol g z hz
  have l := h.low z hz
  rw [← mul_div_cancel₀ (u z) l.ne_zero]
  rw [← mul_div_assoc, ← sub_div]
  let r1 := (err.mono (le_sub_iff_add_le.mp ha.2)).sub
    ((hr.mul (g z hz)).mono (by linarith only [ha.1]))
  let r2 := r1.sub (m.mono (le_sub_iff_add_le.mp ha.1))
  have t : Price (a+q) (k z * u z - b z) := by convert r2 using 1; abel
  exact (t.div l).mono (add_sub_cancel_right ..).ge

theorem price : ∀ z ∈ s, Price (p-q) (u z) := by
  obtain ⟨w, hw⟩ := h.initial
  let gap := -d-q
  have pos : 0 < gap := sub_pos.mpr h.wins
  have boot (n : ℕ) : ∀ z ∈ s, Price (min (w+n*gap) (p-q)) (u z) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact fun _ hz => (hw _ hz).mono (min_le_left ..)
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      intro z hz
      have f : min (w+n*gap+gap) (p-q) ≤ min (w+n*gap) (p-q) + gap := by
        rw [← min_add_add_right]
        exact min_le_min le_rfl (le_add_of_nonneg_right pos.le)
      have e := h.stage ih
        ⟨f.trans_eq (show _ = _ by unfold gap; ring), min_le_of_right_le
          (sub_le_sub_right h.allowance _)⟩ z hz
      exact (sub_add_cancel (u z) _) ▸ e.add (((h.source z hz).div (h.low z hz)).mono (min_le_right ..))
  obtain ⟨n, hn⟩ := exists_nat_gt ((p-q-w)/gap)
  rw [div_lt_iff₀ pos, sub_lt_iff_lt_add'] at hn
  simpa only [min_eq_right hn.le] using boot n

theorem answer {a} (ha : a ≤ p-q-d-q ∧ a ≤ e-q) : ∀ z ∈ s, Price a (u z - b z / k z) :=
  h.stage h.price ha

end Balance

/-! ## The finite parametrix -/

def iterate (c : Chance) (v : Flow) (k b : Page) : ℕ → Page
  | 0 => 0
  | n+1 => fun z => (b z - drift c v (iterate c v k b n) z) / k z

structure Zone (c : Chance) (v : Flow) (s : Set Place) (d q p : ℝ)
    (k b : Page) : Prop where
  wide : WideZ s
  vel : Hol v s
  force : Hol b s
  inverse : Hol (fun z => (k z)⁻¹) s
  low : ∀ z ∈ s, Low q (k z)
  source : ∀ z ∈ s, Price p (b z)
  speed : Speed c v s d
  gap : q ≤ -d

variable [ArcTheory]

theorem drift_sub {u' : Page} {z} (h : HolAt u z) (h' : HolAt u' z) :
    drift c v (u - u') z = drift c v u z - drift c v u' z := by
  unfold drift
  rw [← dotProduct_sub]
  exact congrArg _ (funext fun _ => h.difZ_sub h' _)

omit [ArcTheory] in
theorem drift_quiet (hw : WideZ s) (no : ∀ z ∈ s, u z = 0) {z} (hz : z ∈ s) :
    drift c v u z = 0 := by
  have e : Filter.EventuallyEq (nhdsZ z) u (fun _ => 0) :=
    Filter.eventually_of_mem (hw.near hz) (fun x hx => no x hx)
  have a : (fun i => c.dp i u z) = 0 :=
    funext fun _ => (difZ_congr e _).trans (difZ_const ..)
  rw [drift, a, dotProduct_zero]

omit [ArcTheory] in
theorem iterate_quiet (hw : WideZ s) (no : ∀ z ∈ s, b z = 0) (n : ℕ) :
    ∀ z ∈ s, iterate c v k b n z = 0 := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ _ ih =>
    intro z hz
    simp only [iterate]
    rw [drift_quiet hw ih hz, no z hz, sub_self, zero_div]

theorem drift_hol (hw : WideZ s) (hv : Hol v s) (hu : Hol u s) :
    Hol (drift c v u) s := by
  unfold drift dotProduct
  exact Hol.sum fun i _ => (hv.apply i).mul (hu.hol_difZ_const hw (c.velocity i))

namespace Zone
variable (h : Zone c v s d q p k b)
local notation "F" => iterate c v k b
include h

theorem hol (n) : Hol (F n) s := by
  induction n with
  | zero => exact .const 0
  | succ _ ih =>
    rw [iterate]
    simp only [div_eq_mul_inv]
    exact (h.force.sub (drift_hol (c := c) h.wide h.vel ih)).mul h.inverse

theorem price (n) : ∀ z ∈ s, Price (p-q) (F n z) := by
  induction n with
  | zero => exact fun _ _ => Price.zero
  | succ n ih =>
    intro z hz
    have m := h.speed (h.hol n) ih z hz
    exact ((h.source z hz).sub (m.mono (by linarith only [h.gap]))).div (h.low z hz)

theorem residual (n : ℕ) :
    ∀ z ∈ s, Price (p+n*(-d-q)) (drift c v (F n) z + k z * F n z - b z) := by
  induction n with
  | zero =>
    intro z hz
    rw [drift_quiet h.wide (fun _ _ => rfl : ∀ z ∈ s, F 0 z = 0) hz]
    simpa [iterate] using (h.source z hz).neg
  | succ n ih =>
    have solve (z) (hz : z ∈ s) :
        k z * F (n+1) z = b z - drift c v (F n) z :=
      mul_div_cancel₀ _ (h.low z hz).ne_zero
    have step (z) (hz : z ∈ s) : Price (p+n*(-d-q)-q) ((F (n+1) - F n) z) := by
      have t : Price (p+n*(-d-q)) (k z * (F (n+1) - F n) z) := by
        rw [Pi.sub_apply, mul_sub (k z), solve z hz, sub_sub]
        exact (ih z hz).sub_symm
      simpa only [mul_div_cancel_left₀ _ (h.low z hz).ne_zero] using t.div (h.low z hz)
    intro z hz
    have near := h.wide.near hz
    rw [solve z hz, ← add_sub_assoc, add_sub_right_comm, add_sub_cancel_right]
    rw [← drift_sub ((h.hol (n+1)).atZ near) ((h.hol n).atZ near), Nat.cast_succ]
    have hg : Hol (F (n+1) - F n) s := (h.hol _).sub (h.hol _)
    exact (h.speed hg step z hz).mono (by linarith only)

-- More accurate leading term on any subset with lower drift cost;
-- here use speed through the same set for convenience.

theorem leading {d'} (fast : Speed c v s d') {z : Place} (hz : z ∈ s) (n) :
    Price (p-q-d'-q) (F (n+1) z - b z / k z) := by
  simp only [iterate]
  rw [← sub_div, sub_right_comm (b z), sub_self, zero_sub]
  exact (fast (h.hol n) (h.price n) z hz).neg.div (h.low z hz)

end Zone

end

/-!
## Rendering transport division

The division is only well-behaved on the support. Use a detectable
cover for the induction on joint liftability.
-/

open ZoomCalc Spool

variable [Zoom] {A B : Type} [Reps A B]

theorem lift_partial {t : Set A} {f k : A → KC}
    (h : LiftsOn f t) (l : LiftsOn k t) (q : ℝ)
    (quiet : ∀ a ∈ t, High q (k a) → f a / k a = 0) :
    LiftsOn (fun a => f a / k a) t :=
  LiftsOn.glue₂ (.high l q) (.ne l (.const 0))
    (fun _ _ => or_iff_not_imp_left.mpr fun low => Low.ne_zero low)
    ((LiftsOn.const 0).congr fun a ha => (quiet a ha.1 ha.2).symm)
    ((h.mono (fun _ h => h.1)).div (l.mono fun _ h => h.1) fun _ h => h.2)

variable [Request] [Design] [Forecast] [TransferTheory] [FilterTheory]
    {c : Chance} {t : Set (A × Place)} {k b : A → Page} {v : A → Flow}

theorem lift_iterate (r q : ℝ)
    (vel : LiftsOn (Function.uncurry v) t)
    (hk : LiftsOn (Function.uncurry k) t)
    (hb : LiftsOn (Function.uncurry b) t)
    (sub : ∀ ⦃a z⦄, (a,z) ∈ t → ∀ ⦃y⦄, y ∈ disc r z → (a,y) ∈ t)
    (hol : ∀ ⦃a z⦄, (a,z) ∈ t → ∀ n, Hol (iterate c (v a) (k a) (b a) n) (disc r z))
    (quiet : ∀ ⦃a z⦄, (a,z) ∈ t → High q (k a z) → ∀ n,
      iterate c (v a) (k a) (b a) n z = 0)
    (n : ℕ) :
    LiftsOn (fun x => iterate c (v x.1) (k x.1) (b x.1) n x.2) t := by
  induction n with
  | zero => exact .const 0
  | succ n ih =>
    let F a := iterate c (v a) (k a) (b a) n
    have dp (i) : LiftsOn (fun x => c.dp i (F x.1) x.2) t := by
      unfold Chance.dp
      refine LiftsOn.difZ_family (r := r) (f := fun x : A × Place => F x.1)
        ?_ (fun x hx => hol hx n) LiftsOn.id.snd (.const _)
      exact ih.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hx => sub hx.1 hx.2)
    have d : LiftsOn (fun x => drift c (v x.1) (F x.1) x.2) t := by
      unfold drift dotProduct
      exact LiftsOn.sum fun i _ => (vel.apply i).mul (dp i)
    exact lift_partial (hb.sub d) hk q fun _ hx h => quiet hx h (n+1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Drift
