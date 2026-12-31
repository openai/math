module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Spaces
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Scaled gauges for the vacuum solve

Two-level norms based on uniformly local Sobolev norms, as in V.D9.
This file includes the force gauges used for the closing contraction,
as well as building blocks for the gauges on the Picard unknown.
We want enough room for high frequency oscillation in the final
solution but still good estimates for low frequencies and the
linearized equation, so we keep a low (often fractional) norm along
with a rescaled high norm.

* `plusG` for stress forcing, base level `sExp`.
* `minusG` for divergence forcing, one derivative less.
* `metricG` one derivative above `plusG`.
* `forceG` combines `plusG` and `minusG`, including a support condition.
* `scC`, `scH` scaled by `N` starting from level zero.

Ball, validity and `GBound` interfaces; exact comparisons.
Also here, two items in describing the solve: a stress correction
and the line average cancellation for the leading oscillations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl Micro

/-! ## Reweighting -/

section

variable {E : Type*}

/-- Allow `|a|` times as much in `p`. -/
def allow (a : ℝ) (p : Gauge E) : Gauge E :=
  ⟨fun x r => 0 ≤ r ∧ p x (|a| * r)⟩

variable [AddCommGroup E] [Module ℝ E]
variable {p : Gauge E} {a : ℝ}

theorem allow_valid (h : p.Valid) : (allow a p).Valid where
  nonneg _ _ hx := hx.1
  mono _ _ _ hx hrs := ⟨hx.1.trans hrs, h.mono hx.2 (mul_le_mul_of_nonneg_left hrs (abs_nonneg _))⟩
  closed _ r hx := by
    refine ⟨le_of_forall_gt_imp_ge_of_dense fun s hs => (hx s hs).1, ?_⟩
    rcases (abs_nonneg a).eq_or_lt with ha | ha
    · simpa only [← ha, zero_mul] using (hx _ (lt_add_one r)).2
    · exact h.closed fun s hs => mul_div_cancel₀ s ha.ne' ▸
        (hx _ ((lt_div_iff₀' ha).mpr hs)).2
  zero := ⟨le_rfl, by rw [mul_zero]; exact h.zero⟩
  add _ _ _ _ hx hy := ⟨add_nonneg hx.1 hy.1, by rw [mul_add]; exact h.add hx.2 hy.2⟩
  smul _ _ _ hx := ⟨mul_nonneg (abs_nonneg _) hx.1,
    by rw [mul_left_comm]; exact h.smul _ hx.2⟩

theorem allow_ball {x : E} {r : ℝ} (h : p.Valid) (ha : 0 < a) :
    allow a p x r ↔ p x (a * r) :=
  ⟨fun hx => by simpa only [abs_of_pos ha] using hx.2, fun hx =>
   ⟨nonneg_of_mul_nonneg_right (h.nonneg hx) ha, by simpa only [abs_of_pos ha]⟩⟩

theorem allow_mem {x : E} (h : p.Valid) (ha : 0 < a) :
    (allow a p).mem x ↔ p.mem x :=
  ⟨fun ⟨_, hx⟩ => ⟨_, hx.2⟩, fun ⟨r, hx⟩ =>
   ⟨r/a, by rwa [allow_ball h ha, mul_div_cancel₀ r ha.ne']⟩⟩

end

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [gr : GRel R b]

include gr in
theorem gbound_allow {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
    {p : Family (Gauge E)} {a r : Hy ℝ} {x : Family E}
    (hp : EvValid p) (ha : Ev (0 < a)) :
    GBound R (allow a p) x r ↔ GBound R p x (a * r) := by
  constructor
  · rintro ⟨s, hx, hs⟩
    refine ⟨a * s, ?_, GRel.mul_right (.refl _) hs⟩
    filter_upwards [hp, ha, hx] with _ hp ha hx using (allow_ball hp ha).mp hx
  · rintro ⟨s, hx, hs⟩
    refine ⟨a⁻¹ * s, ?_, GRel.post (GRel.mul_right (.refl _) hs) (by ugrow [ha])⟩
    filter_upwards [hp, ha, hx] with _ hp ha hx
    rwa [allow_ball hp ha, mul_inv_cancel_left₀ ha.ne']

section EvValid

variable {E F : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
    [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]
    {p q : Family (Gauge E)} {p' : Family (Gauge F)}

theorem both_evValid (hp : EvValid p) (hq : EvValid q) : EvValid (p.both q) := by
  filter_upwards [hp, hq] with _ hp hq using hp.both hq

theorem prod_evValid (hp : EvValid p) (hp' : EvValid p') : EvValid (p.prod p') := by
  filter_upwards [hp, hp'] with _ hp hp' using hp.prod hp'

theorem allow_evValid {a : Hy ℝ} (hp : EvValid p) : EvValid (allow a p) := hp.mono allow_valid

theorem capG_evValid {α : Hy ℝ} {p : Family (Gauge (V 4 → E))}
    (hp : EvValid p) : EvValid (capG α p) := hp.mono capG_valid

omit [∀ [UIdx], Module ℝ E] in
theorem gbound_capG {α r : Hy ℝ} {p : Family (Gauge (V 4 → E))} {x : Family (V 4 → E)} :
    GBound R (capG α p) x r ↔ Ev (Cap α x) ∧ GBound R p x r :=
  ⟨fun ⟨s, h, hs⟩ => ⟨h.mono fun a => a.1, s, h.mono fun a => a.2, hs⟩,
   fun ⟨h, s, hx, hs⟩ => ⟨s, h.and hx, hs⟩⟩

end EvValid

/-! ## Mixed levels -/

section Mixed

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def twoG (N s t : ℝ) : Gauge (V n → E) :=
  (hLoc s).both (allow (N^(t-s)) (hLoc t))

variable {N s t : ℝ}

theorem twoG_valid : (twoG (n := n) (E := E) N s t).Valid :=
  (loc_valid _).both (allow_valid (loc_valid _))

variable {u r : ℝ} {x : V n → E}

theorem twoG_ball (hN : 0 < N) :
    twoG N s t x r ↔ hLoc s x r ∧ hLoc t x (N^(t-s) * r) :=
  and_congr_right' (allow_ball (loc_valid _) (by positivity))

theorem twoG_at (hN : 0 < N) (hs : s ≤ t) (ht : t ≤ u) (hx : twoG N s u x r) :
    hLoc t x (N^(t-s) * r) := by
  obtain ⟨hl, hh⟩ := (twoG_ball hN).mp hx
  rcases ht.eq_or_lt with rfl | ht
  · exact hh
  let θ := (t-s)/(u-s)
  have hsu := sub_pos.mpr (hs.trans_lt ht)
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs) hsu.le,
      (div_le_one hsu).mpr (sub_le_sub_right ht.le _)⟩
  have e : (u-s)*θ = t-s := mul_div_cancel₀ _ hsu.ne'
  have hr := LocBall.nonneg hl
  refine ⟨hl.1, fun j => ?_⟩
  have h := (hl.2 j).interp (hh.2 j) hθ
  rw [mix_sob, show _ + θ*u = t from by linarith only [e], Real.mul_rpow (by positivity) hr,
      ← Real.rpow_mul hN.le, e, mul_left_comm,
      ← Real.rpow_add_of_nonneg hr (sub_nonneg.mpr hθ.2) hθ.1, sub_add_cancel,
      Real.rpow_one] at h
  exact h

theorem twoG_mono (hN : 0 < N) (hs : s ≤ t) (ht : t ≤ u) (hx : twoG N s u x r) :
    twoG N s t x r := (twoG_ball hN).mpr ⟨hx.1, twoG_at hN hs ht hx⟩

theorem twoG_eq_mixG (hN : 0 < N) :
    twoG (n := n) (E := E) N s t = mixG (N^(s-t)) (hLoc s) (hLoc t) := by
  ext x r
  rw [twoG_ball hN, mixG_ball_div (loc_valid _) (by positivity),
    div_eq_inv_mul, ← Real.rpow_neg hN.le, neg_sub]

theorem twoG_of_top (hN : 1 ≤ N) (hs : s ≤ t) (hx : hLoc t x r) :
    twoG N s t x r :=
  (twoG_ball (by positivity)).mpr
    ⟨LocBall.wmono hx (sob_mono hs), (loc_valid _).mono hx
      (le_mul_of_one_le_left ((loc_valid _).nonneg hx)
        (Real.one_le_rpow hN (sub_nonneg.mpr hs)))⟩

theorem twoG_mem (hN : 0 < N) (hs : s ≤ t) :
    (twoG N s t).mem x ↔ (hLoc t).mem x := by
  constructor
  · exact fun ⟨_, hx⟩ => ⟨_, hx.2.2⟩
  · intro hx
    obtain ⟨r, hr⟩ := (allow_mem (loc_valid _) (by positivity : 0 < N^(t-s))).mpr hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨max a r, (loc_valid _).mono (LocBall.wmono ha (sob_mono hs)) (le_max_left ..),
      (allow_valid (loc_valid _)).mono hr (le_max_right ..)⟩

variable {N s t u r : Hy ℝ} {x : Hy (V n → E)}

theorem hLoc_evValid : EvValid (hLoc (n := n) (E := E) s) := .of_forall (loc_valid _)
theorem twoG_evValid : EvValid (twoG (n := n) (E := E) N s t) := .of_forall twoG_valid

include gr

theorem gbound_twoG (hN : Ev (0 < N)) :
    GBound R (twoG N s t) x r ↔
    GBound R (hLoc s) x r ∧ GBound R (hLoc t) x (N^(t-s)*r) := by
  unfold twoG
  rw [hLoc_evValid.both_iff (allow_evValid hLoc_evValid),
    gbound_allow hLoc_evValid (hN.mono fun h => Real.rpow_pos_of_pos h _)]

theorem gbound_twoG_at (hN : Ev (0 < N)) (hx : GBound R (twoG N s u) x r)
    (hs : Ev (s ≤ t)) (ht : Ev (t ≤ u)) : GBound R (hLoc t) x (N^(t-s)*r) := by
  refine ((gbound_twoG hN).mp (hx.map ?_)).2
  filter_upwards [hN, hs, ht] with _ hN hs ht _ using twoG_mono hN hs ht

/-- Exchange regularity at the low endpoint for the semiclassical cost. -/
theorem gbound_twoG_raise (hN : Ev (0 < N)) (hx : GBound R (twoG N s u) x r)
    (hs : Ev (s ≤ t)) (ht : Ev (t ≤ u)) : GBound R (twoG N t u) x (N^(t-s)*r) := by
  refine (gbound_twoG hN).mpr ⟨gbound_twoG_at hN hx hs ht,
    ((gbound_twoG hN).mp hx).2.trans_base (.of_ev_eq ?_)⟩
  exact hN.mono fun h => by rw [← mul_assoc, ← Real.rpow_add h, sub_add_sub_cancel]

omit gr in
theorem twoG_weaken {N s t u r : ℝ} {x : V n → E} (hN : 1 ≤ N)
    (hx : twoG N t u x r) (hs : s ≤ t) : twoG N s u x r :=
  let hp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  (twoG_ball hp).mpr
    ⟨LocBall.wmono hx.1 (sob_mono hs),
     (loc_valid _).mono ((twoG_ball hp).mp hx).2
       (mul_le_mul_of_nonneg_right
         (Real.rpow_le_rpow_of_exponent_le hN (sub_le_sub_left hs _))
         (twoG_valid.nonneg hx))⟩

end Mixed

/-! ## Semiclassical gauges -/

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Levels 0 and t, derivatives costing `N`. -/
abbrev scH (N t : ℝ) : Gauge (V n → E) := twoG N 0 t

include gr in
theorem gbound_scH {N t r : Hy ℝ} {x : Hy (V n → E)} (hN : Ev (0 < N)) :
    GBound R (scH N t) x r ↔
    GBound R (hLoc 0) x r ∧ GBound R (hLoc t) x (N^t*r) := by
  simp only [scH, gbound_twoG hN, sub_zero]

/-- Jets through order `i`, derivatives costing `N`. -/
def scC (N : ℝ) (i : ℕ) : Gauge (V n → E) :=
  Gauge.all fun j : Fin (i+1) => allow (N^j.val) (cdGauge j)

variable {N r : ℝ} {i j : ℕ} {x : V n → E}

theorem scC_valid : (scC (n := n) (E := E) N i).Valid :=
  Gauge.all_valid fun _ => allow_valid (cdGauge_valid _)

theorem scC_ball (hN : 0 < N) :
    scC N i x r ↔ ∀ j ≤ i, cdGauge j x (N^j*r) := by
  refine ⟨fun hx j hj =>
      (allow_ball (cdGauge_valid _) (pow_pos hN j)).mp (hx.2 ⟨j, Nat.lt_succ_of_le hj⟩),
    fun hx => ⟨?_, fun j => (allow_ball (cdGauge_valid _) (pow_pos hN _)).mpr
      (hx _ (Fin.is_le j))⟩⟩
  simpa using (cdGauge_valid _).nonneg (hx 0 (Nat.zero_le _))

theorem scC_mono (h : j ≤ i) (hx : scC N i x r) : scC N j x r :=
  ⟨hx.1, fun k => hx.2 ⟨k, k.isLt.trans_le (Nat.succ_le_succ h)⟩⟩

theorem scC_of_cd (hN : 1 ≤ N) (hx : cdGauge i x r) : scC N i x r :=
  (scC_ball (by positivity)).mpr fun j hj =>
    (cdGauge_valid _).mono (CdBall.lower hx hj)
      (le_mul_of_one_le_left ((cdGauge_valid _).nonneg hx) (one_le_pow₀ hN))

variable {N r : Hy ℝ} {i : Hy ℕ} {x : Hy (V n → E)}

theorem cd_evValid : EvValid (cdGauge (n := n) (E := E) i) := .of_forall (cdGauge_valid _)
theorem scC_evValid : EvValid (scC (n := n) (E := E) N i) := .of_forall scC_valid

include gr

theorem gbound_scC_fin (hN : Ev (0 < N)) :
    GBound R (scC N i) x r ↔ ∀ j : Family (Fin (i+1)), GBound R (cdGauge j) x (N^j.val*r) := by
  unfold scC
  rw [gbound_all_iff (.of_forall fun _ => allow_valid (cdGauge_valid _))]
  exact forall_congr' fun _ => gbound_allow cd_evValid (hN.mono fun h => pow_pos h _)

theorem gbound_scC {i : ℕ} (hN : Ev (0 < N)) :
    GBound R (scC N i) x r ↔ ∀ j ≤ i, GBound R (cdGauge j) x (N^j*r) := by
  rw [gbound_scC_fin hN]
  refine ⟨fun h j hj => h ⟨j, Nat.lt_succ_of_le hj⟩, fun h j => ?_⟩
  have hj : Std 0 j := (Std.const Set.univ).of_mem_finite
    (.of_forall (Set.finite_univ)) (.of_forall (Set.mem_univ _))
  obtain ⟨k, e⟩ := std_zero_iff.mp hj
  exact ((h k k.is_le).map (e.mono fun e => by rw [e]; exact fun _ => id)).trans_base
    (Bound.of_ev_eq (e.mono fun e => by rw [e]))

end

/-! ## Gauges for forcing -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev plusG (N : ℝ) (i : ℕ) : Gauge (V 4 → E) :=
  twoG N sExp i

abbrev minusG (N : ℝ) (i : ℕ) : Gauge (V 4 → E) :=
  twoG N (sExp-1) (i-1 : ℝ)

abbrev metricG (N : ℝ) (i : ℕ) : Gauge (V 4 → E) :=
  twoG N (sExp+1) (i+1 : ℝ)

variable {N r : Hy ℝ} {i : Hy ℕ} {x : Hy (V 4 → E)}

include gr

theorem gbound_minusG (hN : Ev (0 < N)) :
    GBound R (minusG N i) x r ↔
    GBound R (hLoc (sExp-1)) x r ∧ GBound R (hLoc (i-1 : ℝ)) x (N^(i-sExp)*r) := by
  simp only [minusG, gbound_twoG hN, sub_sub_sub_cancel_right]

theorem gbound_metricG (hN : Ev (0 < N)) :
    GBound R (metricG N i) x r ↔
    GBound R (hLoc (sExp+1)) x r ∧ GBound R (hLoc (i+1 : ℝ)) x (N^(i-sExp)*r) := by
  simp only [metricG, gbound_twoG hN, add_sub_add_right_eq_sub]

end

/-- Two-level gauge for forcing (tensor and divergence). -/
def forceG (N α : ℝ) (i : ℕ) : Gauge Force :=
  (plusG N i).prod (capG α (minusG N i))

section

variable {N α : ℝ} {i : ℕ}

theorem forceG_valid : (forceG N α i).Valid :=
  twoG_valid.prod (capG_valid twoG_valid)

theorem forceG_eq_mixG (hN : 0 < N) :
    forceG N α i =
    mixG (N^(sExp-i)) (forceH (gasMode α) sExp) (forceH (gasMode α) i) := by
  unfold forceG plusG minusG
  rw [twoG_eq_mixG hN, twoG_eq_mixG hN, sub_sub_sub_cancel_right]
  ext x r
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1, h.2.2.1⟩, h.1.2, h.2.1.smul _, h.2.2.2⟩,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2.1, h.1.2.2, h.2.2.2⟩⟩

theorem sExp_le {i : ℕ} (hi : 1 ≤ i) : sExp ≤ i :=
  le_trans (by norm_num [sExp] : sExp ≤ 1) (by exact_mod_cast hi)

theorem forceG_mono {j : ℕ} {x : Force} {r : ℝ}
    (hN : 0 < N) (hj : 1 ≤ j) (h : j ≤ i) (hx : forceG N α i x r) :
    forceG N α j x r :=
  ⟨twoG_mono hN (sExp_le hj) (Nat.cast_le.mpr h) hx.1, hx.2.1,
   twoG_mono hN (sub_le_sub_right (sExp_le hj) _) (sub_le_sub_right (Nat.cast_le.mpr h) _) hx.2.2⟩

variable {N α r : Hy ℝ} {i : Hy ℕ} {f : Hy Force}

theorem forceG_evValid : EvValid (forceG N α i) := .of_forall forceG_valid

include gr

theorem gbound_forceG :
    GBound R (forceG N α i) f r ↔
    GBound R (plusG N i) f.1 r ∧ Ev (Cap α f.2) ∧ GBound R (minusG N i) f.2 r :=
  (twoG_evValid.prod_iff (capG_evValid twoG_evValid)).trans
    (and_congr_right' gbound_capG)

end

/-! ## Two other items measured at semiclassical scales -/

open Matrix

/-- Linear correction of the cap stress. -/
def impost (d : Core) (u : Tensor) : Tensor := puncture fun x =>
  Gravity.stressJ (d.g x) (d.stress x) *ᵥ u x

/-- Cancellation along straight segments of length slightly above the
semiclassical resolution. Used in the corrected observable (V.D11). -/
def LineFade [Freq] (u : Hy Tensor) : Prop :=
  ∀ (ζ : ℝ), 0 < ζ → ζ < gap → ∀ (i : Fin 4) (x v : Hy (V 4)),
    Ev (x ≠ 0) → ‖v‖ ≐ₛ Freq.N ^ (-1 + ζ) →
    ‖∫ t in Set.Ioc (0 : ℝ) 1, rpd i u (x + (t * rad x) • v)‖ ≺ₛ 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
