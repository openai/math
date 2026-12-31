module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Quota
public import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Specs
import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Clock
import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Slopes

/-!
# Reading the block clock

Paper I §§ZD.3, M. Group the outward steps of a `Run` into blocks.
The scale ratios are exact along the finite-palette schedules.
Each block thus has a nominal duration (`Table.beat` times the
model weight times the central time unit), with actual duration
close to a fixed multiple of that. For precise asymptotics we use
the limit of χ on the run as this multiplier; then the relative
errors are summable. For lifetime bounds to small relative error
on positive volume of both-ended trajectories we'll instead use
the central target χ (`Table.center`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Volume
open Set Filter Rates
open scoped Topology

variable {n d r : ℕ}

/-- Fixed requirements on a theme. -/
structure Ready (n d : ℕ) (θ : Theme r) : Prop where
  good : θ.pal.Good n d
  center : CenterOK θ.pal
  stride : 0 < θ.l
  K : 0 < θ.K

variable {θ : Theme r}

lemma Ready.b (h : Ready n d θ) : 0 < θ.b := Nat.mul_pos h.stride h.K

private lemma Ready.model (h : Ready n d θ) (e : ℕ → Fin (r + 1)) :
    Model θ.b (height θ.pal e) :=
  model_height (Nat.cast_pos.mpr h.b) h.good e

/-! ## Scale identities -/

variable (θ) (a : Fin (r + 1)) (g : Song r) (s : Side)

def ratioD : ℝ := (θ.gain a).1

def ratioT : ℝ := ratioD θ a / θ.g a

lemma Ready.ratioD_gt {θ : Theme r} (h : Ready n d θ) (a) : 1 < ratioD θ a :=
  (θ.one_lt_gain a h.stride h.good).1

lemma ratioT_pos : 0 < ratioT θ a :=
  div_pos (θ.gain_pos a).1 (θ.g_pos a)

private lemma ratioT_eq : ratioT θ a = θ.R ^ (- slope θ.pal a) := by
  rw [ratioT, ratioD, θ.gain_fst, Theme.g, ← Real.rpow_sub θ.R_pos]
  unfold slope
  congr 1; ring

lemma D_zero : g.D 0 = ratioD g.toTheme g.pal.central ^ g.c := by
  rw [Song.D, g.L_zero, g.V_zero, pow_right_comm _ g.c, ← div_pow]
  rfl

lemma T_zero : g.T 0 = ratioT g.toTheme g.pal.central ^ g.c := by
  rw [g.T_eq, D_zero, g.V_zero, ← div_pow]
  rfl

/-- Convenient abbreviations for the block model sequences. -/
def wt (e : ℕ → Fin (r + 1)) : ℕ → ℝ := weight θ.b (height θ.pal e)

def span (e : ℕ → Fin (r + 1)) : ℕ → ℝ := spanD θ.b (height θ.pal e)

variable (e : ℕ → Fin (r + 1))

private lemma wt_zero : wt θ e 0 = 1 := by simp [wt, weight, height_zero]

private lemma wt_pos (i) : 0 < wt θ e i := weight_pos ..

private lemma span_pos (i) : 0 < span θ e i := spanD_pos ..

private lemma wt_step (i) :
    wt θ e (i + 1) = ratioT θ (e i) ^ θ.K * wt θ e i := by
  rw [← div_eq_iff (wt_pos θ e i).ne', wt, weight_ratio, step_height, ratioT_eq,
    ← Real.rpow_mul_natCast θ.R_pos.le, Theme.R, ← Real.rpow_natCast_mul zero_le_two,
    Theme.b, Nat.cast_mul]
  congr 1; ring

private lemma span_step (i) :
    span θ e (i + 1) = ratioD θ (e i) ^ θ.K * span θ e i := by
  rw [← div_eq_iff (span_pos θ e i).ne', span, spanD_ratio, step_height, ratioD, θ.gain_fst,
    ← Real.rpow_mul_natCast θ.R_pos.le, Theme.R, ← Real.rpow_natCast_mul zero_le_two,
    Theme.b, Nat.cast_mul, slope]
  congr 1; ring

/-- For times, use the ratio at the source of the physical flight;
on the past half that's one power farther out. -/
def offset (i : ℕ) : ℕ := match s with
  | .future => i
  | .past => i + 1

/-- Block-relative edge. -/
def slot (j i : ℕ) : Edge := ⟨s, g.K * j + i⟩

private lemma offset_le {i k : ℕ} (hi : i < k) : offset s i ≤ k := by
  cases s
  · exact hi.le
  · exact hi

private lemma slot_scale (u : ℤ → ℝ) (w : ℕ → ℝ) (p : Fin (r + 1) → ℝ)
    (hu : ∀ e : Edge, u e.far = p (g.entry e) * u e.near)
    (hw : w 0 = 1) (step : ∀ j, w (j + 1) = p (g.tape s j) ^ g.K * w j)
    (j i : ℕ) (hi : i < g.K) :
    u (slot g s j i).src = p (g.tape s j) ^ offset s i * (u 0 * w j) := by
  have slotwise (j i : ℕ) (hi : i ≤ g.K) :
      u (s.enc (g.K * j + i)) = p (g.tape s j) ^ i * u (s.enc (g.K * j)) := by
    induction i with
    | zero => rw [Nat.add_zero, pow_zero, one_mul]
    | succ i ih =>
      calc
        _ = p (g.entry ⟨s, g.K * j + i⟩) * u (s.enc (g.K * j + i)) := hu _
        _ = _ := by rw [g.entry_block _ _ _ hi, ih (Nat.le_of_lt hi), pow_succ', mul_assoc]
  have blocks (j : ℕ) : u (s.enc (g.K * j)) = u 0 * w j := by
    induction j with
    | zero => rw [Nat.mul_zero, s.enc_zero, hw, mul_one]
    | succ j ih => rw [Nat.mul_succ, slotwise _ _ le_rfl, ih, step, mul_left_comm]
  rw [← blocks, ← slotwise _ _ (offset_le s hi)]
  cases s <;> rfl

def scaleT (a : Fin (r + 1)) (i : ℕ) : ℝ := (ratioT θ a) ^ offset s i

private lemma scaleT_pos (a) (i) : 0 < scaleT θ s a i := pow_pos (ratioT_pos θ a) _

private lemma slot_T (j i : ℕ) (hi : i < g.K) :
    g.T (slot g s j i).src =
      scaleT g.toTheme s (g.tape s j) i * (g.T 0 * wt g.toTheme (g.tape s) j) :=
  slot_scale g s g.T _ (ratioT g.toTheme) g.T_far (wt_zero ..) (wt_step _ _) j i hi

private lemma slot_D (j i : ℕ) (hi : i < g.K) :
    g.D (slot g s j i).src =
      ratioD g.toTheme (g.tape s j) ^ offset s i * (g.D 0 * span g.toTheme (g.tape s) j) :=
  slot_scale g s g.D _ (ratioD g.toTheme) g.D_far
    (by simp [span, spanD, height_zero]) (span_step _ _) j i hi

variable (tab : Table r)

private lemma Table.slot_dur (j i : ℕ) (hi : i < g.K) :
    tab.edgeDur g (slot g s j i) = tab.dur s i (g.tape s j) := by
  change tab.dur s ((g.K * j + i) % g.K) (g.entry ⟨_, _⟩) = _
  rw [g.entry_block s j i hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

variable {θ}

private lemma ratioT_one_le {a} (ha : θ.pal.θ a ≤ 1 / 3) :
    1 ≤ ratioT θ a := by
  have ha' : (θ.pal.θ a : ℝ) ≤ 1 / 3 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      using (Rat.cast_le (K := ℝ)).mpr ha
  rw [ratioT_eq, slope]
  exact Real.one_le_rpow θ.one_le_R (neg_nonneg.mpr
    (sub_nonpos.mpr ((le_div_iff₀' (by norm_num)).mp ha')))

lemma Ready.time {g : Song r} (h : Ready n d g.toTheme) :
    1 ≤ g.T 0 := by
  rw [T_zero]
  refine one_le_pow₀ (ratioT_one_le ?_)
  rcases h.center with ⟨h, _⟩ | h
  · exact h.le
  · exact h.1.le

/-! ## Block duration -/

variable (θ)

/-- Model block time with unit nominal edge times, relative to unit at
block start. Take min and max over finite palette and both sides below. -/
def baseTime (s : Side) (a : Fin (r + 1)) : ℝ :=
  ∑ i ∈ Finset.range θ.K, scaleT θ s a i

def shortest : ℝ :=
  ⨅ x : Side × Fin (r + 1), baseTime θ x.1 x.2

def longest : ℝ :=
  ⨆ x : Side × Fin (r + 1), baseTime θ x.1 x.2

private lemma base_mem (s : Side) (a) :
    baseTime θ s a ∈ Icc (shortest θ) (longest θ) :=
  ⟨Finite.ciInf_le _ (s, a),
    Finite.le_ciSup (fun x : Side × Fin (r + 1) => baseTime θ x.1 x.2) (s, a)⟩

variable {θ}

lemma shortest_pos (h : 0 < θ.K) : 0 < shortest θ := by
  obtain ⟨x, hx⟩ := Finite.exists_min (fun x : Side × Fin (r + 1) => baseTime θ x.1 x.2)
  refine lt_of_lt_of_le ?_ (le_ciInf hx)
  exact Finset.sum_pos (fun _ _ => scaleT_pos ..) ⟨0, Finset.mem_range.mpr h⟩

private lemma longest_pos (h : 0 < θ.K) : 0 < longest θ := by
  have m := base_mem θ .future θ.pal.central
  exact (shortest_pos h).trans_le (m.1.trans m.2)

/-- Nominal χ=1 block duration in units central-time × weight. -/
def Table.beat (θ : Theme r) (s : Side) (a : Fin (r + 1)) : ℝ :=
  ∑ i ∈ Finset.range θ.K, tab.dur s i a * scaleT θ s a i

private lemma Table.beat_pos (h : 0 < θ.K) (s : Side) (a) : 0 < tab.beat θ s a :=
  Finset.sum_pos (fun _ _ => mul_pos ((inv_pos.mpr tab.pos).trans_le (tab.dur_mem ..).1)
    (scaleT_pos ..)) ⟨0, Finset.mem_range.mpr h⟩

namespace Run

variable {tab g s} {m : Mass (Fin n)} {x : Phase (Fin n) d}
  (R : Run m tab g s x)

/-- Block boundary times. -/
def cuts (j : ℕ) : ℝ := R.t (g.K * j)

private lemma cuts_zero : R.cuts 0 = 0 := by rw [cuts, Nat.mul_zero, R.zero]

/-- Actual edge duration in its own units. -/
def dt (i : ℕ) : ℝ := step R.t i / g.T (Edge.src ⟨s, i⟩)

/-- Actual block duration in units at block start. -/
def rate (j : ℕ) : ℝ := step R.cuts j / wt g.toTheme (g.tape s) j / g.T 0

private lemma rate_mul (j) : g.T 0 * R.rate j = step R.cuts j / wt g.toTheme (g.tape s) j :=
  mul_div_cancel₀ _ (g.T_pos _).ne'

private lemma rate_sum (j) :
    R.rate j = ∑ i ∈ Finset.range g.K,
      R.dt (g.K * j + i) * scaleT g.toTheme s (g.tape s j) i := by
  rw [rate, step, cuts, cuts, Nat.mul_succ, ← sum_step_add,
    ← div_mul_eq_div_div_swap, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dt, show (⟨s, g.K * j + i⟩ : Edge) = slot g s j i from rfl,
    slot_T g s j i (Finset.mem_range.mp hi)]
  rw [div_mul_eq_div_div_swap _ (scaleT ..), div_mul_cancel₀ _ (scaleT_pos ..).ne']

private lemma dt_bounds (i) : R.dt i ∈ Icc tab.C⁻¹ tab.C := by
  have h := (R.timing i).duration
  constructor
  · rw [dt, le_div_iff₀ (g.T_pos _), ← div_eq_inv_mul]
    exact h.1
  · exact (div_le_iff₀ (g.T_pos _)).mpr h.2

private lemma rate_bounds (j) :
    R.rate j ∈ Icc (tab.C⁻¹ * shortest g.toTheme) (tab.C * longest g.toTheme) := by
  have bm := base_mem g.toTheme s (g.tape s j)
  rw [R.rate_sum]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left bm.1 (inv_pos.mpr tab.pos).le) ?_
    rw [baseTime, Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_right (R.dt_bounds _).1 (scaleT_pos ..).le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left bm.2 tab.pos.le)
    rw [baseTime, Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_right (R.dt_bounds _).2 (scaleT_pos ..).le

private lemma lower (h : Ready n d g.toTheme) (j) :
    tab.C⁻¹ * shortest g.toTheme * wt g.toTheme (g.tape s) j ≤ step R.cuts j := by
  rw [← le_div_iff₀ (wt_pos ..), ← R.rate_mul]
  refine le_trans (le_mul_of_one_le_left ?_ h.time) ?_
  · exact (mul_pos (inv_pos.mpr tab.pos) (shortest_pos h.K)).le
  · exact mul_le_mul_of_nonneg_left (R.rate_bounds j).1 (g.T_pos _).le

private lemma upper (j) :
    step R.cuts j ≤ g.T 0 * (tab.C * longest g.toTheme) * wt g.toTheme (g.tape s) j := by
  rw [← div_le_iff₀ (wt_pos ..), ← R.rate_mul]
  exact mul_le_mul_of_nonneg_left (R.rate_bounds j).2 (g.T_pos _).le

/-! ## Geometry and clock reading -/

lemma block_slot (hK : 0 < g.K) (j) {u : ℝ} (hu : u ∈ Icc (R.cuts j) (R.cuts (j + 1))) :
    ∃ i < g.K, u ∈ Icc (R.t (g.K * j + i)) (R.t (g.K * j + i + 1)) := by
  rw [cuts, cuts, Nat.mul_succ] at hu
  suffices ∀ k : ℕ, 0 < k → u ≤ R.t (g.K * j + k) →
      ∃ i < k, u ∈ Icc (R.t (g.K * j + i)) (R.t (g.K * j + i + 1)) from
    this g.K hK hu.2
  intro k
  induction k with
  | zero => exact fun hk => False.elim (Nat.lt_irrefl _ hk)
  | succ k ih =>
    intro _ hk
    rcases lt_or_ge u (R.t (g.K * j + k)) with h | h
    · have : 0 < k := Nat.pos_of_ne_zero fun he => h.not_ge (by rw [he, Nat.add_zero]; exact hu.1)
      obtain ⟨i, hi, hg⟩ := ih this h.le
      exact ⟨i, Nat.lt_succ_of_lt hi, hg⟩
    · exact ⟨k, Nat.lt_succ_self _, h, hk⟩

/-- Basic comparison on the full tape. In particular, `Reads` will ensure
that the block cuts exhaust the solution on this side. -/
lemma reads (h : Ready n d g.toTheme) :
    Reads m s x g.b (height g.pal (g.tape s)) R.cuts := by
  refine ⟨h.model _, fun j => R.times _, ⟨_, mul_pos (inv_pos.mpr tab.pos)
    (shortest_pos h.K), R.lower h⟩, ?_, ?_⟩
  · exact ⟨_, mul_pos (g.T_pos 0) (mul_pos tab.pos (longest_pos h.K)), R.upper⟩
  · let f (a : Fin (r + 1)) := (ratioD g.toTheme a) ^ g.K * g.D 0
    have hD : 1 ≤ g.D 0 := by rw [D_zero]; exact one_le_pow₀ (h.ratioD_gt _).le
    obtain ⟨a, ha⟩ := Finite.exists_max f
    have C : tab.C ≤ tab.C * f a := le_mul_of_one_le_right tab.pos.le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (h.ratioD_gt _).le) hD)
    refine ⟨_, tab.pos.trans_le C, ?_⟩
    intro j u hu
    obtain ⟨i, hi, hui⟩ := R.block_slot h.K j hu
    obtain ⟨_, _, hg⟩ := R.geo (g.K * j + i)
    refine Icc_subset_Icc ?_ ?_ (show _ ∈ Icc (g.D (slot g s j i).src / tab.C)
      (tab.C * g.D (slot g s j i).src) from (hg u hui).1)
    · rw [slot_D _ _ _ _ hi, ← mul_assoc _ (g.D 0)]
      refine (div_le_div_of_nonneg_left (span_pos g.toTheme _ _).le tab.pos C).trans
        (div_le_div_of_nonneg_right ?_ tab.pos.le)
      exact le_mul_of_one_le_left (span_pos ..).le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (h.ratioD_gt _).le) hD)
    · rw [slot_D _ _ _ _ hi, ← mul_assoc _ (g.D 0), mul_assoc tab.C (f a)]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_trans ?_ (ha (g.tape s j))) (span_pos ..).le) tab.pos.le
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (h.ratioD_gt _).le (offset_le _ hi)) (g.D_pos _).le

/-! ## Duration errors -/

/-- Approximation by a single positive χ throughout the end.
Errors in the resulting block law are summable. -/
private lemma exists_chi (hc : 0 < g.c) :
    ∃ p, 0 < p ∧ ∀ i, |R.χ i - p| ≤ toll (g.c + i) := by
  obtain ⟨p, hp, h⟩ := proxy 18 hc R.χ (fun i => (R.timing i).χ_mem) (fun i => (R.timing i).drift)
  exact ⟨p, (inv_pos.mpr tab.pos).trans_le hp.1, h⟩

/-- Duration error using any single χ-proxy within `δ` for the block.
`δ` should also dominate the tolerated tail scale. -/
private lemma rate_err (hK : 0 < g.K) (hc : 0 < g.c) (j : ℕ) {p δ : ℝ}
    (ht : toll (g.c + j) ≤ δ) (hp : ∀ i, j ≤ i → |R.χ i - p| ≤ δ) :
    |R.rate j - p * tab.beat g.toTheme s (g.tape s j)| ≤
      (1 + tab.C + tab.C) * δ * longest g.toTheme := by
  let C := 1 + tab.C + tab.C
  have cn : 0 ≤ C := by unfold C; have := tab.pos; positivity
  have dn := (toll_nonneg _).trans ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (base_mem g.toTheme s (g.tape s j)).2
    (mul_nonneg cn dn))
  rw [R.rate_sum, Table.beat, baseTime, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_pos (scaleT_pos ..)]
  refine mul_le_mul_of_nonneg_right ?_ (scaleT_pos ..).le
  rw [← Table.slot_dur _ _ _ _ _ (Finset.mem_range.mp hi)]
  let d := tab.edgeDur g (slot g s j i)
  let v := g.K * j + i
  have vj : j ≤ v := (Nat.le_mul_of_pos_left j hK).trans (Nat.le_add_right _ i)
  have dm : d ∈ Icc tab.C⁻¹ tab.C := tab.dur_mem ..
  have de : err (g.c + v) ≤ δ :=
    (err_le_toll (Nat.add_pos_left hc v)).trans
      ((toll_anti (Nat.add_pos_left hc j) (Nat.add_le_add_left vj g.c)).trans ht)
  rw [add_mul]
  refine (abs_sub_le _ (R.χ v * d) _).trans (add_le_add
    ((R.timing v).estimate.trans (mul_le_mul_of_nonneg_left de
      (add_nonneg zero_le_one tab.pos.le))) ?_)
  rw [← sub_mul, abs_mul, abs_of_pos ((inv_pos.mpr tab.pos).trans_le dm.1), mul_comm tab.C]
  exact mul_le_mul (hp v vj) dm.2 ((inv_pos.mpr tab.pos).le.trans dm.1) dn

/-- Refined duration statement for the full tape. Summable error because
we use the limiting χ of this very run. -/
lemma precise (hK : 0 < g.K) (hc : 0 < g.c) :
    Precise g.b (height g.pal (g.tape s)) R.cuts (g.tape s) := by
  obtain ⟨p, hp, he⟩ := R.exists_chi hc
  refine ⟨fun a => g.T 0 * (p * tab.beat g.toTheme s a),
    fun a => mul_pos (g.T_pos _) (mul_pos hp (tab.beat_pos hK ..)), ?_⟩
  have hs : Summable (fun j =>
      g.T 0 * ((1 + tab.C + tab.C) * toll (g.c + j) * longest g.toTheme)) :=
    (((summable_toll hc).mul_left _).mul_right _).mul_left _
  apply hs.of_norm_bounded
  intro j
  change ‖step R.cuts j / wt g.toTheme (g.tape s) j - _‖ ≤ _
  rw [← R.rate_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (g.T_pos 0)]
  refine mul_le_mul_of_nonneg_left (R.rate_err hK hc j le_rfl (fun i hi => ?_)) (g.T_pos _).le
  exact (he i).trans (toll_anti (Nat.add_pos_left hc j) (Nat.add_le_add_left hi g.c))

end Run

/-! ## Removing the prelude

The full tape starts with a long prelude on each side, of
length `preludeLen c`. We remove it for all output specs.
Crucially the compact volume conclusion fixes a single
central `c`; thus the uniform lower constant in its timing
bounds *may depend* on the prelude length.
-/

def preludeLen (c : ℕ) : ℕ := 2 ^ c

structure Prelude (g : Song r) (s : Side) (e : ℕ → Fin (r + 1)) : Prop where
  start : ∀ i < preludeLen g.c, g.tape s i = g.pal.start s
  rest : ∀ i, g.tape s (preludeLen g.c + i) = e i

/-- Ratio in prelude. -/
def ratio (θ : Theme r) (s : Side) : ℝ := ratioT θ (θ.pal.start s) ^ θ.K

private lemma ratio_pos (θ : Theme r) (s : Side) : 0 < ratio θ s :=
  pow_pos (ratioT_pos ..) _

/-- Weight of first suffix block: deleting prelude means dividing
all suffix weights by this weight. -/
def headWeight (θ : Theme r) (s : Side) (c : ℕ) : ℝ := ratio θ s ^ preludeLen c

lemma headWeight_pos (θ : Theme r) (s : Side) (c : ℕ) : 0 < headWeight θ s c :=
  pow_pos (ratio_pos ..) _

variable {e g s tab} {m : Mass (Fin n)} {x : Phase (Fin n) d}

namespace Prelude

variable (p : Prelude g s e)
include p

private lemma weight_start {i} (hi : i ≤ preludeLen g.c) :
    wt g.toTheme (g.tape s) i = ratio g.toTheme s ^ i := by
  induction i with
  | zero => rw [wt_zero, pow_zero]
  | succ i ih => rw [wt_step, p.start i hi, ih (Nat.le_of_lt hi), pow_succ']; rfl

private lemma weight_rest (i) :
    wt g.toTheme (g.tape s) (preludeLen g.c + i) =
      headWeight g.toTheme s g.c * wt g.toTheme e i := by
  induction i with
  | zero => rw [Nat.add_zero, p.weight_start le_rfl, wt_zero, mul_one]; rfl
  | succ i ih => rw [← Nat.add_assoc, wt_step, wt_step _ e, ih, p.rest, mul_left_comm]

private lemma span_rest (i) :
    span g.toTheme (g.tape s) (preludeLen g.c + i) =
      span g.toTheme (g.tape s) (preludeLen g.c) * span g.toTheme e i := by
  induction i with
  | zero => simp [span, spanD, height_zero]
  | succ i ih => rw [← Nat.add_assoc, span_step, span_step _ e, ih, p.rest, mul_left_comm]

variable {t : ℕ → ℝ}

private lemma lower {c : ℝ} (hl : ∀ j, c * wt g.toTheme (g.tape s) j ≤ step t j) (i) :
    (c * headWeight g.toTheme s g.c) * wt g.toTheme e i ≤ step t (preludeLen g.c + i) := by
  rw [mul_assoc, ← p.weight_rest]
  exact hl _

lemma reads (h : Ready n d g.toTheme) (r : Reads m s x g.b (height g.pal (g.tape s)) t) :
    Reads m s x g.b (height g.pal e) (fun i => t (preludeLen g.c + i)) := by
  refine ⟨h.model _, fun i => r.times _, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, hl⟩ := r.lower
    exact ⟨_, mul_pos hc (headWeight_pos ..), p.lower hl⟩
  · obtain ⟨c, hc, hu⟩ := r.upper
    refine ⟨_, mul_pos hc (headWeight_pos g.toTheme s g.c), fun i => ?_⟩
    change _ ≤ _ * wt g.toTheme e i
    rw [mul_assoc, ← p.weight_rest]
    exact hu _
  · let D := span g.toTheme (g.tape s) (preludeLen g.c)
    have hd : 1 ≤ D := by
      refine le_trans ?_ (r.spanD_strictMono.monotone (Nat.zero_le _))
      simp [spanD, r.zero]
    obtain ⟨c, hc, diam⟩ := r.diam
    have hcd : c ≤ c * D := le_mul_of_one_le_right hc.le hd
    refine ⟨_, hc.trans_le hcd, fun i u hu => ?_⟩
    have hm : m.endDiam s x u ∈
        Icc (D * span g.toTheme e i / c) (c * (D * span g.toTheme e i)) := by
      rw [show D * _ = _ from (p.span_rest i).symm]
      exact diam _ _ hu
    refine Icc_subset_Icc ?_ (mul_assoc ..).ge hm
    exact div_le_div₀ (mul_pos (span_pos ..) (span_pos ..)).le
      (le_mul_of_one_le_left (span_pos ..).le hd) hc hcd

lemma precise (h : Precise g.b (height g.pal (g.tape s)) t (g.tape s)) :
    Precise g.b (height g.pal e) (fun i => t (preludeLen g.c + i)) e := by
  obtain ⟨f, hp, hs⟩ := h
  let w := headWeight g.toTheme s g.c
  have hw : 0 < w := headWeight_pos ..
  refine ⟨fun a => w * f a, fun a => mul_pos hw (hp a), ?_⟩
  refine ((summable_shift hs (preludeLen g.c)).mul_left w).congr ?_
  intro i
  change w * (_ / wt g.toTheme (g.tape s) _ - _) = _
  rw [p.rest, p.weight_rest, mul_sub, div_mul_eq_div_div_swap, mul_div_cancel₀ _ hw.ne']
  rfl

end Prelude

lemma Run.anchor (R : Run m tab g s x) (h : Ready n d g.toTheme) (p : Prelude g s e) :
    Anchored m s x g.b (height g.pal e)
      (tab.C⁻¹ * shortest g.toTheme * headWeight g.toTheme s g.c) := by
  have r := R.reads h
  refine ⟨_, p.reads h r, ?_, p.lower (R.lower h)⟩
  exact R.cuts_zero.ge.trans (r.strictMono.monotone (Nat.zero_le _))

/-! ## Lifetime approximation

In case a finite lifetime is possible, the prelude has strictly decaying
weights; we bound the suffix influence using a budget `B` on its total
weight (suffix in its own units), assumed per actual suffix. The budget
only needs to be uniform at a single fixed invariant input in this application.
-/

/-- If an end has finite life, central time is one and the
prelude weights decrease geometrically. -/
lemma Ready.finite {g : Song r} (h : Ready n d g.toTheme) (s : Side)
    (hs : Summable (wt g.toTheme e)) :
    g.T 0 = 1 ∧ ratio g.toTheme s < 1 := by
  rcases h.center with ⟨hc, hp⟩ | h
  · constructor
    · have ha : (g.pal.θ g.pal.central : ℝ) = 1 / 3 := by
        rw [hc, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      rw [T_zero, ratioT_eq, slope, ha]
      norm_num
    · refine pow_lt_one₀ (ratioT_pos ..).le ?_ h.K.ne'
      rw [ratioT_eq]
      exact Real.rpow_lt_one_of_one_lt_of_neg (g.one_lt_R h.stride) (neg_neg_of_pos (hp s))
  · have hx i : 1 ≤ wt g.toTheme e i := by
      induction i with
      | zero => exact (wt_zero ..).ge
      | succ i ih =>
        rw [wt_step]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (ratioT_one_le (h.2 _))) ih
    exact (not_le_of_gt zero_lt_one (ge_of_tendsto' hs.tendsto_atTop_zero hx)).elim

namespace Table

def preMass (θ : Theme r) (s : Side) (c : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (preludeLen c), ratio θ s ^ i

def tick (tab : Table r) (θ : Theme r) (s : Side) : ℝ :=
  tab.center * tab.beat θ s (θ.pal.start s)

/-- Time targeted in windows argument (arbitrary positive target if
finite life is ruled out by the central parameters). -/
def target (tab : Table r) (θ : Theme r) (s : Side) : ℝ :=
  if ratio θ s < 1 then tab.tick θ s * (1 - ratio θ s)⁻¹ else 1

def tickError (tab : Table r) (θ : Theme r) (δ : ℝ) : ℝ :=
  (1 + tab.C + tab.C) * (3 * δ) * longest θ

/-- Ready for lifetime targeting: sum of three error terms is within the
timing allowance L. Terms pay respectively for the entire suffix
(on budget B), prelude duration errors (χ tolerance δ), and the
finite length of the prelude (vs infinite geometric series). -/
def Safe (tab : Table r) (θ : Theme r) (s : Side) (B L δ : ℝ) (c : ℕ) : Prop :=
  ratio θ s < 1 →
    tab.C * longest θ * (headWeight θ s c * B) +
      (tab.tickError θ δ * preMass θ s c +
        |tab.tick θ s * preMass θ s c - tab.target θ s|) ≤ L

variable (tab)

lemma target_pos (hK : 0 < θ.K) (s : Side) : 0 < tab.target θ s := by
  unfold target
  split
  · exact mul_pos (mul_pos tab.center_pos (tab.beat_pos hK ..))
      (inv_pos.mpr (sub_pos.mpr ‹_›))
  · exact zero_lt_one

/-- For small enough requested χ windows, at all sufficiently large
central scales we are ready to time finite ends to within `L`. -/
lemma safe (θ : Theme r) (s : Side) (B : ℝ) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ δ in 𝓝 0, ∀ᶠ c in atTop, tab.Safe θ s B L δ c := by
  by_cases h : ratio θ s < 1
  swap
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h' => (h h').elim
  let D := (1 - ratio θ s)⁻¹
  have small : Tendsto (fun δ => tab.tickError θ δ * D) (𝓝 0) (𝓝 0) := by
    have co : Continuous (fun δ => tab.tickError θ δ * D) := by
      unfold tickError
      fun_prop
    simpa only [tickError, mul_zero, zero_mul] using co.tendsto 0
  have n : Tendsto preludeLen atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hw : Tendsto (headWeight θ s) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_pos ..).le h).comp n
  have hm : Tendsto (preMass θ s) atTop (𝓝 D) :=
    (hasSum_geometric_of_lt_one (ratio_pos ..).le h).tendsto_sum_nat.comp n
  have ht : Tendsto (fun c => tab.tick θ s * preMass θ s c) atTop (𝓝 (tab.target θ s)) := by
    rw [target, ite_eq_left h]
    exact hm.const_mul _
  filter_upwards [small.eventually_lt_const hL] with δ hδ
  have lim := ((hw.mul_const B).const_mul (tab.C * longest θ)).add
    ((hm.const_mul (tab.tickError θ δ)).add (ht.sub_const (tab.target θ s)).abs)
  rw [sub_self, abs_zero, add_zero, zero_mul, mul_zero, zero_add] at lim
  exact (lim.eventually_le_const hδ).mono fun _ hv _ => hv

end Table

open Table

namespace Run

variable (R : Run m tab g s x)

/-- Timing error over just the prelude. -/
private lemma time_prelude (p : Prelude g s e) (hK : 0 < g.K) (hc : 0 < g.c)
    (hone : g.T 0 = 1) {δ : ℝ} (ht : toll g.c ≤ δ)
    (hδ : |R.χ 0 - tab.center| ≤ δ) :
    |R.cuts (preludeLen g.c) - tab.tick g.toTheme s * preMass g.toTheme s g.c| ≤
      tab.tickError g.toTheme δ * preMass g.toTheme s g.c := by
  obtain ⟨z, _, hp⟩ := R.exists_chi hc
  have ht' i : toll (g.c + i) ≤ δ := (toll_anti hc (Nat.le_add_right _ _)).trans ht
  have h3 i : |R.χ i - tab.center| ≤ 3 * δ := by
    have hz : |z - R.χ 0| ≤ δ := (abs_sub_comm ..).trans_le ((hp 0).trans (ht' 0))
    rw [show 3 * δ = δ + (δ + δ) by ring]
    exact (abs_sub_le _ z _).trans (add_le_add ((hp i).trans (ht' i))
      ((abs_sub_le _ _ _).trans (add_le_add hz hδ)))
  have sum := sum_step R.cuts (preludeLen g.c)
  rw [R.cuts_zero, sub_zero] at sum
  rw [← sum, preMass, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro j hj
  have h := Finset.mem_range.mp hj
  have mul := R.rate_mul j
  rw [hone, one_mul, eq_div_iff (wt_pos ..).ne'] at mul
  rw [← p.weight_start h.le, ← mul, ← sub_mul, abs_mul, abs_of_pos (wt_pos ..),
    tick, ← p.start j h]
  refine mul_le_mul_of_nonneg_right (R.rate_err hK hc j ?_ (fun i _ => h3 i)) (wt_pos ..).le
  exact (ht' j).trans (le_mul_of_one_le_left ((toll_nonneg _).trans ht) (by norm_num))

/-- Targeting estimate, uniform even as the suffix varies within budget. -/
lemma lifetime (p : Prelude g s e) (h : Ready n d g.toTheme) (hc : 0 < g.c)
    {δ : ℝ} (ht : toll g.c ≤ δ) (hδ : |R.χ 0 - tab.center| ≤ δ)
    {B L : ℝ} (hb : ∑' i, wt g.toTheme e i ≤ B) (safe : tab.Safe g.toTheme s B L δ g.c)
    (hf : (m.vf d).life s x ≠ ⊤) :
    |((m.vf d).life s x).toReal - tab.target g.toTheme s| ≤ L := by
  have r := R.reads h
  have hs : Summable (wt g.toTheme (g.tape s)) := r.finite_iff.mp hf
  obtain ⟨hone, hq⟩ := h.finite (g := g) s hs
  have head := R.time_prelude p h.K hc hone ht hδ
  refine (abs_sub_le _ _ _).trans ((add_le_add ?_
    ((abs_sub_le _ _ _).trans (add_le_add head le_rfl))).trans (safe hq))
  have hu := R.upper
  rw [hone, one_mul] at hu
  have tail := hasSum_le (fun _ => hu _) (r.hasSum_tail hs (preludeLen g.c))
    ((summable_shift hs _).hasSum.mul_left _)
  rw [abs_of_pos (sub_pos.mpr (r.cut_lt hf _))]
  refine tail.trans (mul_le_mul_of_nonneg_left ?_ (mul_pos tab.pos (longest_pos h.K)).le)
  simp only [p.weight_rest, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (headWeight_pos ..).le

end Run

end OAI.MathematicalPhysics.NewtonianGravity.One.Volume
