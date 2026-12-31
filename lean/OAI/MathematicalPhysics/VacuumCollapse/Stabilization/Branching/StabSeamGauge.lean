module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Tape
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Budgets for the linearized seam

* `volume` for inputs (`Drive`); includes a tape budget with longitudinal
  footprint parameter R and growth parameter g (both rather insensitive to
  the *level* j). Force budget concerns any spatially periodic extension,
  measured only on the given time slab T. `τ.vol`: same, for a `Take`, with
  default g; R is still free.
* `τ.loud`: a gauge for the whole line, exponential rate r (positive
  for forward growth), using `vol` on overlapping period slabs.
* `Body.volume` for outputs. To this one can add control on seam states.

Also `Page.Wrap`, the standing admissibility of a single page; elementary
facts about twisted periodicity and the corresponding input budgets.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching

open SmoothBranching.EAlg Set
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf}

namespace Page
open SmoothBranching.Page

def Wrap (p : Page) : Prop := ∃ R, 0 < R ∧ In R p

@[simp] theorem wrap_zero : Wrap 0 := ⟨1, zero_lt_one, in_zero _⟩

theorem Built.wrap {p : Page} (hp : Built θ p) : Wrap p := hp.exists_in

theorem Wrap.add {p q : Page} (hp : Wrap p) (hq : Wrap q) : Wrap (p + q) :=
  let ⟨R, hR, pR⟩ := hp
  let ⟨S, hS, qS⟩ := hq
  ⟨max R S, hR.trans_le (le_max_left ..),
    (pR.mono hR (le_max_left ..)).add (qS.mono hS (le_max_right ..))⟩

theorem Wrap.smul {p : Page} (hp : Wrap p) (a : ℝ) : Wrap (a • p) :=
  let ⟨R, hR, pR⟩ := hp
  ⟨R, hR, pR.smul a⟩

def wrapped : Submodule ℝ Page where
  carrier := {p | Wrap p}
  zero_mem' := wrap_zero
  add_mem' := Wrap.add
  smul_mem' a _ hp := Wrap.smul hp a

theorem Wrap.neg {p : Page} (hp : Wrap p) : Wrap (-p) := wrapped.neg_mem hp

theorem Wrap.sub {p q : Page} (hp : Wrap p) (hq : Wrap q) : Wrap (p - q) :=
  wrapped.sub_mem hp hq

theorem ink_mem {k : ℕ} {R : ℝ} {p : Page} : (ink k R).mem p ↔ In R p :=
  ⟨fun ⟨_, hp⟩ => hp.1, fun hp => ⟨_, hp, le_rfl⟩⟩

theorem wrap_cx {p : Cx Page} (hp : ∀ w, Wrap (p w)) (k : ℕ) :
    ∃ R, 0 < R ∧ (ink k R).cx.mem p :=
  let ⟨R, hR, pr⟩ := hp 1
  let ⟨S, hS, pi⟩ := hp (-Complex.I)
  ⟨max R S, hR.trans_le (le_max_left ..), (ink_valid _ _).cx_mem.mpr
    ⟨ink_mem.mpr (pr.mono hR (le_max_left ..)), ink_mem.mpr (pi.mono hS (le_max_right ..))⟩⟩

end Page

def Turf.gain (θ : Turf) : ℝ := 40 * θ.B / θ.S

theorem Turf.gain_nonneg (θ : Turf) : 0 ≤ θ.gain := by unfold gain; positivity

namespace Stab
open SmoothBranching.Stab

/-! ## Gauges -/

def DrumForce (θ : Turf) (j : ℝ) (T : Set ℝ) : Gauge (Ground (Ten ℝ)) :=
  (Ground.WS (j - 1) 0 T).both (Ground.Iso (θ.S * 98 / 100) T)

def volume (θ : Turf) (P j : ℝ) (T : Set ℝ) (R g : ℝ) : Gauge Drive :=
  ⟨fun d M => DrumForce θ j T d.force M ∧ Cusp.tape θ P g R d.tape M ∧ ‖d.rates‖ ≤ M⟩

def wide (P : ℝ) : Set ℝ := Icc (-P) (2 * P)

def loudGauge (θ : Turf) (P j R g r : ℝ) : Gauge Drive :=
  ⟨fun d M => ∀ n, volume θ P j (wide P) R g (Drive.shift P n d)
    (M * Green.weight (r * P) n)⟩

def Body.volume (θ : Turf) (T : Set ℝ) : Gauge (Body θ) :=
  ⟨fun b M => Ground.Iso (θ.S * 97 / 100) T b.u M ∧
    Gauge.ofNorm.cube (θ.S * 96 / 100) T b.slots M⟩

namespace Take

abbrev vol (τ : Take θ) (j : ℝ) (T : Set ℝ) (R : ℝ) :=
  volume θ τ.P j T R θ.gain

abbrev loud (τ : Take θ) (j R r : ℝ) :=
  loudGauge θ τ.P j R θ.gain r

def Spool (τ : Take θ) (p : ℤ → Page) : Prop :=
  ∃ R, 0 < R ∧ (Cusp.tape θ τ.P θ.gain R).mem p

/-- Local eligibility everywhere (common page footprint). -/
def Loud (τ : Take θ) (j R : ℝ) (d : Drive) : Prop :=
  0 < R ∧ ∀ n, (τ.vol j (wide τ.P) R).mem (Drive.shift τ.P n d)

def Admit (τ : Take θ) (j : ℝ) (d : Drive) : Prop :=
  ∃ R, τ.Loud j R d

end Take

variable {P j j' R S g g' r M : ℝ} {T U : Set ℝ}

theorem drum_valid : (DrumForce θ j T).Valid :=
  Ground.WS_valid.both Ground.Iso_valid

theorem volume_valid : (volume θ P j T R g).Valid :=
  (drum_valid.pull (map_add Drive.force) (map_smul _)).both
    (((Cusp.tape_valid ..).pull (map_add Drive.tape) (map_smul _)).both
      (Gauge.ofNorm_valid.pull (map_add Drive.rates) (map_smul _)))

theorem Body.volume_valid : (volume θ T).Valid :=
  (Ground.Iso_valid.pull (map_add Body.u) (map_smul _)).both
    ((Gauge.ofNorm_valid.cube ..).pull (map_add Body.slots) (map_smul _))

open SmoothBranching.Green

theorem loudGauge_valid : (loudGauge θ P j R g r).Valid where
  nonneg _ _ h := by simpa using volume_valid.nonneg (h 0)
  mono _ _ _ h e n := volume_valid.mono (h n) (mul_le_mul_of_nonneg_right e (w_nn ..))
  closed _ _ h n := by
    apply volume_valid.closed
    intro _ hd
    simpa only [div_mul_cancel₀ _ (w_pos ..).ne'] using h _ ((lt_div_iff₀ (w_pos ..)).mpr hd) n
  zero n := by rw [map_zero, zero_mul]; exact volume_valid.zero
  add _ _ _ _ h k n := by rw [map_add, add_mul]; exact volume_valid.add (h n) (k n)
  smul _ _ _ h n := by rw [map_smul, mul_assoc]; exact volume_valid.smul _ (h n)

variable {d : Drive} {b : Body θ}

theorem volume_iff : volume θ P j T R g d M ↔
    DrumForce θ j T d.force M ∧ Cusp.tape θ P g R d.tape M ∧ ‖d.rates‖ ≤ M := .rfl

theorem Body.volume_iff : volume θ T b M ↔
    Ground.Iso (θ.S * 97 / 100) T b.u M ∧
      Gauge.ofNorm.cube (θ.S * 96 / 100) T b.slots M := .rfl

theorem Body.volume_restrict (h : volume θ T b M) (hU : U ⊆ T) : volume θ U b M :=
  ⟨Ground.Iso_mono h.1 hU, Gauge.cube_mono h.2 hU⟩

theorem Body.volume_zero (h : volume θ T b 0) : EqOn b.u 0 T ∧ EqOn b.slots 0 T :=
  ⟨fun _ ht => funext fun x => norm_le_zero_iff.mp (Ground.Iso_eval h.1 ht x),
   fun _ ht => norm_le_zero_iff.mp (Gauge.cube_apply h.2 ht)⟩

theorem volume_restrict (h : volume θ P j T R g d M) (hU : U ⊆ T) :
    volume θ P j U R g d M :=
  ⟨⟨Ground.WS_mono h.1.1 hU, Ground.Iso_mono h.1.2 hU⟩, h.2⟩

theorem volume_down (h : volume θ P j T R g d M) (hj : j' ≤ j) :
    volume θ P j' T R g d M :=
  ⟨⟨Ground.WS_of_le h.1.1 (by gcongr) le_rfl, h.1.2⟩, h.2⟩

theorem volume_mono (h : volume θ P j T R g d M) (hR : 0 < R) (hS : R ≤ S) (hg : g ≤ g') :
    volume θ P j T S g' d M :=
  ⟨h.1, Cusp.tape_mono h.2.1 hR hS hg, h.2.2⟩

theorem volume_accel {f : Ground (Ten ℝ)} (h : DrumForce θ j T f M) :
    volume θ P j T R g (Drive.accel f) M :=
  ⟨h, (volume_valid.zero_of_nonneg (drum_valid.nonneg h)
    : volume θ P j T R g 0 M).2⟩

theorem volume_signal {p : ℤ → Page} (h : Cusp.tape θ P g R p M) :
    volume θ P j T R g (Drive.signal p) M :=
  have hm := (Cusp.tape_valid ..).nonneg h
  ⟨drum_valid.zero_of_nonneg hm, h, by simpa⟩

theorem volume_rate {a : Frame.Rates} (h : ‖a‖ ≤ M) :
    volume θ P j T R g (Drive.rate a) M :=
  have hm := (norm_nonneg _).trans h
  ⟨drum_valid.zero_of_nonneg hm, (Cusp.tape_valid ..).zero_of_nonneg hm, h⟩

theorem loudGauge_down (h : loudGauge θ P j R g r d M) (hj : j' ≤ j) :
    loudGauge θ P j' R g r d M :=
  fun n => volume_down (h n) hj

theorem loudGauge_shift (h : loudGauge θ P j R g r d M) (m : ℤ) :
    loudGauge θ P j R g r (Drive.shift P m d) (M * weight (r * P) m) := by
  intro n
  rw [Drive.shift_shift, mul_right_comm, mul_assoc, ← w_add]
  exact h _

theorem loudGauge_local (h : loudGauge θ P j R g r d M) :
    volume θ P j (wide P) R g d M := by simpa using h 0

namespace Take

variable {τ : Take θ}

theorem vol_valid : (τ.vol j T R).Valid := volume_valid

theorem loud_valid : (τ.loud j R r).Valid := loudGauge_valid

theorem Loud.of_ball (hR : 0 < R) (hd : τ.loud j R r d M) : τ.Loud j R d :=
  ⟨hR, fun n => ⟨_, hd n⟩⟩

theorem Loud.down (h : τ.Loud j R d) (hj : j' ≤ j) : τ.Loud j' R d :=
  ⟨h.1, fun n => let ⟨_, hm⟩ := h.2 n; ⟨_, volume_down hm hj⟩⟩

theorem Loud.mono (h : τ.Loud j R d) (hS : R ≤ S) : τ.Loud j S d :=
  ⟨h.1.trans_le hS, fun n => let ⟨_, hm⟩ := h.2 n; ⟨_, volume_mono hm h.1 hS le_rfl⟩⟩

theorem Loud.shift (h : τ.Loud j R d) (m : ℤ) : τ.Loud j R (Drive.shift τ.P m d) :=
  ⟨h.1, fun n => by rw [Drive.shift_shift]; exact h.2 _⟩

theorem Loud.vol (h : τ.Loud j R d) : (τ.vol j (wide τ.P) R).mem d := by simpa using h.2 0

theorem Spool.zero : τ.Spool 0 :=
  ⟨_, zero_lt_one, (Cusp.tape_valid ..).zero_mem⟩

theorem Spool.const {p : Page} (hp : Page.Wrap p) : τ.Spool (fun _ => p) :=
  let ⟨_, hR, hp⟩ := hp
  ⟨_, hR, _, Cusp.tape_const hp θ.gain_nonneg⟩

theorem Spool.shift {p : ℤ → Page} (hp : τ.Spool p) (i : ℤ) :
    τ.Spool (fun j => p (j + i)) :=
  let ⟨_, hR, _, hp⟩ := hp
  ⟨_, hR, _, Cusp.tape_shift hp i⟩

theorem Spool.of_ball (hR : 0 < R) (hd : τ.vol j T R d M) : τ.Spool d.tape :=
  ⟨_, hR, _, hd.2.1⟩

theorem Admit.spool (h : τ.Admit j d) : τ.Spool d.tape :=
  let ⟨_, h⟩ := h
  let ⟨_, hv⟩ := h.vol
  .of_ball h.1 hv

theorem Admit.down (h : τ.Admit j d) (hj : j' ≤ j) : τ.Admit j' d :=
  let ⟨_, h⟩ := h; ⟨_, h.down hj⟩

theorem Admit.shift (h : τ.Admit j d) (m : ℤ) : τ.Admit j (Drive.shift τ.P m d) :=
  let ⟨_, h⟩ := h; ⟨_, h.shift m⟩

theorem Admit.of_ball (hR : 0 < R) (hd : τ.loud j R r d M) : τ.Admit j d :=
  ⟨_, Loud.of_ball hR hd⟩

theorem Admit.zero : τ.Admit j 0 :=
  Admit.of_ball (r := 0) zero_lt_one loud_valid.zero

end Take

/-! ## Pure tones -/

theorem loudGauge_loop {p : Page} (hp : Page.ink (θ.S ^ 4) R p M) (hg : 0 ≤ g) :
    loudGauge θ P j R g 0 (Drive.loop p) M := by
  intro n
  rw [Drive.shift_loop]
  simpa only [zero_mul, weight, mul_zero, Real.exp_zero, mul_one] using
    (volume_valid.mono (volume_signal (Cusp.tape_const hp.1 hg)) hp.2 :
      volume θ P j (wide P) R g (Drive.loop p) M)

theorem loudGauge_rate {a : Frame.Rates} (ha : ‖a‖ ≤ M) :
    loudGauge θ P j R g 0 (Drive.rate a) M := by
  intro n
  rw [Drive.shift_rate, zero_mul, weight, mul_zero, Real.exp_zero, mul_one]
  exact volume_rate ha

variable {z : ℂ}

theorem zpow_norm (hz : ‖z‖ = Real.exp r) (n : ℤ) :
    ‖z ^ n‖ = weight r n := by
  rw [norm_zpow, hz, weight]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zpow, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.exp_int_mul]

theorem loudGauge_wind {p : Cx Page} (hz : ‖z‖ = Real.exp (r * P)) (hg : |r| ≤ g)
    (hp : (Page.ink (θ.S ^ 4) R).cx p M) :
    (loudGauge θ P j R g r).cx (Drive.wind z p) M := by
  refine loudGauge_valid.cx_unit_iff.mpr fun w hw n => ?_
  rw [Drive.wind_apply, Drive.shift_signal]
  apply volume_signal
  intro k
  have hm := (Page.ink_valid ..).cx.nonneg hp
  refine (Page.ink_valid ..).mono (Gauge.cx_apply hp (w * z ^ (k + n))) ?_
  rw [norm_mul, zpow_norm hz, w_add, mul_assoc M (weight _ n)]
  refine mul_le_mul_of_nonneg_left ?_ hm
  calc
    _ ≤ weight (r * P) k * weight (r * P) n :=
      mul_le_of_le_one_left (mul_nonneg (w_nn ..) (w_nn ..)) hw
    _ ≤ _ := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (w_nn ..)
      apply Real.exp_le_exp.mpr
      rw [mul_left_comm]
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hg (abs_nonneg _)

namespace Take

variable {τ : Take θ}

theorem admit_loop {p : Page} (hp : Page.Wrap p) :
    τ.Admit j (Drive.loop p) :=
  let ⟨_, hR, h⟩ := hp
  let ⟨_, he⟩ := (Page.ink_mem (k := θ.S ^ 4)).mpr h
  Admit.of_ball hR (loudGauge_loop he θ.gain_nonneg)

theorem admit_wind {p : Cx Page} (hp : ∀ w, Page.Wrap (p w))
    (hz : ‖z‖ = Real.exp (r * τ.P)) (hr : |r| ≤ θ.gain) (w : ℂ) :
    τ.Admit j (Drive.wind z p w) :=
  let ⟨_, hR, _, he⟩ := Page.wrap_cx hp (θ.S ^ 4)
  Admit.of_ball hR (Gauge.cx_apply (loudGauge_wind hz hr he) w)

end Take

namespace Song
open SmoothBranching.Stab.Song

theorem shift_fixed {s : Song θ} (hs : shift P 1 s = s) (n : ℤ) :
    shift P n s = s := by
  induction n using Int.induction_on with
  | zero => exact shift_zero ..
  | succ _ ih => rw [← shift_shift, hs, ih]
  | pred k ih =>
    calc
      _ = shift P (-k - 1) (shift P 1 s) := by rw [hs]
      _ = _ := by rw [shift_shift, sub_add_cancel, ih]

private theorem compose (s : Cx (Song θ)) (P : ℝ) (m n : ℤ) :
    Cx.map (shift P m) (Cx.map (shift P n) s) = Cx.map (shift P (m + n)) s :=
  Cx.ext fun _ => shift_shift ..

theorem shift_echo {s : Cx (Song θ)} (hz : z ≠ 0)
    (hs : Cx.map (shift P 1) s = z • s) (n : ℤ) :
    Cx.map (shift P n) s = z ^ n • s := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, one_smul]
    exact Cx.ext fun _ => shift_zero ..
  | succ _ ih =>
    rw [← compose, hs, map_smul, ih, smul_smul, zpow_add₀ hz, zpow_one, mul_comm]
  | pred _ ih =>
    apply smul_right_injective _ hz
    beta_reduce
    rw [← map_smul, ← hs, compose, sub_add_cancel, ih, smul_smul, mul_comm,
        ← zpow_add_one₀ hz, sub_add_cancel]

end Song

/-! ## Admissible intervals -/

namespace Take

def Start (τ : Take θ) (fb : Bool) (a : ℝ) : Prop :=
  fb = true → ∃ n : ℤ, a = n * τ.setup.span

def StageOn (τ : Take θ) (fb : Bool) (T : Set ℝ) : Prop :=
  fb = true → T = univ ∨ ∃ a b, T = Icc a b ∧ τ.Start fb a

variable {τ : Take θ} {fb : Bool}

theorem Start.zero : τ.Start fb 0 := fun _ => ⟨0, by simp⟩

theorem Start.free {a : ℝ} : τ.Start false a := by intro h; cases h

theorem StageOn.free {T : Set ℝ} : τ.StageOn false T := by intro h; cases h

theorem StageOn.univ : τ.StageOn fb univ := fun _ => Or.inl rfl

theorem Start.stage {a b : ℝ} (h : τ.Start fb a) : τ.StageOn fb (Icc a b) :=
  fun _ => Or.inr ⟨_, _, rfl, h⟩

theorem StageOn.zero {b : ℝ} : τ.StageOn fb (Icc 0 b) := Start.zero.stage

end Take

end Stab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
