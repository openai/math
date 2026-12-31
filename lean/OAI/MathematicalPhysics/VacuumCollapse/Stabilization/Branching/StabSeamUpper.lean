module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Twists, columns and circles

Theory over a fixed take (see Hc–Hf). The faults to correct are for
the true seam map. `PinAPI` is the dimension test for correcting by
tape columns. `CircleAPI` handles continuation, and control simultaneously
on the entire circle. `RepriseAPI` is for period-multiplication.

Also:
* Slab-to-twist correspondence (echo iff exact treatment of fault).
* Upgrade of twist regularity via cold splitting/resolvent of fast part.
-/

set_option autoImplicit false
set_option genSizeOf false

public section

noncomputable section

namespace Stab
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Set SmoothBranching.Ultra
open Real (exp)
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf}

/-! ## Basic linearity -/

namespace Take

variable [Tracks] [StateAPI] {τ : Take θ}

theorem Plays.zero : τ.Plays 0 :=
  ⟨Submodule.zero_mem _, by rw [map_zero]; exact st_valid.zero_mem⟩

theorem Plays.add {s s'} (h : τ.Plays s) (h' : τ.Plays s') : τ.Plays (s + s') :=
  ⟨Submodule.add_mem _ h.1 h'.1, by rw [map_add]; exact st_valid.add_mem h.2 h'.2⟩

theorem Plays.smul {s} (h : τ.Plays s) (a : ℝ) : τ.Plays (a • s) :=
  ⟨Submodule.smul_mem _ a h.1, by rw [map_smul]; exact st_valid.smul_mem a h.2⟩

theorem Plays.sub {s s'} (h : τ.Plays s) (h' : τ.Plays s') : τ.Plays (s - s') :=
  ⟨Submodule.sub_mem _ h.1 h'.1, by rw [map_sub]; exact st_valid.sub_mem h.2 h'.2⟩

end Take

/-! ## Echoes and loops -/

namespace Take

variable [Tracks]

/-- An echo: twisted solution with starting (hence ending) state at mid
level, for prescribed drive. Includes the wind as special case. -/
@[expose] def Echo (τ : Take θ) (z : ℂ) (d : Cx Drive) (s : Cx (Song θ)) : Prop :=
  Cx.map Song.drive s = d ∧
    Cx.map (Song.shift τ.P 1) s = z • s ∧ ∀ w, τ.Plays (s w)

/-- The real periodic variant. -/
@[expose] def Chorus (τ : Take θ) (d : Drive) (s : Song θ) : Prop :=
  s.drive = d ∧ Song.shift τ.P 1 s = s ∧ τ.Plays s

abbrev Twists (τ : Take θ) (z : ℂ) (d : Cx Drive) : Prop :=
  Cx.map (Drive.shift τ.P 1) d = z • d

abbrev datum (τ : Take θ) := Cx.map (τ.slice 0)

variable {τ : Take θ} {z : ℂ} {d : Cx Drive} {s : Cx (Song θ)} {p : Cx Page}

theorem Wind.echo (h : τ.Wind z p s) : τ.Echo z (Drive.wind z p) s := h

theorem Loop.chorus {b r} (h : τ.Loop b r) : τ.Chorus (Drive.loop b) r := h

theorem Echo.probe (h : τ.Echo 1 d s) (w : ℂ) : τ.Chorus (d w) (s w) :=
  ⟨h.1 ▸ rfl, congrArg (· w) (show _ = s by simpa using h.2.1), h.2.2 w⟩

theorem Wind.loop (h : τ.Wind 1 p s) (w : ℂ) : τ.Loop (p w) (s w) :=
  have ht : τ.Echo 1 (Cx.map Drive.loop p) s := Drive.wind_one p ▸ h.echo
  ht.probe w

theorem Echo.csmul (h : τ.Echo z d s) (a : ℂ) : τ.Echo z (a • d) (a • s) :=
  ⟨by rw [map_smul, h.1], by rw [map_smul, h.2.1, smul_comm], fun _ => h.2.2 _⟩

theorem Wind.csmul (h : τ.Wind z p s) (a : ℂ) : τ.Wind z (a • p) (a • s) :=
  show τ.Echo .. from map_smul (Drive.wind z) a p ▸ h.echo.csmul a

theorem Echo.smul (h : τ.Echo z d s) (a : ℝ) : τ.Echo z (a • d) (a • s) := by
  simpa only [algebraMap_smul] using h.csmul (algebraMap ℝ ℂ a)

theorem Wind.smul (h : τ.Wind z p s) (a : ℝ) : τ.Wind z (a • p) (a • s) := by
  simpa only [algebraMap_smul] using h.csmul (algebraMap ℝ ℂ a)

theorem Echo.twists (h : τ.Echo z d s) : τ.Twists z d := by
  rw [Twists, ← h.1, ← map_smul, ← h.2.1]; rfl

variable [StateAPI]

theorem Echo.mid (h : τ.Echo z d s) : (stGauge θ θ.mid).cx.mem (τ.datum s) :=
  st_valid.cx_mem.mpr ⟨(h.2.2 _).2, (h.2.2 _).2⟩

theorem Echo.zero : τ.Echo z 0 0 :=
  ⟨map_zero _, by rw [map_zero, smul_zero], fun _ => Plays.zero⟩

theorem Echo.add {d' s'} (h : τ.Echo z d s) (h' : τ.Echo z d' s') :
    τ.Echo z (d + d') (s + s') :=
  ⟨by rw [map_add, h.1, h'.1], by rw [map_add, h.2.1, h'.2.1, smul_add],
    fun w => (h.2.2 w).add (h'.2.2 w)⟩

theorem Echo.sub {d' s'} (h : τ.Echo z d s) (h' : τ.Echo z d' s') :
    τ.Echo z (d - d') (s - s') :=
  ⟨by rw [map_sub, h.1, h'.1], by rw [map_sub, h.2.1, h'.2.1, smul_sub],
    fun w => (h.2.2 w).sub (h'.2.2 w)⟩

theorem Wind.zero : τ.Wind z 0 0 :=
  show τ.Echo .. from map_zero (Drive.wind z) ▸ Echo.zero

theorem Wind.add {p' s'} (h : τ.Wind z p s) (h' : τ.Wind z p' s') :
    τ.Wind z (p + p') (s + s') :=
  show τ.Echo .. from map_add (Drive.wind z) p p' ▸ h.echo.add h'.echo

theorem Wind.sub {p' s'} (h : τ.Wind z p s) (h' : τ.Wind z p' s') :
    τ.Wind z (p - p') (s - s') :=
  show τ.Echo .. from map_sub (Drive.wind z) p p' ▸ h.echo.sub h'.echo

section Real

variable {f g : Drive} {r t : Song θ} {b c : Page}

theorem Chorus.zero : τ.Chorus 0 0 :=
  ⟨map_zero _, map_zero _, Plays.zero⟩

theorem Chorus.smul (h : τ.Chorus f r) (a : ℝ) : τ.Chorus (a • f) (a • r) :=
  ⟨by rw [map_smul, h.1], by rw [map_smul, h.2.1], h.2.2.smul a⟩

theorem Chorus.add (h : τ.Chorus f r) (h' : τ.Chorus g t) :
    τ.Chorus (f + g) (r + t) :=
  ⟨by rw [map_add, h.1, h'.1], by rw [map_add, h.2.1, h'.2.1], h.2.2.add h'.2.2⟩

theorem Chorus.sub (h : τ.Chorus f r) (h' : τ.Chorus g t) :
    τ.Chorus (f - g) (r - t) :=
  ⟨by rw [map_sub, h.1, h'.1], by rw [map_sub, h.2.1, h'.2.1], h.2.2.sub h'.2.2⟩

theorem Loop.zero : τ.Loop 0 0 :=
  show τ.Chorus .. from map_zero Drive.loop ▸ Chorus.zero

theorem Loop.smul (h : τ.Loop b r) (a : ℝ) : τ.Loop (a • b) (a • r) :=
  show τ.Chorus .. from map_smul Drive.loop a b ▸ h.chorus.smul a

theorem Loop.add (h : τ.Loop b r) (h' : τ.Loop c t) :
    τ.Loop (b + c) (r + t) :=
  show τ.Chorus .. from map_add Drive.loop b c ▸ h.chorus.add h'.chorus

theorem Loop.sub (h : τ.Loop b r) (h' : τ.Loop c t) :
    τ.Loop (b - c) (r - t) :=
  show τ.Chorus .. from map_sub Drive.loop b c ▸ h.chorus.sub h'.chorus

omit [StateAPI] in
theorem echo_one : τ.Echo 1 d s ↔ ∀ w, τ.Chorus (d w) (s w) :=
  ⟨Echo.probe, fun h => ⟨Cx.ext fun w => (h w).1, by rw [one_smul]; exact Cx.ext fun w => (h w).2.1,
    fun w => (h w).2.2⟩⟩

omit [StateAPI] in
theorem wind_one : τ.Wind 1 p s ↔ ∀ w, τ.Loop (p w) (s w) := by
  change τ.Echo .. ↔ _
  rw [echo_one, Drive.wind_one]; rfl

theorem Chorus.single (h : τ.Chorus f r) :
    τ.Echo 1 (Cx.single f) (Cx.single r) := echo_one.mpr fun w => by simpa using h.smul w.re

theorem Loop.single (h : τ.Loop b r) :
    τ.Wind 1 (Cx.single b) (Cx.single r) := wind_one.mpr fun w => by simpa using h.smul w.re

end Real

end Take

/-! ## From a fault equation to an echo -/

namespace Take

variable {τ : Take θ} {z : ℂ} {d : Cx Drive}

private theorem twist_add (τ : Take θ) (m n : ℤ) (d : Cx Drive) :
    Cx.map (Drive.shift τ.P m) (Cx.map (Drive.shift τ.P n) d) =
      Cx.map (Drive.shift τ.P (m + n)) d :=
  Cx.ext fun _ => Drive.shift_shift ..

theorem Twists.shift (h : τ.Twists z d) (hz : z ≠ 0) (n : ℤ) :
    Cx.map (Drive.shift τ.P n) d = z ^ n • d := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, one_smul]
    exact Cx.ext fun _ => Drive.shift_zero ..
  | succ _ ih =>
    rw [← twist_add, h, map_smul, ih, smul_smul, zpow_add₀ hz, zpow_one, mul_comm]
  | pred _ ih =>
    apply smul_right_injective _ hz
    beta_reduce
    rw [← map_smul, ← h, twist_add, sub_add_cancel, ih, smul_smul, mul_comm,
        ← zpow_add_one₀ hz, sub_add_cancel]

theorem Twists.wind (τ : Take θ) (hz : z ≠ 0) (p : Cx Page) :
    τ.Twists z (Drive.wind z p) := by
  rw [Twists, Drive.shift_wind hz, zpow_one]

theorem Twists.admit {j R : ℝ} (h : τ.Twists z d) (hz : z ≠ 0) (hR : 0 < R)
    (hd : ∀ w, (τ.vol j (wide τ.P) R).mem (d w)) (w : ℂ) :
    τ.Admit j (d w) :=
  ⟨R, hR, fun n => by rw [← Cx.map_apply, h.shift hz]; exact hd _⟩

variable [Tracks] {s s' : Cx (Song θ)} {x : Cx (State θ)} {h : ℕ}

theorem Venue.slices_shift (v : τ.Venue h) {s : Song θ} (hs : τ.Flows s)
    (hp : τ.Spool s.tape) (n : ℤ) :
    τ.slices (Song.shift τ.P n s) = Green.advance n (τ.slices s) := by
  funext m
  rw [Green.advance_apply, slices_apply, slices_apply, v.slice_shift hs hp, Int.cast_add, add_mul]

theorem Echo.slices (hs : τ.Echo z d s) (v : τ.Venue h) (hz : z ≠ 0)
    (hd : ∀ w, τ.Spool (d w).tape) (w : ℂ) (n : ℤ) :
    τ.slices (s w) n = τ.datum s (w * z ^ n) := by
  rw [← hs.1] at hd
  have he := v.slice_shift (hs.2.2 w).1 (hd w) n 0
  rw [← Cx.map_apply (Song.shift ..), Song.shift_echo hz hs.2.1, zero_add] at he
  exact he.symm

variable [StateAPI]

theorem Echo.fault (hs : τ.Echo z d s) (v : τ.Venue h)
    (hd : ∀ w, τ.Spool (d w).tape) : τ.fault z (τ.datum s) d = 0 := by
  rw [Take.fault, sub_eq_zero]
  rw [← hs.1] at hd ⊢
  refine Cx.ext fun w => ?_
  change τ.slice 0 ((z • s) w) = _
  rw [← hs.2.1, Cx.map_apply]
  have ha := (hs.2.2 w).1
  rw [v.slice_shift ha (hd w), Int.cast_one, one_mul, zero_add]
  exact v.step (v.short ha)

theorem Echo.unique (hs : τ.Echo z d s) (hs' : τ.Echo z d s')
    (v : τ.Venue h) (hz : z ≠ 0) (hd : ∀ w, τ.Spool (d w).tape)
    (e : τ.datum s = τ.datum s') : s = s' :=
  Cx.ext fun w =>
    v.unique (hs.2.2 w).1 (hs'.2.2 w).1 (congrArg (· w) (hs.1.trans hs'.1.symm))
      (funext fun _ => by rw [hs.slices v hz hd, hs'.slices v hz hd, e])

omit [StateAPI] in
private theorem lift_cx (x : Cx (ℤ → State θ))
    (hex : ∀ w, ∃ s, τ.Flows s ∧ s.drive = d w ∧ τ.slices s = x w) :
    ∃ s : Cx (Song θ), (∀ w, τ.Flows (s w)) ∧ Cx.map Song.drive s = d ∧
      Cx.map τ.slices s = x := by
  obtain ⟨a, ha, ea, xa⟩ := hex 1
  obtain ⟨b, hb, eb, xb⟩ := hex (-Complex.I)
  refine ⟨Cx.pair a b, fun w => ?_, Cx.ext_pair ?_ ?_, Cx.ext_pair ?_ ?_⟩
  · exact (τ.flowSpace ..).sub_mem (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)
  · exact (congrArg Song.drive (Cx.pair_re a b)).trans ea
  · exact (congrArg Song.drive (Cx.pair_im a b)).trans eb
  · exact (congrArg τ.slices (Cx.pair_re a b)).trans xa
  · exact (congrArg τ.slices (Cx.pair_im a b)).trans xb

theorem Venue.echo_at (v : τ.Venue h) {j : ℝ} (hj : θ.Level h j)
    (hz : z ≠ 0) (ht : τ.Twists z d)
    (hd : ∀ w, τ.Admit j (d w)) (hx : (stGauge θ j).cx.mem x)
    (he : τ.fault z x d = 0) :
    ∃ s : Cx (Song θ), Cx.map Song.drive s = d ∧ Cx.map (Song.shift τ.P 1) s = z • s ∧
      (∀ w, τ.Flows (s w)) ∧ τ.datum s = x := by
  have hxv (w : ℂ) : (stGauge θ j).mem (x w) := by
    obtain ⟨_, hx⟩ := hx; exact ⟨_, Gauge.cx_apply hx w⟩
  let y := Cx.ofLinear (LinearMap.pi fun n : ℤ => (z ^ n • x).toLinear)
  have hy (w : ℂ) (n : ℤ) : y w n = x (w * z ^ n) := rfl
  have recurs (w : ℂ) (n : ℤ) :
      y w (n + 1) = τ.A (y w n) + τ.kick (Drive.shift τ.P n (d w)) := by
    rw [hy, hy, zpow_add_one₀ hz, ← mul_assoc, ← Cx.map_apply (Drive.shift ..), ht.shift hz]
    rw [fault, sub_eq_zero] at he
    exact congrArg (· (w * z ^ n)) he
  obtain ⟨s, hs, hsd, hsy⟩ := lift_cx y
    (fun w => v.through hj (hd w) (fun _ => hxv _) (recurs w))
  have sy (w : ℂ) : τ.slices (s w) = y w := congrArg (· w) hsy
  have sz (w : ℂ) : τ.slice 0 (s w) = x w := by
    rw [← slices_zero, sy, hy, zpow_zero, mul_one]
  refine ⟨s, hsd, ?_, hs, Cx.ext sz⟩
  rw [← hsd] at hd ht
  refine Cx.ext fun w => v.unique (v.shift (hs w) _) (hs _) ?_ ?_
  · exact congrArg (· w) ht
  · rw [Cx.map_apply, Cx.smul_apply, v.slices_shift (hs w) (hd w).spool, sy, sy]
    funext n
    rw [Green.advance_apply, hy, hy, zpow_add_one₀ hz, mul_comm _ z, mul_assoc]

theorem Venue.echo (v : τ.Venue h) (hz : z ≠ 0) (ht : τ.Twists z d)
    (hd : ∀ w, τ.Admit θ.mid (d w)) (hx : (stGauge θ θ.mid).cx.mem x)
    (he : τ.fault z x d = 0) : ∃ s, τ.Echo z d s ∧ τ.datum s = x := by
  obtain ⟨s, hd, shift, flows, e⟩ := v.echo_at v.mid hz ht hd hx he
  refine ⟨s, ⟨hd, shift, fun w => ⟨flows w, ?_⟩⟩, e⟩
  change (stGauge θ θ.mid).mem (τ.datum s w)
  rw [e]
  obtain ⟨_, hx⟩ := hx
  exact ⟨_, Gauge.cx_apply hx w⟩

theorem Chorus.step {d : Drive} {s : Song θ} (hs : τ.Chorus d s)
    (v : τ.Venue h) (hd : τ.Spool d.tape) :
    τ.slice 0 s = τ.A (τ.slice 0 s) + τ.kick d := by
  rw [← hs.1] at hd ⊢
  have hf := hs.2.2.1
  have e := v.slice_shift hf hd 1 0
  rw [hs.2.1, Int.cast_one, one_mul, zero_add] at e
  exact e.trans (v.step (v.short hf))

theorem Venue.chorus {d : Drive} {x : State θ} (v : τ.Venue h)
    (ht : Drive.shift τ.P 1 d = d) (hd : τ.Admit θ.mid d)
    (hx : (stGauge θ θ.mid).mem x) (he : x = τ.A x + τ.kick d) :
    ∃ s, τ.Chorus d s ∧ τ.slice 0 s = x := by
  -- Direct through with constant state.
  have hd' : τ.Twists 1 (Cx.single d) := by
    rw [Twists, one_smul]
    exact Cx.ext fun _ => by rw [Cx.map_apply, Cx.single_apply, map_smul, ht]
  have hn (n : ℤ) : Drive.shift τ.P n d = d := by
    simpa using congrArg (· 1) (hd'.shift one_ne_zero n)
  obtain ⟨s, hs, ed, ex⟩ := v.through (x := fun _ => x) v.mid hd (fun _ => hx)
    (fun n => by rw [hn]; exact he)
  have e : τ.slice 0 s = x := by rw [← slices_zero, ex]
  refine ⟨s, ⟨ed, v.unique (v.shift hs 1) hs ?_ ?_, hs, e ▸ hx⟩, e⟩
  · rw [Song.drive_shift, ed, ht]
  · rw [← ed] at hd
    rw [v.slices_shift hs hd.spool, ex]
    rfl

end Take

/-! ## Pitch range and control -/

namespace Take

variable {τ : Take θ}

/-- Dealable twist multiplier for tape and dichotomy. -/
@[expose] def Pitch (τ : Take θ) (z : ℂ) : Prop :=
  ∃ r : ℝ, θ.frost < r ∧ |r| ≤ θ.gain ∧ ‖z‖ = exp (r * τ.P)

variable {z : ℂ}

theorem Pitch.ne (hz : τ.Pitch z) : z ≠ 0 :=
  let ⟨_, _, _, h⟩ := hz; norm_pos_iff.mp (h ▸ Real.exp_pos _)

theorem Pitch.admit (hz : τ.Pitch z) {p : Cx Page} (hp : ∀ w, Page.Wrap (p w)) (j : ℝ)
    (w : ℂ) : τ.Admit j (Drive.wind z p w) :=
  let ⟨_, _, hr, h⟩ := hz; admit_wind hp h hr w

variable {j : ℝ} {d d' : Drive}

theorem Admit.add (hd : τ.Admit j d) (hd' : τ.Admit j d') : τ.Admit j (d + d') :=
  let ⟨R, h⟩ := hd
  let ⟨S, h'⟩ := hd'
  let g := h.mono (le_max_left _ S)
  ⟨max R S, g.1, fun n => by
    rw [map_add]; exact vol_valid.add_mem (g.2 n) ((h'.mono (le_max_right ..)).2 n)⟩

theorem Admit.smul (hd : τ.Admit j d) (a : ℝ) : τ.Admit j (a • d) :=
  let ⟨_, h⟩ := hd; ⟨_, h.1, fun n => by rw [map_smul]; exact vol_valid.smul_mem a (h.2 n)⟩

variable [Tracks] {h : ℕ}

theorem Venue.pitch (v : τ.Venue h) (hz : ‖z‖ = 1) : τ.Pitch z :=
  ⟨0, v.warmup.trans (by linarith only [v.gamma]), by simpa using θ.gain_nonneg, by simpa⟩

theorem Venue.one_pitch (v : τ.Venue h) : τ.Pitch 1 :=
  v.pitch norm_one

omit [Tracks] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Turf.floor_le (θ : Turf) : θ.floor ≤ θ.mid :=
  add_le_add le_rfl (by norm_num)

omit [Tracks] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Turf.mid_le (θ : Turf) : θ.mid ≤ θ.high :=
  add_le_add le_rfl (by norm_num)

theorem Venue.admit_slab (v : τ.Venue h) (hd : τ.Admit j d) :
    ∃ R, 0 < R ∧ (τ.vol j τ.slab R).mem d :=
  let ⟨_, l⟩ := hd
  let ⟨_, c⟩ := l.vol
  ⟨_, l.1, _, volume_restrict c (Icc_subset_Icc (neg_nonpos.mpr v.pos.le)
    (by linarith only [v.pos]))⟩

theorem Controls.mono {L L' : Cx Page → Prop} (hc : τ.Controls z L)
    (h : ∀ p, L p → L' p) : τ.Controls z L' := fun y hy =>
  let ⟨x, p, hx, hp, he⟩ := hc y hy
  ⟨x, p, hx, h p hp, he⟩

variable [StateAPI]

theorem Venue.admit_kick (v : τ.Venue h) (hj : θ.Level h j) (hd : τ.Admit j d) :
    (stGauge θ j).mem (τ.kick d) :=
  let ⟨_, hR, _, hc⟩ := v.admit_slab hd
  let ⟨_, hb⟩ := v.kick_bound hj hR
  ⟨_, hb.2 hc⟩

theorem Venue.echo_add (v : τ.Venue h)
    {x : Cx (State θ)} {d : Cx Drive} {p : Cx Page}
    (hz : τ.Pitch z) (ht : τ.Twists z d) (hd : ∀ w, τ.Admit θ.mid (d w))
    (hx : (stGauge θ θ.mid).cx.mem x) (hp : ∀ w, Page.Wrap (p w))
    (he : τ.fault z x (Drive.wind z p) = Cx.map τ.kick d) :
    ∃ s, τ.Echo z (d + Drive.wind z p) s ∧ τ.datum s = x := by
  refine v.echo (d := d + Drive.wind z p) hz.ne ?_
    (fun w => (hd w).add (hz.admit hp θ.mid w)) hx ?_
  · rw [Twists, map_add, ht, smul_add, Twists.wind _ hz.ne]
  · rw [fault, map_add (Cx.map τ.kick), add_left_comm, sub_add_eq_sub_sub_swap]
    exact sub_eq_zero.mpr he

theorem Controls.echo {d : Cx Drive} {L : Cx Page → Prop}
    (hc : τ.Controls z L) (v : τ.Venue h)
    (hp : ∀ p, L p → ∀ w, Page.Wrap (p w))
    (hz : τ.Pitch z) (ht : τ.Twists z d) (hd : ∀ w, τ.Admit θ.high (d w)) :
    ∃ p s, L p ∧ τ.Echo z (d + Drive.wind z p) s := by
  have hy : (stGauge θ θ.high).cx.mem (Cx.map τ.kick d) :=
    st_valid.cx_mem.mpr ⟨v.admit_kick v.high (hd _), v.admit_kick v.high (hd _)⟩
  obtain ⟨x, p, hx, hl, he⟩ := hc _ hy
  obtain ⟨s, hs, _⟩ := v.echo_add hz ht (fun w => (hd w).down θ.mid_le) hx (hp p hl) he
  exact ⟨_, _, hl, hs⟩

theorem Circle.echo (hc : τ.Circle) (v : τ.Venue h)
    (hz : ‖z‖ = 1) {d : Cx Drive} (ht : τ.Twists z d)
    (hd : ∀ w, τ.Admit θ.high (d w)) :
    ∃ p s, (∀ w, Page.Built θ (p w)) ∧ τ.Echo z (d + Drive.wind z p) s :=
  (hc _ hz).echo v (fun _ hp w => (hp w).wrap) (v.pitch hz) ht hd

theorem Circle.chorus (hc : τ.Circle) (v : τ.Venue h)
    (ht : Drive.shift τ.P 1 d = d) (hd : τ.Admit θ.high d) :
    ∃ p s, Page.Built θ p ∧ τ.Chorus (d + Drive.loop p) s := by
  have hT : τ.Twists 1 (Cx.single d) := by
    rw [Twists, one_smul]
    exact Cx.ext fun _ => by rw [Cx.map_apply, Cx.single_apply, map_smul, ht]
  obtain ⟨p, s, hp, hs⟩ := hc.echo v norm_one hT (fun _ => by rw [Cx.single_apply]; exact hd.smul _)
  rw [Drive.wind_one] at hs
  exact ⟨_, _, hp 1, by simpa using hs.probe 1⟩

theorem Circle.rate (hc : τ.Circle) (v : τ.Venue h) (r : Frame.Rates) :
    ∃ p s, Page.Built θ p ∧ τ.Chorus (Drive.rate r + Drive.loop p) s :=
  hc.chorus v (Drive.shift_rate ..) (Admit.of_ball zero_lt_one (loudGauge_rate le_rfl))

end Take

/-! ## Cold parametrix

Invert `z - H` on the *same* fast part used for decay. A single resolvent
across regularity levels, cost uniform for the whole exterior. This also
acts as an upgrade principle: even a low regularity solution for a high
regularity datum gets high regularity (with a small loss).
-/

section Ray

variable [Tracks]

open SmoothBranching.Green

/-- Left-and-right inverse with loss. -/
structure Ray (H : Module.End ℝ (State θ)) (z : ℂ)
    (D : Module.End ℂ (Cx (State θ))) (j k M : ℝ) : Prop where
  bound : (stGauge θ j).cx.op (stGauge θ k).cx D M
  left {x} (hx : (stGauge θ j).cx.mem x) : D (z • x - Cx.map H x) = x
  right {x} (hx : (stGauge θ j).cx.mem x) : z • D x - Cx.map H (D x) = x

abbrev ray (H : Module.End ℝ (State θ)) (z : ℂ) :=
  resolvent (stGauge θ θ.bottom) H z

variable [StateAPI]

theorem st_down_cx {j k c : ℝ} {x : Cx (State θ)}
    (hx : (stGauge θ j).cx x c) (hle : k ≤ j) : (stGauge θ k).cx x c :=
  st_valid.cx_unit_iff.mpr fun w h => st_down (st_valid.cx_unit_iff.mp hx w h) hle

theorem mem_st_down_cx {j k : ℝ} {x : Cx (State θ)}
    (hx : (stGauge θ j).cx.mem x) (hle : k ≤ j) : (stGauge θ k).cx.mem x :=
  let ⟨_, h⟩ := hx; ⟨_, st_down_cx h hle⟩

namespace Take

variable {τ : Take θ} {h : ℕ} {H : Module.End ℝ (State θ)} {z : ℂ} {j k M r s : ℝ}

theorem Ice.h_bound (hi : τ.Ice h H M) (v : τ.Venue h) (hj : θ.Level h j) :
    ((stGauge θ j).op (stGauge θ j)).mem H := by
  obtain ⟨C, hc⟩ := v.A_bound hj
  refine ⟨C + M, add_nonneg hc.1 hi.smooth.1, fun x c hx => ?_⟩
  have hb : stGauge θ j (τ.A x - H x) (M * c) :=
    st_down (hi.smooth.2 (st_down hx hj.1)) hj.2
  have ha := st_valid.sub (hc.2 hx) hb
  rw [sub_sub_cancel, ← add_mul] at ha
  exact ha

omit [StateAPI] in
theorem Venue.bottom_ok (v : τ.Venue h) : 20 ≤ θ.bottom := by
  upar at v.valid.tower

variable [Fast]

theorem Venue.ray (v : τ.Venue h)
    (hb : ((stGauge θ θ.bottom).op (stGauge θ θ.bottom)).mem H)
    (hk : θ.bottom ≤ k)
    (hd : Decay (stGauge θ j) (stGauge θ k) H r M)
    (hrs : r < s) (hz : exp s ≤ ‖z‖) :
    Ray H z (ray H z) j k (exp (-s) * bill r s M) := by
  have db : Decay (stGauge θ j) (stGauge θ θ.bottom) H r M :=
    fun n => ⟨(hd n).1, fun _ _ hx => st_down ((hd n).2 hx) hk⟩
  have fb := db.fast (st_banach v.bottom_ok) st_valid hrs
  have f := hd.fast (st_banach (v.bottom_ok.trans hk)) st_valid hrs
  refine ⟨⟨(f.resolvent_bound hz).1, fun x _ hx => ?_⟩, fb.resolvent_left hz,
    fb.resolvent_right hb hz⟩
  rw [Stab.ray, f.resolvent_down st_valid st_sep ⟨_, st_op_down hk⟩ hz ⟨_, hx⟩]
  exact (f.resolvent_bound hz).2 hx

@[expose] def rayCost (θ : Turf) (P r M : ℝ) : ℝ :=
  exp (-(r * P)) * bill (θ.frost * P) (r * P) M

theorem Ice.ray (hi : τ.Ice h H M) (v : τ.Venue h)
    (hr : θ.frost < r) (hz : exp (r * τ.P) ≤ ‖z‖) (n : ℕ) (hl : θ.S ≤ n) (hu : n ≤ h) :
    Ray H z (ray H z) n (n - 0.01) (rayCost θ τ.P r M) :=
  v.ray (hi.h_bound v v.bottom) (by upar at v.valid.tower [hl]) (hi.decay n hl hu)
    (mul_lt_mul_of_pos_right hr v.pos) hz

/-- Upgrade for `z - A`. -/
structure Rise (τ : Take θ) (z : ℂ) (j k C : ℝ) : Prop where
  bound {x a} (hx : (stGauge θ θ.S).cx x a)
    (hf : (stGauge θ j).cx (z • x - Cx.map τ.A x) a) :
    (stGauge θ k).cx x (C * a)

omit [Fast] in
theorem Rise.mem {x} (u : τ.Rise z j k M)
    (hx : (stGauge θ θ.S).cx.mem x)
    (hf : (stGauge θ j).cx.mem (z • x - Cx.map τ.A x)) :
    (stGauge θ k).cx.mem x :=
  let ⟨_, ha⟩ := hx
  let ⟨_, hb⟩ := hf
  ⟨_, u.bound (st_valid.cx.mono ha (le_max_left ..)) (st_valid.cx.mono hb (le_max_right ..))⟩

theorem Ice.rise (hi : τ.Ice h H M) (v : τ.Venue h)
    (hr : θ.frost < r) (hz : exp (r * τ.P) ≤ ‖z‖) (n : ℕ) (hl : θ.S ≤ n) (hu : n ≤ h) :
    τ.Rise z n (n - 0.01) (rayCost θ τ.P r M * (1 + M)) := by
  refine ⟨fun {x a} hx hf => ?_⟩
  have low := hi.ray v hr hz θ.S le_rfl (hl.trans hu)
  have e := low.left ⟨_, hx⟩
  have hb : (stGauge θ θ.bottom).cx x a :=
    st_down_cx hx (by upar at v.valid.tower)
  have ht := ((st_valid.cx_op st_valid _).mpr hi.smooth).2 hb
  have hj : (stGauge θ n).cx (Cx.map τ.A x - Cx.map H x) (M * a) :=
    st_down_cx ht (by exact_mod_cast hu)
  have b := (hi.ray v hr hz n hl hu).bound.2 (st_valid.cx.add hf hj)
  rw [sub_add_sub_cancel, e] at b
  rwa [mul_assoc, add_mul, one_mul]

theorem Venue.rise (v : τ.Venue h)
    (hr : θ.frost < r) (hz : exp (r * τ.P) ≤ ‖z‖) (n : ℕ) (hl : θ.S ≤ n) (hu : n ≤ h) :
    ∃ M, τ.Rise z n (n - 0.01) M :=
  let ⟨_, _, hi⟩ := v.ice
  ⟨_, hi.rise v hr hz n hl hu⟩

omit [Fast] [Tracks] [StateAPI] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Turf.S_le_mid (θ : Turf) : θ.S ≤ θ.mid :=
  le_add_of_nonneg_right (by norm_num)

theorem Echo.up {s d} (hs : τ.Echo z d s) (v : τ.Venue h)
    (hr : θ.frost < r) (hz : exp (r * τ.P) ≤ ‖z‖) (n : ℕ) (hl : θ.S ≤ n) (hu : n ≤ h)
    (hd : ∀ w, τ.Admit n (d w)) :
    (stGauge θ (n - 0.01)).cx.mem (τ.datum s) := by
  obtain ⟨_, m⟩ := v.rise hr hz n hl hu
  apply m.mem (mem_st_down_cx hs.mid θ.S_le_mid)
  have e := hs.fault v (fun w => (hd w).spool)
  rw [Take.fault, sub_eq_zero] at e
  rw [e, add_sub_cancel_left]
  have hj : θ.Level h n := by unfold Turf.Level; upar at v.valid.tower [hl, hu]
  exact st_valid.cx_mem.mpr ⟨v.admit_kick hj (hd _), v.admit_kick hj (hd _)⟩

theorem Wind.up {p s} (hs : τ.Wind z p s) (v : τ.Venue h)
    (hz : τ.Pitch z) (hp : ∀ w, Page.Wrap (p w)) :
    (stGauge θ (h - 0.01)).cx.mem (τ.datum s) :=
  let hd := hz.admit hp h
  let ⟨_, hr, _, e⟩ := hz
  hs.echo.up v hr e.ge h (by upar at v.valid.tower [v.roof]) le_rfl hd

theorem Chorus.up {s d} (hs : τ.Chorus d s) (v : τ.Venue h)
    (n : ℕ) (hl : θ.S ≤ n) (hu : n ≤ h) (hd : τ.Admit n d) :
    (stGauge θ (n - 0.01)).mem (τ.slice 0 s) := by
  obtain ⟨_, hr, _, e⟩ := v.one_pitch
  have t := (st_valid.cx_mem.mp
    (hs.single.up v hr e.ge n hl hu (fun _ => by rw [Cx.single_apply]; exact hd.smul _))).1
  change (stGauge θ (n - 0.01)).mem (τ.slice 0 (Cx.single s).re) at t
  rwa [Cx.single_re] at t

theorem Loop.up {p s} (hs : τ.Loop p s) (v : τ.Venue h) (hp : Page.Wrap p) :
    (stGauge θ (h - 0.01)).mem (τ.slice 0 s) :=
  hs.chorus.up v h (by upar at v.valid.tower [v.roof]) le_rfl (admit_loop hp)

variable {σ : Hy (Take θ)} {P : ℝ} {b : Budget}

omit [Tracks] [StateAPI] [Fast] in
theorem rayCost_bound {M : Hy ℝ} (hm : M ≲[b] 1) (θ : Turf) (P r : ℝ) :
    rayCost θ P r M ≲[b] 1 := by
  unfold rayCost bill
  simpa only [div_eq_mul_inv, mul_one] using
    (Budget.Bound.const (exp (-(r * P)))).mul
      (hm.mul (.const (1 - exp (θ.frost * P - r * P))⁻¹))

theorem Priced.rise (v : Priced b P σ h) (hr : θ.frost < r) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (∀ z : ℂ, exp (r * P) ≤ ‖z‖ →
      ∀ n : ℕ, θ.S ≤ n → n ≤ h → σ.Rise z n (n - 0.01) M) := by
  obtain ⟨_, M, hm, hi⟩ := v.ice
  have bound := (rayCost_bound hm θ P r).mul ((Budget.Bound.const 1).add hm)
  simp only [mul_one] at bound
  refine ⟨_, bound, ?_⟩
  filter_upwards [v.venue, v.period, hi] with i u e d
  rw [← e]
  exact fun _ => d.rise u hr

end Take

end Ray

/-! ## Index and pinning

Suppose we put in finitely many columns and impose the same
number of pins. The augmented system still has index zero.
In particular, if it is injective then it is onto, including
being able to clear arbitrary high-regularity faults.
This is packaged here at the level of genuine solutions, using
two different regularities for faults and states.
-/

section Pinning

open Module (finrank)

/-- Conclusions of the index calculation.
The kernel (space of plays with control coefficients attached)
has at least as many dimensions as the space of coefficients,
with equality iff arbitrary faults can be cleared. -/
structure Count (E : Type) [AddCommGroup E] [Module ℝ E]
    {X : Type} [AddCommGroup X] [Module ℝ X] (K : Submodule ℝ X)
    (clears : Prop) : Prop where
  fd : FiniteDimensional ℝ K
  lower : finrank ℝ E ≤ finrank ℝ K
  clears_iff : clears ↔ finrank ℝ K = finrank ℝ E

variable {E X : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup X] [Module ℝ X]

theorem Count.pinned {K : Submodule ℝ X} {clears : Prop} (hc : Count E K clears)
    {Y : Type} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (he : finrank ℝ E = finrank ℝ Y)
    (P : X →ₗ[ℝ] Y) (hi : ∀ x ∈ K, P x = 0 → x = 0) :
    clears ∧ ∀ y, ∃ x ∈ K, P x = y := by
  let L := P.domRestrict K
  have hi' : Function.Injective L :=
    (injective_iff_map_eq_zero L).mpr fun x hx => Subtype.ext (hi x x.property hx)
  have h : finrank ℝ K = finrank ℝ Y :=
    (LinearMap.finrank_le_finrank_of_injective hi').antisymm (he ▸ hc.lower)
  refine ⟨hc.clears_iff.mpr (h.trans he.symm), fun y => ?_⟩
  let := hc.fd
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi' y
  exact ⟨x, x.property, hx⟩

namespace Take

variable [Tracks]

@[expose] def windKernel (τ : Take θ) (z : ℂ) (C : E →ₗ[ℝ] Cx Page) :
    Submodule ℝ (E × Cx (Song θ)) :=
  Submodule.span ℝ {x | τ.Wind z (C x.1) x.2}

@[expose] def loopKernel (τ : Take θ) (C : E →ₗ[ℝ] Page) :
    Submodule ℝ (E × Song θ) :=
  Submodule.span ℝ {x | τ.Loop (C x.1) x.2}

variable [StateAPI] {τ : Take θ}

theorem mem_windKernel {z C} {x : E × Cx (Song θ)} :
    x ∈ τ.windKernel z C ↔ τ.Wind z (C x.1) x.2 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => rw [Prod.fst_zero, map_zero]; exact Wind.zero
  | add _ _ _ _ h k => rw [Prod.fst_add, map_add]; exact h.add k
  | smul _ _ _ h => rw [Prod.smul_fst, map_smul]; exact h.smul _

theorem mem_loopKernel {C} {x : E × Song θ} :
    x ∈ τ.loopKernel C ↔ τ.Loop (C x.1) x.2 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => rw [Prod.fst_zero, map_zero]; exact Loop.zero
  | add _ _ _ _ h k => rw [Prod.fst_add, map_add]; exact h.add k
  | smul _ _ _ h => rw [Prod.smul_fst, map_smul]; exact h.smul _

/-- Can clear faults at the given twist, controlling by a finite
set of real columns (so arbitrary complex combinations allowed). -/
abbrev Clears (τ : Take θ) (z : ℂ) (C : E →ₗ[ℝ] Page) :=
  τ.Controls z (· ∈ (Cx.map C).range)

end Take

end Pinning

open Take

class PinAPI [Tracks] : Prop where
  wind {θ : Turf} {τ : Take θ} {h : ℕ} (v : τ.Venue h) {z : ℂ} (hz : τ.Pitch z)
      {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
      (C : E →ₗ[ℝ] Cx Page) (hc : ∀ a w, Page.Wrap (C a w)) :
    Count E (τ.windKernel z C) (τ.Controls z (· ∈ C.range))

  loop {θ : Turf} {τ : Take θ} {h : ℕ} (v : τ.Venue h)
      {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
      (C : E →ₗ[ℝ] Page) (hc : ∀ a, Page.Wrap (C a)) :
    Count E (τ.loopKernel C) (τ.Clears 1 C)

  controls_zero {θ : Turf} {τ : Take θ} {h : ℕ} (v : τ.Venue h)
      {z : ℂ} (hz : exp (θ.frost * τ.P) < ‖z‖) :
    τ.Controls z (· = 0) ↔ Green.Avoid (stGauge θ θ.floor) τ.A z

  /-- Estimate of distance to the kernel. -/
  distance {θ : Turf} {τ : Take θ} {h : ℕ} (v : τ.Venue h)
      {z : ℂ} (hz : exp (θ.frost * τ.P) < ‖z‖) :
    ∃ M, ∀ x, (stGauge θ θ.mid).cx.mem x → ∀ c,
      (stGauge θ θ.high).cx (z • x - Cx.map τ.A x) c →
      ∃ y, z • y = Cx.map τ.A y ∧ (stGauge θ θ.mid).cx (x - y) (M * c)

namespace Take

section

variable [Tracks] [StateAPI] [Green.Cold] [Green.Dichotomy] {τ : Take θ} {h : ℕ} {z : ℂ}

theorem Stable.avoid (hs : τ.Stable) (v : τ.Venue h)
    (hz : exp (-τ.γ * τ.P) ≤ ‖z‖) :
    Green.Avoid (stGauge θ θ.floor) τ.A z :=
  (v.ancient v.frost_gamma).zero_iff.mp hs _ hz

variable [PinAPI]

theorem Stable.controls_zero (hs : τ.Stable) (v : τ.Venue h)
    (hz : exp (-τ.γ * τ.P) ≤ ‖z‖) :
    τ.Controls z (· = 0) :=
  (PinAPI.controls_zero v ((Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right v.frost_gamma v.pos)).trans_le hz)).mpr (hs.avoid v hz)

end

section

variable [Tracks] {τ : Take θ} {h : ℕ}

theorem Venue.unit (v : τ.Venue h) : exp (-τ.γ * τ.P) ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr v.gamma.le) v.pos.le)

variable [StateAPI] [Green.Cold] [Green.Dichotomy]

theorem Stable.wind_zero {z : ℂ} (hs : τ.Stable) (v : τ.Venue h)
    (hz : exp (-τ.γ * τ.P) ≤ ‖z‖) {s} (hw : τ.Wind z 0 s) : s = 0 := by
  have hz' : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hz)
  have he := hw.echo
  rw [map_zero] at he
  apply he.unique Echo.zero v hz' (fun _ => Spool.zero)
  rw [map_zero]
  have e := he.fault v (fun _ => Spool.zero)
  rw [fault, map_zero, add_zero, sub_eq_zero] at e
  exact hs.avoid v hz _ (mem_st_down_cx he.mid θ.floor_le) e

theorem Stable.loop_zero (hs : τ.Stable) (v : τ.Venue h) {s} (hw : τ.Loop 0 s) : s = 0 := by
  have ht := hw.single
  rw [map_zero] at ht
  have e := hs.wind_zero v (by simpa using v.unit) ht
  simpa using congrArg (· 1) e

end

/-! ## Continuation on the circle -/

section

variable [Tracks] {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Quantitative version of controllability, including
a bound on the needed coefficients. The gauge q on the
finite-dimensional space is typically a norm. -/
structure Score (τ : Take θ) (z : ℂ) (C : E →ₗ[ℝ] Cx Page) (q : Gauge E) (M : ℝ) : Prop where
  solve {y c} (hy : (stGauge θ θ.high).cx y c) :
    ∃ x a, (stGauge θ θ.mid).cx x (M * c) ∧ q a (M * c) ∧
      τ.fault z x (Drive.wind z (C a)) = y

theorem Score.controls {τ : Take θ} {z : ℂ} {C : E →ₗ[ℝ] Cx Page} {q : Gauge E}
    {M} (h : τ.Score z C q M) : τ.Controls z (· ∈ C.range) := fun _ hy =>
  let ⟨_, hy⟩ := hy
  let ⟨_, a, hx, _, he⟩ := h.solve hy
  ⟨_, _, ⟨_, hx⟩, ⟨a, rfl⟩, he⟩

/-- Compose a set of columns with the extra-moment operator. -/
abbrev long (θ : Turf) (D : E →ₗ[ℝ] Page) : E →ₗ[ℝ] Page :=
  (Page.long θ).toLinearMap.comp D

/-- All unit twists are controllable by a single set of primitive columns. -/
structure Chart (τ : Take θ) (R : ℝ) (D : E →ₗ[ℝ] Page) : Prop where
  pos : 0 < R
  support (a) : Function.support (D a) ⊆ Page.box R
  clears (z : ℂ) (hz : ‖z‖ = 1) : τ.Clears z (long θ D)

variable {τ : Take θ} {D : E →ₗ[ℝ] Page} {R : ℝ}

theorem Chart.built (h : τ.Chart R D) (a) : Page.Built θ (long θ D a) :=
  ⟨_, h.pos, D a, h.support a, rfl⟩

theorem Chart.circle (h : τ.Chart R D) : τ.Circle :=
  fun z hz => (h.clears z hz).mono (fun _ ⟨_, ha⟩ _ => ha ▸ h.built _)

theorem Stable.clears [StateAPI] [Green.Cold] [Green.Dichotomy] [PinAPI]
    {h} (hs : τ.Stable) (v : τ.Venue h) {z} (hz : exp (-τ.γ * τ.P) ≤ ‖z‖)
    (C : E →ₗ[ℝ] Page) :
    τ.Clears z C :=
  (hs.controls_zero v hz).mono fun _ hp => hp ▸ Submodule.zero_mem _

abbrev ccol (C : E →ₗ[ℝ] Page) : Cx E →ₗ[ℝ] Cx Page :=
  (Cx.map C).restrictScalars ℝ

end

end Take

class CircleAPI [Tracks] : Prop where
  score {θ : Turf} {τ : Take θ} {h : ℕ} (v : τ.Venue h) {z} (hz : τ.Pitch z)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {C : E →ₗ[ℝ] Cx Page} (hC : ∀ a w, Page.Wrap (C a w))
    (hc : τ.Controls z (· ∈ C.range))
    {q : Gauge E} (hq : q.Valid) (hf : ∀ a, q.mem a) :
    ∃ M, τ.Score z C q M

  chart {θ : Turf} {τ : Take θ} (hc : τ.Circle) {h : ℕ} (v : τ.Venue h) :
    ∃ n R, ∃ D : V n →ₗ[ℝ] Page, τ.Chart R D

  /-- Continuation of uniform cost (on the circle). -/
  unit_score {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (l : τ.Limit σ)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {C : E →ₗ[ℝ] Cx Page} (hC : ∀ a w, Page.Wrap (C a w))
    (hc : ∀ z : ℂ, ‖z‖ = 1 → τ.Controls z (· ∈ C.range))
    {q : Gauge E} (hq : q.Valid) (hf : ∀ a, q.mem a) :
    ∃ M : ℝ, Ev (∀ z : ℂ, ‖z‖ = 1 → σ.Score z C q M)

  /-- Continue a wind. When a solution needed no correction,
  we can preserve its tape up to a small correction in
  the columns. -/
  wind_limit {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (l : τ.Limit σ)
    {z : ℂ} (hz : ‖z‖ = 1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : E →ₗ[ℝ] Page} (hC : ∀ a, Page.Wrap (C a)) (hc : τ.Clears z C)
    {p s} (hs : τ.Wind z p s) (hp : ∀ w, Page.Wrap (p w))
    {z' : Hy ℂ} (hz' : Ev (‖z'‖ = 1)) (he : ‖z' - z‖ ≺₀ 1) :
    ∃ (a : Hy (Cx E)) (s' : Hy (Cx (Song θ))),
      Ev (σ.Wind z' (p + Cx.map C a) s') ∧
      a ≺₀g[Gauge.ofNorm.cx] 1 ∧
      σ.datum s' - τ.datum s ≺₀g[(stGauge θ θ.mid).cx] 1 ∧
      Cx.map Song.body s' ≲g[(Body.volume θ univ).cx] 1 ∧
      ∀ x y : ℝ, Cx.map Song.body (s' - s) ≺₀g[(Body.volume θ (Icc x y)).cx] 1

  loop_limit {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (l : τ.Limit σ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : E →ₗ[ℝ] Page} (hC : ∀ a, Page.Wrap (C a)) (hc : τ.Clears 1 C)
    {p s} (hs : τ.Loop p s) (hp : Page.Wrap p) :
    ∃ (a : Hy E) (s' : Hy (Song θ)),
      Ev (σ.Loop (p + C a) s') ∧
      ‖a‖ ≺₀ 1 ∧
      σ.slice 0 s' - τ.slice 0 s ≺₀g[stGauge θ θ.mid] 1 ∧
      s'.body - s.body ≺₀g[Body.volume θ univ] 1

namespace Take

namespace Circle

export CircleAPI (chart)

end Circle

namespace Limit

export CircleAPI (unit_score wind_limit loop_limit)

end Limit

section

variable [Tracks] [CircleAPI] {τ : Take θ} {σ : Hy (Take θ)}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Chart.limit_score {D : E →ₗ[ℝ] Page} {R : ℝ}
    (hc : τ.Chart R D) (l : τ.Limit σ) :
    ∃ M : ℝ, Ev (∀ z : ℂ, ‖z‖ = 1 → σ.Score z (ccol (long θ D)) Gauge.ofNorm.cx M) :=
  CircleAPI.unit_score (C := ccol (long θ D)) l (fun a w => (hc.built (a w)).wrap)
    hc.clears Gauge.ofNorm_valid.cx
    (fun _ => Gauge.ofNorm_valid.cx_mem.mpr ⟨⟨_, le_rfl⟩, ⟨_, le_rfl⟩⟩)

theorem Limit.chart {D : E →ₗ[ℝ] Page} {R : ℝ} (l : τ.Limit σ) (hc : τ.Chart R D) :
    Ev (σ.Chart R D) :=
  let ⟨_, h⟩ := hc.limit_score l
  h.mono fun hb => ⟨hc.pos, hc.support, fun z hz => (hb z hz).controls⟩

theorem Limit.circle (l : τ.Limit σ) (hc : τ.Circle) : Ev σ.Circle :=
  let ⟨_, _, _, h⟩ := hc.chart l.ready
  (l.chart h).mono fun h => h.circle

theorem Chart.uniform {D : E →ₗ[ℝ] Page} {R : ℝ} [StateAPI]
    (hc : τ.Chart R D) {h} (v : τ.Venue h) :
    ∃ M, ∀ z : ℂ, ‖z‖ = 1 → τ.Score z (ccol (long θ D)) Gauge.ofNorm.cx M :=
  let ⟨_, h⟩ := hc.limit_score v.limit; ⟨_, ev_const.mp h⟩

theorem Limit.stable_loop [StateAPI] [PinAPI] [Green.Cold] [Green.Dichotomy]
    (l : τ.Limit σ) (h : τ.Stable) {p s} (hs : τ.Loop p s) (hp : Page.Wrap p) :
    ∃ s' : Hy (Song θ),
      Ev (σ.Loop p s') ∧
      σ.slice 0 s' - τ.slice 0 s ≺₀g[stGauge θ θ.mid] 1 ∧
      s'.body - s.body ≺₀g[Body.volume θ univ] 1 := by
  obtain ⟨_, s', he, _, g⟩ := l.loop_limit (C := (0 : ℝ →ₗ[ℝ] Page)) (fun _ => Page.wrap_zero)
    (h.clears l.ready (by simpa using l.ready.unit) _) hs hp
  exact ⟨s', by simpa using he, g⟩

end

end Take

namespace Take.Score

variable [Tracks] [StateAPI] {τ : Take θ} {E : Type} [AddCommGroup E] [Module ℝ E]
  {z : ℂ} {C : E →ₗ[ℝ] Cx Page} {q : Gauge E} {M : ℝ}

/-- To treat e.g. smooth drive forces, bound the kick by a wide-slab
volume estimate, and use this lemma. -/
theorem echo (h : τ.Score z C q M) {top} (v : τ.Venue top) (hz : τ.Pitch z)
    (hc : ∀ a w, Page.Wrap (C a w)) {d : Cx Drive}
    (ht : τ.Twists z d) (hd : ∀ w, τ.Admit θ.mid (d w))
    {c : ℝ} (hk : (stGauge θ θ.high).cx (Cx.map τ.kick d) c) :
    ∃ a s, τ.Echo z (d + Drive.wind z (C a)) s ∧
      q a (M * c) ∧ (stGauge θ θ.mid).cx (τ.datum s) (M * c) :=
  let ⟨_, a, hx, ha, he⟩ := h.solve hk
  let ⟨_, hs, e⟩ := v.echo_add hz ht hd ⟨_, hx⟩ (hc a) he
  ⟨_, _, hs, ha, e ▸ hx⟩

end Take.Score

/-! ## Repetitions -/

namespace Take

variable [Tracks]

/-- A conversion of drives that keeps the output and slices unchanged. -/
structure Replay (τ σ : Take θ) (d d' : Drive) : Prop where
  plays {s} (hs : τ.Plays s) (hd : s.drive = d) :
    σ.Plays (Song.mk d' s.body)
  slab {s} (hs : τ.FlowOn true σ.slab s) (hd : s.drive = d) :
    let s' := Song.mk d' s.body
    σ.FlowOn true σ.slab s' ∧ ∀ t ∈ σ.slab, σ.slice t s' = τ.slice t s

/-- Repetition and/or other changes besides those treated by
the continuation principles. These can include changes of settings
not affecting the equation. -/
structure Reprise (τ σ : Take θ) (k : ℕ) : Prop where
  pos : 0 < k
  period : σ.P = k * τ.P
  gamma : σ.γ = τ.γ
  accel {s} (hs : τ.Flows s) (hp : s.tape = 0) (hr : s.rates = 0) :
    σ.Flows s ∧ ∀ t, σ.slice t s = τ.slice t s
  zero : τ.Replay σ 0 0
  fold {z : ℂ} (hz : ‖z‖ = 1) {p : Cx Page} (hp : ∀ w, Page.Built θ (p w)) :
    ∃ p', (∀ w, Page.Built θ (p' w)) ∧
      ∀ w, τ.Replay σ (Drive.wind z p w) (Drive.wind (z ^ k) p' w)
  /-- Short steps for solutions of the short-period system on the long slab. -/
  step {s} (hs : τ.FlowOn true σ.slab s) (hp : τ.Spool s.tape)
    (n : ℕ) (hn : n < k) :
    τ.slices s (n + 1) = τ.A (τ.slices s n) + τ.kick (Drive.shift τ.P n s.drive)

end Take

class RepriseAPI [Tracks] : Prop where
  circle {θ : Turf} {τ σ : Take θ} {k : ℕ}
    (h : τ.Reprise σ k) (v : τ.Ready) (v' : σ.Ready) (hc : τ.Circle) :
    σ.Circle
  spaces {θ : Turf} {τ σ : Take θ} {k : ℕ}
    (h : τ.Reprise σ k) (v : τ.Ready) (v' : σ.Ready) (r : ℝ) :
    σ.Un r = τ.Un r ∧
    Green.Stable (stGauge θ θ.floor) σ.A (r * σ.P) =
      Green.Stable (stGauge θ θ.floor) τ.A (r * τ.P)

namespace Take.Reprise

export RepriseAPI (circle spaces)

variable [Tracks] {τ σ : Take θ} {k : ℕ}

theorem stable [RepriseAPI] (h : τ.Reprise σ k)
    (v : τ.Ready) (v' : σ.Ready) (hs : τ.Stable) : σ.Stable := by
  rw [Take.Stable, (h.spaces v v' _).1, h.gamma]
  exact hs

private theorem shift (b : Body θ) (h : τ.Reprise σ k) :
    Body.shift σ.P 1 b = Body.shift τ.P k b := by
  apply Body.ext
  · rw [Body.u_shift, Body.u_shift, h.period, Int.cast_one, one_mul, Int.cast_natCast]
  · rw [Body.slots_shift, Body.slots_shift, h.period, Int.cast_one, one_mul, Int.cast_natCast]

theorem wind (h : τ.Reprise σ k) {z : ℂ} (hz : ‖z‖ = 1) {p s}
    (hs : τ.Wind z p s) (hp : ∀ w, Page.Built θ (p w)) :
    ∃ (p' : Cx Page) (s' : Cx (Song θ)), (∀ w, Page.Built θ (p' w)) ∧
      σ.Wind (z ^ k) p' s' ∧ ∀ w, (s' w).body = (s w).body := by
  obtain ⟨p', hp', r⟩ := h.fold hz hp
  have hn : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact zero_lt_one)
  let d := Drive.wind (z ^ k) p'
  let s' : Cx (Song θ) := Cx.ofLinear (d.toLinear.prod ((Cx.map Song.body s).toLinear))
  refine ⟨p', s', hp', ⟨rfl, Cx.ext fun w => Song.ext ?_ ?_, ?_⟩, fun _ => rfl⟩
  · exact congrArg (· w) (Twists.wind σ (pow_ne_zero k hn) p')
  · have e := Song.shift_echo hn hs.2.1 k
    rw [zpow_natCast] at e
    change Body.shift σ.P 1 (s w).body = _
    rw [h.shift]
    exact congrArg Song.body (congrArg (· w) e)
  · exact fun w => (r w).plays (hs.2.2 w) (congrArg (· w) hs.1)

theorem loop [StateAPI] (h : τ.Reprise σ k) {p s}
    (hs : τ.Loop p s) (hp : Page.Built θ p) :
    ∃ (p' : Page) (s' : Song θ), Page.Built θ p' ∧
      σ.Loop p' s' ∧ s'.body = s.body := by
  obtain ⟨_, _, hp', hs', e⟩ := h.wind norm_one hs.single (fun _ => by
    rw [Cx.single_apply]; exact hp.smul _)
  rw [one_pow] at hs'
  exact ⟨_, _, hp' 1, hs'.loop 1, by simpa using e 1⟩

end Take.Reprise

/-! ## Recovering global volume estimates

For unit multipliers a bound on a sufficiently wide slab
yields a bound on the whole line. We give the bookkeeping here
for the specific isotropic norms in use.
-/

namespace Body
open SmoothBranching.Stab.Body

variable {M P : ℝ} {T U : Set ℝ} {b : Body θ}

private theorem iso_shift {E : Type} [NormedAddCommGroup E] {k : ℕ} {u : Ground E} {r : ℝ}
    (h : Ground.Iso k T u M) (ht : MapsTo (· + r) U T) :
    Ground.Iso k U (fun t => u (t + r)) M := by
  rw [← Ground.IsoOn_univ, Ground.IsoOn_iff] at h ⊢
  have hU : MapsTo (· + (r, (0 : V 3))) (U ×ˢ univ) (T ×ˢ univ) :=
    fun _ hx => ⟨ht hx.1, trivial⟩
  refine Gauge.cube_congr (Gauge.cube_translate h hU) ?_
  rintro ⟨t, x⟩ -
  exact congrArg (u (t + r)) (add_zero _)

theorem volume_shift (h : volume θ T b M) {n : ℤ}
    (ht : MapsTo (· + (n * P)) U T) :
    volume θ U (shift P n b) M :=
  ⟨iso_shift h.1 ht, Gauge.cube_translate h.2 ht⟩

private theorem small {E : Type} [SeminormedAddCommGroup E]
    {B : Box} {x : Cu E} (hx : B.Aff 1 x) {d : ℕ} (hd : B.dim ≤ d) :
    B.At (‖x - vertex ∅ x‖ ≤ (d : ℝ)) :=
  onCube_iff.mpr fun _ h => (B.vertex_sub_le h x).trans
    (hx.osc_le.trans (by rw [mul_one]; exact_mod_cast hd))

private theorem inside {x t r : ℝ} (h : ‖x - t‖ ≤ r) : x ∈ Icc (t-r) (t+r) := by
  rw [Real.norm_eq_abs, abs_le] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

theorem volume_univ (h : ∀ t : ℝ, volume θ (Icc (t - θ.S) (t + θ.S)) b M) :
    volume θ univ b M := by
  have hM := volume_valid.nonneg (h 0)
  refine ⟨⟨hM, ?_⟩, hM, ?_⟩
  · intro B hd x hx _
    refine (h (vertex ∅ x 0)).1.2 B hd x hx ?_
    have g := small hx (hd.trans (by omega : θ.S * 97 / 100 ≤ θ.S))
    exact fun _ hi => inside ((norm_le_pi_norm (x - vertex ∅ x) 0).trans (g hi))
  · intro B hd x hx _
    refine (h (vertex ∅ x)).2.2 B hd x hx ?_
    have g := small hx (hd.trans (by omega : θ.S * 96 / 100 ≤ θ.S))
    exact fun _ hi => inside (g hi)

theorem volume_univ_of_shift (hp : 0 < P)
    (h : ∀ n, volume θ (Icc 0 (P + 2 * θ.S)) (shift P n b) M) :
    volume θ univ b M := by
  apply volume_univ
  intro t
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hp t θ.S).exists
  rw [zsmul_eq_mul] at hn
  have g : MapsTo (· + n * P) (Icc (t - θ.S) (t + θ.S)) (Icc 0 (P + 2 * θ.S)) :=
    fun _ hy => ⟨by linarith only [hn.1, hy.1], by linarith only [hn.2, hy.2]⟩
  have e := volume_shift (h (-n)) g
  rwa [shift_shift, add_neg_cancel, shift_zero] at e

end Body

namespace Take

variable [Tracks] {τ : Take θ} {z : ℂ} {s : Cx (Song θ)} {d : Cx Drive}
  {h : ℕ} {j R M c : ℝ}

/-- Echo volume estimate, using a single desk price.
Both input and output are measured globally. -/
theorem Desk.volume (v : τ.Venue h)
    (l : τ.Desk true 0 (τ.P + 2 * θ.S) j R M)
    (hs : τ.Echo z d s) (hz : ‖z‖ = 1)
    (hd : (τ.vol j univ R).cx d c)
    (hx : (stGauge θ j).cx (τ.datum s) c) :
    (Body.volume θ univ).cx (Cx.map Song.body s) (M * c) := by
  refine Body.volume_valid.cx_unit_iff.mpr fun w hw => Body.volume_univ_of_shift v.pos ?_
  rw [← hs.1] at hd
  intro n
  have hw' : ‖w * z ^ n‖ ≤ 1 := by rw [norm_mul, norm_zpow, hz, one_zpow, mul_one]; exact hw
  change Body.volume _ _ (Song.shift τ.P n (s w)).body _
  rw [← Cx.map_apply, Song.shift_echo (v.pitch hz).ne hs.2.1]
  have hd' := vol_valid.cx_unit_iff.mp hd _ hw'
  have hx' : stGauge θ j (τ.datum s (w * z ^ n)) c := by
    simpa only [mul_one] using hx.2 hw'
  exact (l.bound
    (v.restrict (hs.2.2 _).1 (subset_univ _) .univ .zero)
    (volume_restrict hd' (subset_univ _)) hx').1

variable [StateAPI]

theorem Echo.volume (hs : τ.Echo z d s) (v : τ.Venue h)
    (hz : ‖z‖ = 1) (hR : 0 < R) (hd : (τ.vol θ.mid univ R).cx.mem d) :
    (Body.volume θ univ).cx.mem (Cx.map Song.body s) :=
  have haz : 0 < τ.P + 2 * θ.S := add_pos_of_pos_of_nonneg v.pos (by positivity)
  let ⟨_, l⟩ := v.desk (fb := true) haz .zero v.mid hR
  let ⟨_, hd⟩ := hd
  let ⟨_, hx⟩ := hs.mid
  ⟨_, l.volume v hs hz (vol_valid.cx.mono hd (le_max_left ..))
    (st_valid.cx.mono hx (le_max_right ..))⟩

omit [Tracks] [StateAPI] in
private theorem no_force {T U : Set ℝ} {d : Drive} (hf : d.force = 0)
    (h : τ.vol j T R d M) : τ.vol j U R d M :=
  ⟨hf ▸ drum_valid.zero_of_nonneg (vol_valid.nonneg h), h.2⟩

omit [Tracks] [StateAPI] in
theorem Pitch.vol (hz : τ.Pitch z) {p : Cx Page}
    (hp : (Page.ink (θ.S ^ 4) R).cx p c) (T : Set ℝ) :
    (τ.vol j T R).cx (Drive.wind z p) c :=
  let ⟨_, _, hr, he⟩ := hz
  vol_valid.cx_unit_iff.mpr fun w hw => no_force (Drive.force_wind ..)
    (loudGauge_local (loud_valid.cx_unit_iff.mp (loudGauge_wind he hr hp) w hw))

theorem Wind.volume {p} (hs : τ.Wind z p s) (v : τ.Venue h) (hz : ‖z‖ = 1)
    (hp : ∀ w, Page.Wrap (p w)) :
    (Body.volume θ univ).cx.mem (Cx.map Song.body s) :=
  let ⟨_, hR, _, hp⟩ := Page.wrap_cx hp (θ.S ^ 4)
  hs.echo.volume v hz hR ⟨_, (v.pitch hz).vol hp _⟩

theorem Wind.volume_at {p} (hs : τ.Wind z p s) (v : τ.Venue h) (hz : ‖z‖ = 1)
    (hp : ∀ w, Page.Wrap (p w)) (w : ℂ) :
    (Body.volume θ univ).mem (s w).body :=
  let ⟨_, b⟩ := hs.volume v hz hp; ⟨_, Gauge.cx_apply b w⟩

theorem Chorus.volume {d : Drive} {s} (hs : τ.Chorus d s) (v : τ.Venue h)
    (hR : 0 < R) (hd : (τ.vol θ.mid univ R).mem d) :
    (Body.volume θ univ).mem s.body := by
  obtain ⟨_, b⟩ := hd
  have hm := hs.single.volume v norm_one hR ⟨_, vol_valid.cx_single.mpr b⟩
  have : (Body.volume θ univ).mem (Cx.single s).re.body :=
    (Body.volume_valid.cx_mem.mp hm).1
  rwa [Cx.single_re] at this

theorem Loop.volume {p s} (hs : τ.Loop p s) (v : τ.Venue h) (hp : Page.Wrap p) :
    (Body.volume θ univ).mem s.body := by
  simpa using hs.single.volume_at v norm_one (fun _ => by rw [Cx.single_apply]; exact hp.smul _) 1

omit [StateAPI] in
theorem Desk.slices (v : τ.Venue h)
    (l : τ.Desk true 0 τ.P j R M) (hR : 0 < R)
    (hs : τ.Echo z d s) (hz : ‖z‖ = 1)
    (hd : (τ.vol j τ.slab R).cx d c)
    (hx : (stGauge θ j).cx (τ.datum s) c) (w : ℂ) (t : ℝ) :
    stGauge θ j (τ.slice t (s w)) (M * (c * ‖w‖)) := by
  rw [← hs.1] at hd
  obtain ⟨n, hn⟩ := (existsUnique_sub_zsmul_mem_Ico v.pos t 0).exists
  rw [zsmul_eq_mul, zero_add] at hn
  have hq := v.slice_shift (hs.2.2 w).1 (Spool.of_ball hR (Gauge.cx_apply hd w)) n (t - n * τ.P)
  rw [sub_add_cancel, ← Cx.map_apply (Song.shift ..), Song.shift_echo (v.pitch hz).ne hs.2.1] at hq
  have hw : ‖w * z ^ n‖ = ‖w‖ := by rw [norm_mul, norm_zpow, hz, one_zpow, mul_one]
  rw [← hq, ← hw]
  exact (l.bound (v.short (hs.2.2 _).1) (Gauge.cx_apply hd _) (Gauge.cx_apply hx _)).2 _
    ⟨hn.1, hn.2.le⟩

theorem Wind.slices_at {p} (hs : τ.Wind z p s) (v : τ.Venue h) (hz : ‖z‖ = 1)
    (hp : ∀ w, Page.Wrap (p w)) (hj : θ.Level h j)
    (hx : (stGauge θ j).cx.mem (τ.datum s)) (w : ℂ) :
    ∃ C, ∀ t, stGauge θ j (τ.slice t (s w)) C :=
  let ⟨_, hR, _, hp⟩ := Page.wrap_cx hp (θ.S ^ 4)
  let ⟨_, l⟩ := v.desk (fb := true) v.pos .zero hj hR
  let ⟨_, hx⟩ := hx
  ⟨_, l.slices v hR hs.echo hz
    (vol_valid.cx.mono ((v.pitch hz).vol hp τ.slab) (le_max_left ..))
    (st_valid.cx.mono hx (le_max_right ..)) w⟩

theorem Wind.slices {p} (hs : τ.Wind z p s) (v : τ.Venue h) (hz : ‖z‖ = 1)
    (hp : ∀ w, Page.Wrap (p w)) (w : ℂ) :
    ∃ C, ∀ t, stGauge θ θ.mid (τ.slice t (s w)) C :=
  hs.slices_at v hz hp v.mid hs.echo.mid w

theorem Loop.slices {p s} (hs : τ.Loop p s) (v : τ.Venue h) (hp : Page.Wrap p) :
    ∃ C, ∀ t, stGauge θ θ.mid (τ.slice t s) C := by
  simpa using hs.single.slices v norm_one (fun _ => by rw [Cx.single_apply]; exact hp.smul _) 1

/-! ## An upper bound on the unstable spectrum -/

theorem Venue.huge [Green.Fast] (v : τ.Venue h) (a : ℝ) :
    ∃ r > a, τ.Un r = ⊥ := by
  let p := stGauge θ θ.floor
  obtain ⟨M, hm, hb⟩ := v.A_bound v.floor
  have hd : Green.Decay p p τ.A M 1 := by
    intro n
    rw [one_mul]
    induction n with
    | zero =>
      rw [pow_zero, Nat.cast_zero, Green.w_zero]
      exact ⟨zero_le_one, fun _ _ hx => by rw [one_mul]; exact hx⟩
    | succ n ih =>
      rw [pow_succ', Nat.cast_succ, Green.w_add]
      refine ⟨mul_nonneg (Green.w_nn ..) (Green.w_nn ..), fun _ _ hx => ?_⟩
      refine st_valid.mono (hb (ih.2 hx)) ?_
      rw [mul_comm (Green.weight M (n : ℤ)) (Green.weight M 1), mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (st_valid.nonneg (ih.2 hx))
      simp only [Green.weight, Int.cast_one, one_mul]
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp M)
  obtain ⟨r, hr⟩ := exists_gt (max a (M / τ.P))
  obtain ⟨ha, ht⟩ := max_lt_iff.mp hr
  have h20 : 20 ≤ θ.floor := by unfold Turf.floor; upar at v.valid.tower
  exact ⟨r, ha, (hd.fast (st_banach h20) st_valid
    ((div_lt_iff₀ v.pos).mp ht)).past_bot st_valid⟩

end Take

end Stab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
