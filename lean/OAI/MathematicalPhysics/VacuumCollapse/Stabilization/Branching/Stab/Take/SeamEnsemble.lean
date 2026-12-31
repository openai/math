module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamMotion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeDaisy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GaugeFill
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamCurve
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take

open scoped Names

open_stabilization_methods

/-!
# Response estimates, including variations

Implements `MotionAPI` and `TransportAPI` — full exponential
estimates, in particular with the sharper fixed-input loss, and control of
mixed differences. See Hc, Hf, Hi.
-/

set_option autoImplicit false
set_option genSizeOf false

noncomputable section

section
open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Set SmoothBranching.Ultra SmoothBranching.Green
open scoped SmoothBranching.FastInstances

section

variable {θ : Turf} [Tracks]

/-! ## Weighted gauges -/

abbrev swell (θ : Turf) (j P r : ℝ) :=
  full (stGauge θ j) (r * P)

/-- `Body.sound` on an interval of indices. -/
abbrev tone (θ : Turf) (P r : ℝ) (I : Set ℤ) :=
  (window (Body.volume θ (wide P)) (r * P) I).pull (Body.series θ P)

omit [Tracks] in
theorem tone_valid {P r : ℝ} {I : Set ℤ} : (tone θ P r I).Valid :=
  (valid Body.volume_valid ..).pull (map_add _) (map_smul _)

variable {τ : Take θ} {σ : Hy (Take θ)} {h : ℕ}
variable {P r R c M : ℝ} {x : ℤ → State θ}

theorem Venue.spread (v : τ.Venue h) : τ.Start true (-τ.P) := by
  simpa using v.start (-1)

omit [Tracks] in
theorem in_wide (hP : 0 < P) : Icc 0 P ⊆ wide P :=
  Icc_subset_Icc (neg_nonpos.mpr hP.le) (by linarith only [hP])

omit [Tracks] in
theorem wide_lt (hP : 0 < P) : -P < 2 * P := by linarith only [hP]

theorem Venue.verse (v : τ.Venue h) {s : Song θ} (hs : τ.Flows s)
    (hp : τ.Spool s.tape) (n : ℤ) :
    let u := Song.shift τ.P n s
    τ.FlowOn true (wide τ.P) u ∧ τ.slice (-τ.P) u = τ.slices s (n - 1) :=
  ⟨v.restrict (v.shift hs n) (subset_univ _) .univ v.spread.stage,
   (v.slice_shift hs hp ..).trans (by
     rw [slices_apply, Int.cast_sub, Int.cast_one, sub_mul, one_mul, neg_add_eq_sub])⟩

variable [StateAPI]

theorem window_down {i j : ℝ} {I : Set ℤ}
    (hx : window (stGauge θ j) r I x c) (le : i ≤ j) :
    window (stGauge θ i) r I x c :=
  ⟨hx.1, fun n hn => st_down (hx.2 n hn) le⟩

theorem swell_valid {j : ℝ} : (swell θ j P r).Valid :=
  full_valid st_valid _

/-- Cost to use the preceding slice. -/
structure ShiftBill (r W : ℝ) : Prop where
  one : 1 ≤ W
  weight_le : weight r (-1) ≤ W

variable {W : ℝ}

section
omit [Tracks] [StateAPI]

theorem shiftBill (r : ℝ) : ∃ W, ShiftBill r W :=
  ⟨_, le_max_left .., le_max_right ..⟩

theorem ShiftBill.mono (w : ShiftBill r W) {s} (h : r ≤ s) :
    ShiftBill s W :=
  ⟨w.one, (w_past h (by decide)).trans w.weight_le⟩

theorem ShiftBill.nonneg (w : ShiftBill r W) : 0 ≤ W := zero_le_one.trans w.one

theorem ShiftBill.prev (w : ShiftBill r W) (hc : 0 ≤ c) (n : ℤ) :
    c * weight r (n - 1) ≤ W * (c * weight r n) := by
  rw [sub_eq_add_neg, w_add, ← mul_assoc, mul_comm _ (weight r (-1))]
  exact mul_le_mul_of_nonneg_right w.weight_le (mul_nonneg hc (w_nn ..))

end

theorem Desk.tone (v : τ.Venue h) {j}
    (l : τ.Desk true (-τ.P) (2 * τ.P) j R M)
    (w : ShiftBill (r * τ.P) W)
    {s} (hs : τ.Flows s) (hp : τ.Spool s.tape)
    {I : Set ℤ} (hI : IsLowerSet I)
    (hd : τ.loud j R r s.drive c)
    (hx : window (stGauge θ j) (r * τ.P) I (τ.slices s) c) :
    tone θ τ.P r I s.body (M * W * c) := by
  refine ⟨mul_nonneg (mul_nonneg l.nonneg w.nonneg) hx.1, fun n hn => ?_⟩
  obtain ⟨f, e⟩ := v.verse hs hp n
  rw [mul_assoc, mul_assoc]
  refine (l.bound f ?_ ?_).1
  · rw [Song.drive_shift]
    exact volume_valid.mono (hd n)
      (le_mul_of_one_le_left (mul_nonneg hx.1 (w_nn ..)) w.one)
  · rw [e]
    exact st_valid.mono (hx.2 _ (hI (sub_one_lt _).le hn)) (w.prev hx.1 n)

theorem Desk.enlarge {a z j M'}
    (l : τ.Desk true a z j R M) (hle : M ≤ M') :
    τ.Desk true a z j R M' where
  nonneg := l.nonneg.trans hle
  bound hs hd hx :=
    let le := mul_le_mul_of_nonneg_right hle (st_valid.nonneg hx)
    let ⟨h, e⟩ := l.bound hs hd hx
    ⟨Body.volume_valid.mono h le, fun t ht => st_valid.mono (e t ht) le⟩

theorem Priced.desk_plain (l : Priced .base P σ h)
    {a z : ℝ} (haz : a < z) (ha : Ev (σ.Start true a))
    {j : ℝ} (hj : θ.Level h j) (hR : 0 < R) :
    ∃ M : ℝ, Ev (σ.Desk true a z j R M) := by
  obtain ⟨_, hm, e⟩ := l.desk haz ha hj hR
  obtain ⟨M, g⟩ := bound_one_iff.mp (Budget.bound_base.mp hm)
  refine ⟨M, ?_⟩
  filter_upwards [e, g] with _ d c
  exact d.enlarge ((le_abs_self _).trans c)

omit [StateAPI] in
theorem Priced.spread (l : Priced .base P σ h) :
    Ev (σ.Start true (-P)) := by
  filter_upwards [l.period, l.venue] with _ p v
  exact p ▸ v.spread

/-! ## Recovery from the recurrence residual

Works on the whole line, with one cost across the range
of levels because we only pass to the fast part after an
estimate at the floor.
-/

abbrev solveG (τ : Take θ) (r : ℝ) :=
  Green.green (stGauge θ θ.floor) τ.A (r * τ.P)

structure Repair (τ : Take θ) (h : ℕ) (r M : ℝ) : Prop where
  venue : τ.Venue h
  gap : τ.Separated r
  nonneg : 0 ≤ M
  solve {j : ℕ} (lo : θ.S + 60 ≤ j) (hi : j ≤ h) {f c}
    (hf : swell θ j τ.P r f c) :
    defect τ.A (solveG τ r f) = f ∧
      swell θ (j - 0.01) τ.P r (solveG τ r f) (M * c)

theorem Repair.estimate (u : τ.Repair h r M) {j : ℕ} (lo : θ.S + 60 ≤ j)
    (hi : j ≤ h)
    (hx : (swell θ θ.floor τ.P r).mem x)
    (hf : swell θ j τ.P r (defect τ.A x) c) :
    swell θ (j - 0.01) τ.P r x (M * c) :=
  (green_defect st_valid u.gap hx) ▸ (u.solve lo hi hf).2

omit [Tracks] [StateAPI] in
theorem start_high {j : ℕ} (lo : θ.S + 60 ≤ j) :
    θ.mid ≤ j - (0.01 : ℝ) := by
  unfold Turf.mid
  have : (θ.S : ℝ) + 60 ≤ j := by exact_mod_cast lo
  linarith only [this]

omit [Tracks] [StateAPI] in
theorem start_high' {j : ℕ} (lo : θ.S + 60 ≤ j) :
    θ.mid ≤ j :=
  (start_high lo).trans (sub_le_self _ (by norm_num))

omit [Tracks] [StateAPI] in
theorem levelS {j : ℕ} (lo : θ.S ≤ j) (hi : j ≤ h) :
    θ.Level h j := by
  have b : θ.bottom ≤ (θ.S : ℝ) := by
    unfold Turf.bottom
    linarith only [Nat.cast_nonneg (α := ℝ) θ.S]
  exact ⟨b.trans (Nat.cast_le.mpr lo), Nat.cast_le.mpr hi⟩

theorem repair {U}
    (v : τ.Venue h) (u : τ.Upgrade h r U)
    (s : Split (stGauge θ θ.floor) (stGauge θ θ.readLevel) τ.A (r * τ.P) M) :
    τ.Repair h r (U * max M 1) := by
  refine ⟨v, s.gap, mul_nonneg u.nonneg (s.nonneg.trans (le_max_left ..)), ?_⟩
  intro j lo hi f c hf
  obtain ⟨hx, e⟩ := s.green_eq (window_down hf (θ.read_le.trans (start_high' lo)))
  rw [mul_assoc]
  refine ⟨e, u.interval isLowerSet_univ (by omega) hi
    ((full_valid st_valid _).mono hx (mul_le_mul_of_nonneg_right (le_max_left ..) hf.1))
    ?_⟩
  rw [e]
  exact (full_valid st_valid _).mono hf (le_mul_of_one_le_left hf.1 (le_max_right ..))

variable {r' : Hy ℝ}

omit [Tracks] [StateAPI] in
theorem rate_above {s : ℝ} (hs : s < r) (hr' : r' - r ≺₀ 1) : Ev (s ≤ r') := by
  filter_upwards [hr' (sub_pos.mpr hs)] with _ h
  rw [abs_one, mul_one, abs_le] at h
  linarith only [h.1]

section
variable [Fast] [Cold] [Dichotomy]

theorem Venue.repair (v : τ.Venue h) (hr : θ.frost < r) (hg : τ.Separated r) :
    ∃ M, τ.Repair h r M :=
  let ⟨_, s⟩ := v.split hr hg
  let ⟨_, u⟩ := v.upgrade hr
  ⟨_, Take.repair v u s⟩

theorem Limit.repair (l : τ.Limit σ) (hr : θ.frost < r) (hg : τ.Separated r)
    (hr' : r' - r ≺₀ 1) :
    ∃ M : ℝ, Ev (σ.Repair θ.roof r' M) := by
  obtain ⟨S, e⟩ := (l.split hr hg hr').bound
  obtain ⟨_, hr₀, hle⟩ := exists_between hr
  obtain ⟨U, d⟩ := l.priced.upgrade hr₀
  refine ⟨U * max S 1, ?_⟩
  filter_upwards [e, d, l.priced.venue, rate_above hle hr'] with _ s u v h
  exact Take.repair v (u.of_le (mul_le_mul_of_nonneg_right h v.pos.le)) s

omit [Tracks] [StateAPI] [Fast] [Cold] [Dichotomy] in
theorem const_tends (r : ℝ) : r - r ≺₀ 1 := by simp only [sub_self]; exact .zero

end

/-! ## Full solutions -/

def kicks (τ : Take θ) (P : ℝ) (d : Drive) (n : ℤ) : State θ :=
  τ.kick (Drive.shift P (n - 1) d)

omit [StateAPI] in
theorem kicks_zero (τ : Take θ) (P : ℝ) : τ.kicks P 0 = 0 :=
  funext fun _ => by simp [kicks]

variable {d : Drive}

theorem Streams.defect_eq {s : Song θ} (g : τ.Streams r d s) (v : τ.Venue h)
    (hp : τ.Spool d.tape) :
    defect τ.A (τ.slices s) = τ.kicks τ.P d := by
  rw [← g.drive] at hp ⊢
  exact funext fun n => by
    have h := v.recurrence g.plays.1 hp (n - 1)
    rw [sub_add_cancel] at h
    rw [defect_apply, h, add_sub_cancel_left]
    rfl

theorem Streams.shift_eq {s : Song θ} (g : τ.Streams r d s) (v : τ.Venue h)
    (hg : τ.Separated r) (hp : τ.Spool d.tape) (n : ℤ) :
    Song.shift τ.P n s = τ.green r (Drive.shift τ.P n d) := by
  rw [← g.drive] at hp ⊢
  refine (v.green_eq hg (v.shift g.plays.1 n) ?_).symm
  obtain ⟨_, hx⟩ := g.keeps
  rw [Keeps, v.slices_shift g.plays.1 hp]
  exact ⟨_, window_advance hx n fun _ _ => trivial⟩

theorem Desk.kicks (v : τ.Venue h)
    {j : ℝ} (hj : θ.Level h j) (hR : 0 < R)
    (l : τ.Desk true 0 τ.P j R M) (w : ShiftBill (r * τ.P) W)
    (hd : τ.loud j R r d c) :
    swell θ j τ.P r (τ.kicks τ.P d) (M * W * c) := by
  have hc := loud_valid.nonneg hd
  refine ⟨mul_nonneg (mul_nonneg l.nonneg w.nonneg) hc, fun n _ => ?_⟩
  rw [mul_assoc, mul_assoc]
  exact (l.kick_bound v hj hR).2 (volume_restrict
    (volume_valid.mono (hd (n - 1)) (w.prev hc n)) (in_wide v.pos))

theorem Venue.streams (v : τ.Venue h) (hg : τ.Separated r)
    (hd : τ.Admit θ.mid d)
    (hx : swell θ θ.mid τ.P r x c)
    (e : defect τ.A x = τ.kicks τ.P d) :
    τ.Streams r d (τ.green r d) ∧ τ.slices (τ.green r d) = x := by
  have rec' (n) : x (n + 1) = τ.A (x n) + τ.kick (Drive.shift τ.P n d) := by
    rw [add_comm (τ.A _), ← sub_eq_iff_eq_add, ← defect_succ, e, kicks, add_sub_cancel_right]
  obtain ⟨s, f, rfl, rfl⟩ := v.through v.mid hd (fun n => ⟨_, full_at hx n⟩) rec'
  have hk : τ.Keeps r s := ⟨_, window_down hx θ.floor_le⟩
  rw [v.green_eq hg f hk]
  exact ⟨⟨⟨f, _, slices_zero .. ▸ full_at hx 0⟩, rfl, hk⟩, rfl⟩

variable {j : ℕ}

theorem Repair.go {K D : ℝ}
    (u : τ.Repair h r M)
    (w : ShiftBill (r * τ.P) W)
    (lo : θ.S + 60 ≤ j) (hi : j ≤ h) (hR : 0 < R)
    (l : τ.Desk true 0 τ.P j R K)
    (b : τ.Desk true (-τ.P) (2 * τ.P) θ.mid R D) :
    τ.Amp (τ.green r) r R j (max 1 (D * W) * max 1 (M * (K * W))) := by
  let L := max 1 (M * (K * W))
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left ..)
  have hC := mul_nonneg (zero_le_one.trans (le_max_left 1 (D * W))) hL
  have both {d c} (hd : τ.loud j R r d c) :
      τ.Streams r d (τ.green r d) ∧
      swell θ (j - 0.01) τ.P r (τ.slices (τ.green r d)) (L * c) := by
    obtain ⟨e, hx⟩ := u.solve lo hi (l.kicks u.venue (levelS (by omega) hi) hR w hd)
    obtain ⟨g, e⟩ := u.venue.streams u.gap
      (Admit.of_ball hR (loudGauge_down hd (start_high' lo)))
      (window_down hx (start_high lo)) e
    rw [← e, ← mul_assoc] at hx
    exact ⟨g, swell_valid.mono hx (mul_le_mul_of_nonneg_right
      (le_max_right ..) (loud_valid.nonneg hd))⟩
  refine ⟨fun ⟨_, hd⟩ => (both hd).1, ?_, ⟨hC, ?_⟩, hC, ?_⟩
  · rintro d ⟨_, hd⟩
    exact (both hd).1.shift_eq u.venue u.gap (Admit.of_ball hR hd).spool
  · intro d c hd
    exact swell_valid.mono (both hd).2 (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hL (le_max_left ..)) (loud_valid.nonneg hd))
  · intro d c hd
    obtain ⟨g, hx⟩ := both hd
    have hc := loud_valid.nonneg hd
    have hd' : τ.loud θ.mid R r (τ.green r d).drive (L * c) := by
      rw [g.drive]
      exact loud_valid.mono (loudGauge_down hd (start_high' lo))
        (le_mul_of_one_le_left hc (le_max_left ..))
    have a := b.tone u.venue w g.plays.1 (Admit.of_ball hR hd').spool
      isLowerSet_univ hd' (window_down hx (start_high lo))
    rw [mul_assoc]
    exact Body.sound_valid.mono a (mul_le_mul_of_nonneg_right (le_max_right ..)
      (mul_nonneg hL hc))

variable [Fast] [Cold] [Dichotomy]

theorem Venue.make (v : τ.Venue h) (hr : θ.frost < r) (hg : τ.Separated r)
    (hR : 0 < R) (lo : θ.S + 60 ≤ j) (hi : j ≤ h) :
    ∃ M, τ.Amp (τ.green r) r R j M := by
  obtain ⟨_, u⟩ := v.repair hr hg
  obtain ⟨_, w⟩ := shiftBill (r * τ.P)
  obtain ⟨_, l⟩ := v.desk (fb := true) v.pos .zero (levelS (by omega) hi) hR
  obtain ⟨_, b⟩ := v.desk (wide_lt v.pos) v.spread v.mid hR
  exact ⟨_, u.go w lo hi hR l b⟩

theorem Limit.make (l : τ.Limit σ)
    (hr : θ.frost < r) (hg : τ.Separated r)
    (hr' : r' - r ≺₀ 1)
    (hR : 0 < R) (lo : θ.S + 60 ≤ j) (hi : j ≤ θ.roof) :
    ∃ M : ℝ, 0 ≤ M ∧ Ev (σ.Amp (σ.green r') r' R j M) := by
  obtain ⟨M, e⟩ := l.repair hr hg hr'
  obtain ⟨W, w⟩ := shiftBill (θ.frost * τ.P)
  obtain ⟨K, k⟩ := l.priced.desk_plain l.ready.pos (.of_forall .zero)
    (levelS (by omega) hi) hR
  obtain ⟨D, d⟩ := l.priced.desk_plain (wide_lt l.ready.pos) l.priced.spread l.ready.mid hR
  refine ⟨max 1 (D * W) * max 1 (M * (K * W)), by positivity, ?_⟩
  filter_upwards [e, k, d, l.priced.period, rate_above hr hr'] with _ u k d p h
  rw [← p] at k d w
  exact u.go (w.mono (mul_le_mul_of_nonneg_right h u.venue.pos.le)) lo hi hR k d

end

/-! ## A common setting for boxes

`Reed` keeps only a finite number of desk estimates. This enables
treating the near-pair estimates as a special case, an edge of
infinitesimal length.
-/

section

variable {θ : Turf} [Tracks]

def lhs (P : ℝ) : Bool → ℝ
  | false => 0
  | true => -P

def rhs (P : ℝ) : Bool → ℝ
  | false => P
  | true => 2 * P

structure Reed (τ : Take θ) (R : ℝ) (n : ℕ) (b : Budget)
    (B : Hy Box) (σ : HC (Take θ)) : Prop where
  ready : τ.Ready
  radius : 0 < R
  dim : Ev (B.dim ≤ n)
  limit (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ B.axes)) : τ.Limit (vertex s σ)
  desk (k : Bool) {j : ℕ} (lo : θ.S ≤ j) (hi : j ≤ θ.roof) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (DeskBox τ.P B σ true (lhs τ.P k) (rhs τ.P k) j R M)

variable {τ : Take θ} {B : Hy Box} {R : ℝ}

omit [Tracks] in
theorem lr {P} (hP : 0 < P) (k) : lhs P k < rhs P k := by
  cases k
  · exact hP
  · exact wide_lt hP

theorem Limit.lhs_start {σ : Hy (Take θ)} (l : τ.Limit σ)
    (k) : Ev (σ.Start true (lhs τ.P k)) := by
  cases k
  · exact .of_forall .zero
  · exact l.priced.spread

section
variable {σ : HC (Take θ)} {b : Budget} {n : ℕ}

theorem Organ.reed (o : τ.Organ b B σ) (hR : 0 < R) :
    τ.Reed R 10 b B σ := by
  have v := (o.limit ∅ (.of_forall (by intro; exact Finset.empty_subset _))).ready
  refine ⟨v, hR, o.board.dim, o.limit, ?_⟩
  intro k j lo hi
  exact o.board.deskBox (lr v.pos k)
    (ev_at.mpr fun _ hs => (o.limit _ hs).lhs_start k) (levelS lo hi) hR

theorem Reed.basic (o : τ.Reed R n b B σ) :
    Ev (B.At (σ.P = τ.P ∧ σ.Ready)) :=
  ev_at.mpr fun _ hs =>
    let p := (o.limit _ hs).priced; ev_and.mpr ⟨p.period, p.venue⟩

end
end

section Edge

variable {θ : Turf} [Tracks] {τ : Take θ} {σ : Hy (Take θ)}

omit [Tracks] in
theorem ev_eq {σ' : Hy (Take θ)} (h : Ev (σ = σ'))
    {p : Hy (Take θ → Prop)} : Ev (p σ) ↔ Ev (p σ') :=
  ⟨fun e => filter_all _ => ¡h ▸ ¡e, fun e => filter_all _ => ¡h ▸ ¡e⟩

theorem via {σ' : Hy (Take θ)} (l : τ.Limit σ) (h : Ev (σ = σ')) :
    τ.Limit σ' where
  ready := l.ready
  priced := {
    period := (ev_eq h (p := fun ρ => ρ.P = τ.P)).mp l.priced.period
    venue := (ev_eq h (p := Ready)).mp l.priced.venue
    desk := fun haz ha hj hR =>
      let ⟨_, c, e⟩ := l.priced.desk haz ((ev_eq h (p := fun ρ => ρ.Start _ _)).mpr ha) hj hR
      ⟨_, c, filter_all _ => ¡h ▸ ¡e⟩
    ice :=
      let ⟨H, _, c, e⟩ := l.priced.ice
      ⟨H, _, c, filter_all _ => ¡h ▸ ¡e⟩ }
  close := {
    period := (ev_eq h (p := fun ρ => ρ.P = τ.P)).mp l.close.period
    rub := fun haz ha ha' hj hR =>
      let ⟨_, c, e⟩ := l.close.rub haz ha ((ev_eq h (p := fun ρ => ρ.Start _ _)).mpr ha') hj hR
      ⟨_, c, filter_all _ => ¡h ▸ ¡e⟩ }
  gamma := fun _ hx =>
    (ev_eq h (p := fun ρ => |ρ.γ - τ.γ| ≤ _)).mp (l.gamma hx)

variable [StateAPI]

theorem desk_edge {ρ : Take θ} (v : ρ.Ready) (e : ρ.P = τ.P)
    {a z j R M ε : ℝ} (haz : a < z) (ha : ρ.Start true a)
    (hj : θ.Level θ.roof j) (hR : 0 < R)
    (l : τ.Desk true a z j R M) (k : ρ.Desk true a z j R M)
    (r : τ.Rub ρ true a z j R ε)
    {B : Box} (ax : B.axes = {0}) (le : ε ≤ B.len 0) :
    DeskBox τ.P B (daisy τ ρ) true a z j R (M + 1) := by
  refine ⟨add_nonneg l.nonneg zero_le_one, ?_⟩
  intro s c hs hd hx
  obtain ⟨f, g⟩ := (Box.at_singleton ax).mp hs
  obtain ⟨d, d', d₁⟩ := (volume_valid.box_singleton_iff ax).mp hd
  obtain ⟨x, x', x₁⟩ := (st_valid.box_singleton_iff ax).mp hx
  have hc := volume_valid.nonneg d
  have p := (l.enlarge (le_add_of_nonneg_right zero_le_one)).bound f d x
  have q := (k.enlarge (le_add_of_nonneg_right zero_le_one)).bound g
    (by unfold vol; rw [e]; exact d') x'
  obtain ⟨b, t⟩ := r.compare k v e haz ha hj hR f g d x d₁ x₁
  have m : M * (c * B.len 0) + ε * c ≤ (M + 1) * c * B.len 0 := by
    rw [mul_assoc (M + 1), add_mul, one_mul, mul_comm ε]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left le hc)
  have low : j - 10 ≤ j := sub_le_self _ (by norm_num)
  exact ⟨(Body.volume_valid.box_singleton_iff ax).mpr ⟨p.1, q.1, Body.volume_valid.mono b m⟩,
    fun w hw => (st_valid.box_singleton_iff ax).mpr
      ⟨st_down (p.2 w hw) low, st_down (q.2 w hw) low, st_valid.mono (t w hw) m⟩⟩

open Filter

variable {R : ℝ}

theorem Limit.reed (l : τ.Limit σ) (hR : 0 < R) :
    ∃ B : Hy Box, Bud .base B ∧ τ.Reed R 1 .base B (daisy τ σ) := by
  have h : ∀ᶠ B : Hy Box in buds .base, ∀ k, ∀ j ∈ Icc θ.S θ.roof,
      ∃ M : Hy ℝ, M ≲[.base] 1 ∧ Ev (DeskBox τ.P B (daisy τ σ) true
        (lhs τ.P k) (rhs τ.P k) j R M) := by
    refine eventually_all.mpr fun k => (eventually_all_finite (finite_Icc ..)).mpr fun j hj => ?_
    have haz := lr l.ready.pos k
    have ha := ev_const.mp (l.ready.limit.lhs_start k)
    have lev := levelS hj.1 hj.2
    obtain ⟨M, d⟩ := l.ready.desk haz ha lev hR
    obtain ⟨N, d'⟩ := l.priced.desk_plain haz (l.lhs_start k) lev hR
    obtain ⟨_, g, r⟩ := l.close.rub haz (.of_forall ha) (l.lhs_start k) lev hR
    obtain ⟨_, g, hp, he⟩ := g.little.out
    filter_upwards [eventually_bud .base, eventually_le_bud g hp] with B b w
    refine ⟨max M N + 1, .const _, ?_⟩
    filter_upwards [l.priced.venue, l.priced.period, l.lhs_start k,
      d', r, he, b.axes, w] with _ v e a f u t ax le
    rw [abs_one, mul_one] at t
    exact desk_edge v e haz a lev hR (d.enlarge (le_max_left ..))
      (f.enlarge (le_max_right ..)) u ax ((le_abs_self _).trans (t.trans le))
  obtain ⟨B, b, d⟩ := ((eventually_bud _).and h).exists
  refine ⟨B, b, l.ready, hR, ?_, ?_, fun k _ lo hi => d k _ ⟨lo, hi⟩⟩
  · filter_upwards [b.axes] with _ ax
    simp [Box.dim, ax]
  · intro s hs
    obtain g|g := b.split hs
    · apply via l.ready.limit
      filter_upwards [g] with _ e
      rw [e]; rfl
    · apply via l
      filter_upwards [g] with _ e
      rw [e]; rfl

end Edge

/-! ## Desk estimates on a box carried to sequence gauges -/

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {p : Gauge E} {x : Cu (ℤ → E)} {B : Box} {r c : ℝ} {I : Set ℤ}

theorem box_window :
    (window p r I).box B x c ↔ window (p.box B) r I (fun n => x n) c := by
  constructor
  · intro hx
    exact ⟨(Gauge.box_vertex hx (Finset.empty_subset _)).1, fun n hn =>
      Gauge.box_map hx (LinearMap.proj n) fun _ h => h.2 n hn⟩
  · intro hx f hf
    refine ⟨hx.1, fun n hn => ?_⟩
    rw [Box.coeff, Pi.smul_apply, cdif_apply]
    exact hx.2 n hn f hf

end

section

variable {θ : Turf} [Tracks] [StateAPI] {τ : Take θ}
variable {P r R j M W c : ℝ} {B : Box} {σ : Cu (Take θ)}

theorem DeskBox.step (hP : 0 < P) (hv : B.At (σ.P = P ∧ σ.Ready))
    (l : DeskBox P B σ true 0 P j R M)
    (hj : θ.Level θ.roof j) (hR : 0 < R)
    {d : Cu Drive} {x : Cu (State θ)}
    (hd : (volume θ P j (Icc 0 P) R θ.gain).box B d c)
    (hx : (stGauge θ j).box B x c) :
    (stGauge θ (j - 10)).box B (σ.A x + σ.kick d) (M * c) := by
  let s : Cu (Song θ) := σ.perform true 0 P (x, d)
  have a : B.At (σ.FlowOn true (Icc 0 P) s ∧ s.drive = d ∧ σ.slice 0 s = x) := by
    intro _ hs
    obtain ⟨p, v⟩ := hv hs
    exact v.perform_spec hP .zero hj hR
      ⟨c, by unfold vol; rw [p]; exact Gauge.box_at hd hs⟩ ⟨c, Gauge.box_at hx hs⟩
  have g := (l.bound (s := s) (fun _ hs => (a hs).1)
    (Gauge.box_congr hd (fun _ hs => (a hs).2.1.symm))
    (Gauge.box_congr hx (fun _ hs => (a hs).2.2.symm))).2 P (right_mem_Icc.mpr hP.le)
  refine Gauge.box_congr g ?_
  intro _ hs
  obtain ⟨p, v⟩ := hv hs
  obtain ⟨f, e, k⟩ := a hs
  have u := v.step (p ▸ f)
  rwa [p, e, k] at u

theorem DeskBox.fault (hv : B.At (σ.P = τ.P ∧ σ.Ready)) (hP : 0 < τ.P)
    (l : DeskBox τ.P B σ true 0 τ.P j R M)
    (hj : θ.Level θ.roof j) (hR : 0 < R) (w : ShiftBill (r * τ.P) W)
    {d : Cu Drive} {x : Cu (ℤ → State θ)}
    (hd : (τ.loud j R r).box B d c)
    (hx : (swell θ j τ.P r).box B x c) :
    (swell θ (j - 10) τ.P r).box B (defect σ.A x - σ.kicks τ.P d)
      ((1 + M * W) * c) := by
  have h := box_window.mp hx
  refine box_window.mpr
    ⟨mul_nonneg (add_nonneg zero_le_one (mul_nonneg l.nonneg w.nonneg)) h.1,
      fun n _ => ?_⟩
  have k := l.step hP hv hj hR
    (Gauge.box_map hd (Drive.shift τ.P (n - 1)) fun _ g =>
      volume_restrict (g (n - 1)) (in_wide hP)) (full_at h (n - 1))
  have k' := (st_valid.box _).mono k (mul_le_mul_of_nonneg_left (w.prev h.1 n) l.nonneg)
  rw [mul_assoc, add_mul, one_mul, mul_assoc]
  exact Gauge.box_congr ((st_valid.box B).sub
    (fun f hf => st_down (full_at h n f hf) (sub_le_self _ (by norm_num))) k')
    (fun _ _ => (sub_sub ..).symm)

theorem DeskBox.tone (hv : B.At (σ.P = τ.P ∧ σ.Ready))
    (l : DeskBox τ.P B σ true (-τ.P) (2 * τ.P) j R M)
    (w : ShiftBill (r * τ.P) W)
    {I : Set ℤ} (hI : IsLowerSet I)
    {s : Cu (Song θ)} (hs : B.At (σ.Flows s ∧ σ.Spool s.tape))
    (hd : (τ.loud j R r).box B s.drive c)
    (hx : (window (stGauge θ j) (r * τ.P) I).box B (σ.slices s) c) :
    (tone θ τ.P r I).box B s.body (M * W * c) := by
  have h := box_window.mp hx
  refine (Gauge.box_pull_iff _).mpr (box_window.mpr
    ⟨mul_nonneg (mul_nonneg l.nonneg w.nonneg) h.1, fun n hn => ?_⟩)
  have a : B.At (
      σ.FlowOn true (wide τ.P) (Song.shift τ.P n s) ∧
      σ.slice (-τ.P) (Song.shift τ.P n s) = σ.slices s (n - 1)) := by
    intro _ hh
    obtain ⟨p, v⟩ := hv hh
    exact p ▸ v.verse (hs hh).1 (hs hh).2 n
  rw [mul_assoc, mul_assoc]
  refine (l.bound (s := Song.shift τ.P n s) (fun _ hh => (a hh).1) ?_ ?_).1
  · exact Gauge.box_map hd (Drive.shift τ.P n) fun _ g =>
      volume_valid.mono (g n) (le_mul_of_one_le_left (mul_nonneg h.1 (w_nn ..)) w.one)
  · exact Gauge.box_congr ((st_valid.box _).mono (h.2 _ (hI (sub_one_lt _).le hn))
      (w.prev h.1 n)) (fun _ hh => (a hh).2.symm)

end

section

variable {θ : Turf} [Tracks] [StateAPI] {τ : Take θ}
variable {B : Hy Box} {b : Budget} {P r R : ℝ} {a : Hy ℝ}
variable {n : ℕ} {σ : HC (Take θ)}

omit [Tracks] [StateAPI] in
theorem box_loud_down {d : HC Drive} {i j : ℝ}
    (hd : d ≲g[b, (τ.loud j R r).box B] a) (le : i ≤ j) :
    d ≲g[b, (τ.loud i R r).box B] a :=
  hd.map (.of_forall (fun _ h f hf => loudGauge_down (h f hf) le))

theorem box_window_down {x : HC (ℤ → State θ)} {I : Set ℤ} {i j : ℝ}
    (hx : x ≲g[b, (window (stGauge θ j) r I).box B] a) (le : i ≤ j) :
    x ≲g[b, (window (stGauge θ i) r I).box B] a :=
  hx.map (.of_forall (fun _ h f hf => window_down (h f hf) le))

omit [Tracks] [StateAPI] in
theorem joint {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : Gauge E} {q : Gauge F} (hp : p.Valid) (hq : q.Valid)
    {x : HC E} {y : HC F}
    (hx : x ≲g[b, p.box B] a) (hy : y ≲g[b, q.box B] a) :
    ∃ c : Hy ℝ, Ev (p.box B x c ∧ q.box B y c) ∧ c ≲[b] a :=
  ((hp.evValid.box B).prod_iff (hq.evValid.box B)
    (z := (fun [CIdx] => x, fun [CIdx] => y))).mpr ⟨hx, hy⟩

namespace Reed

variable (o : τ.Reed R n b B σ)
include o

theorem body {I : Set ℤ} (hI : IsLowerSet I)
    {s : HC (Song θ)} (hs : Ev (B.At (σ.Flows s ∧ σ.Spool s.tape)))
    (hd : s.drive ≲g[b, (τ.loud θ.S R r).box B] a)
    (hx : σ.slices s ≲g[b, (window (stGauge θ θ.S) (r * τ.P) I).box B] a) :
    s.body ≲g[b, (tone θ τ.P r I).box B] a := by
  obtain ⟨W, w⟩ := shiftBill (r * τ.P)
  obtain ⟨M, hM, e⟩ := o.desk true le_rfl (by upar at o.ready.valid.tower)
  obtain ⟨c, e', hc⟩ := joint loud_valid (valid st_valid ..) hd hx
  exact ⟨M * W * c, filter_all _ => (¡e).tone ¡(o.basic) w hI ¡hs (¡e').1 (¡e').2,
    (hM.mul_left (.const W)).mul_left hc⟩

theorem residual {j : ℕ} (lo : θ.S ≤ j) (hi : j ≤ θ.roof)
    {d : HC Drive} {x : HC (ℤ → State θ)}
    (hd : d ≲g[b, (τ.loud j R r).box B] a)
    (hx : x ≲g[b, (swell θ j τ.P r).box B] a) :
    defect σ.A x - σ.kicks τ.P d ≲g[b, (swell θ (j - 10) τ.P r).box B] a := by
  obtain ⟨W, w⟩ := shiftBill (r * τ.P)
  obtain ⟨M, hM, e⟩ := o.desk false lo hi
  obtain ⟨c, e', hc⟩ := joint loud_valid swell_valid hd hx
  have h : 1 + M * W ≲[b] 1 := .add .rfl (hM.mul_left (.const W))
  exact ⟨_, filter_all _ => (¡e).fault ¡(o.basic) o.ready.pos (levelS lo hi) o.radius
    w (¡e').1 (¡e').2, h.mul_left hc⟩

theorem apply_A {j : ℕ} (lo : θ.S ≤ j) (hi : j ≤ θ.roof) {x : HC (State θ)}
    (hx : x ≲g[b, (stGauge θ j).box B] a) :
    σ.A x ≲g[b, (stGauge θ (j - 10)).box B] a := by
  obtain ⟨M, hM, e⟩ := o.desk false lo hi
  obtain ⟨c, k, hc⟩ := hx
  refine ⟨_, ?_, hM.mul_left hc⟩
  filter_upwards [k, e, o.basic] with _ k e v
  exact Gauge.box_congr (e.step o.ready.pos v (levelS lo hi) o.radius
    ((volume_valid.box B).zero_of_nonneg ((st_valid.box B).nonneg k)) k)
    (fun _ _ => by change σ.A x + σ.kick 0 = _; rw [map_zero, add_zero])

/-! ## Inverting the recurrence on boxes -/

variable [Fast] [Cold] [Dichotomy]
variable (hr : θ.frost < r) (hg : τ.Separated r)
variable {j : ℕ} (lo : θ.S + 60 + 11 * n ≤ j) (hi : j ≤ θ.roof)
include hr hg lo hi

theorem estimate
    {d : HC Drive} {f x : HC (ℤ → State θ)}
    (hd : d ≲g[b, (τ.loud j R r).box B] a)
    (hf : f ≲g[b, (swell θ j τ.P r).box B] a)
    (he : Ev (B.At (defect σ.A x - σ.kicks τ.P d - f = 0)))
    (hv : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) →
      vertex s x ≲g[b, swell θ (j - 0.01) τ.P r] a) :
    x ≲g[b, (swell θ (j - 1 - 11 * n) τ.P r).box B] a := by
  let p i := swell θ (j - 1 - 11 * (i : ℕ)) τ.P r
  let q i := swell θ (j - 1 - 11 * (i : ℕ) - 10) τ.P r
  refine implicit_box o.dim p q (fun _ => swell_valid) (fun _ => swell_valid)
    (fun z => defect σ.A z - σ.kicks τ.P d - f) he ?_ ?_ ?_
  · exact (hv ∅ (.of_forall (by intro; exact Finset.empty_subset _))).map
      (.of_forall fun _ h => window_down h (by upar at o.ready.valid.tower))
  · intro i h y hy
    have le : j - 1 - 11 * (i : ℝ) ≤ j := by upar at o.ready.valid.tower
    refine (swell_valid.evValid.box B).sub ?_
      (box_window_down hf ((sub_le_self _ (by norm_num)).trans le))
    have k : j - 1 - 11 * (i : ℝ) = ((j - 1 - 11 * i : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      rfl
    dsimp only [p] at hy
    rw [k] at le hy ⊢
    exact o.residual (by omega) (by omega) (box_loud_down hd le) hy
  · intro i h s hs z t hz e
    have l := o.limit s hs
    obtain ⟨M, u⟩ := l.repair hr hg (const_tends r)
    obtain ⟨c, e, hc⟩ := e
    refine ⟨_, ?_, (Budget.Bound.const M).mul_left hc⟩
    filter_upwards [u, l.priced.period, hz, (hv s hs).mem, e, ev_at.mp he s hs] with
      _ u per hz hx e g
    let D := defect (vertex s σ).A
    let y := vertex s (σ.kicks τ.P d)
    change D (vertex s x) - y - vertex s f = 0 at g
    change q i (D z - y - vertex s f) c at e
    rw [sub_sub, ← sub_eq_zero.mp (show D (vertex s x) - (y + vertex s f) = 0 by
      rwa [← sub_sub]), ← map_sub] at e
    have le : θ.floor ≤ j - 1 - 11 * (i : ℝ) ∧ θ.floor ≤ j - (0.01 : ℝ) := by
      unfold Turf.floor; upar at o.ready.valid.tower [lo, h]
    have hx' : (swell θ θ.floor τ.P r).mem (z - vertex s x) :=
      let ⟨_, hz⟩ := hz
      let ⟨_, hx⟩ := hx
      swell_valid.sub_mem ⟨_, window_down hz le.1⟩ ⟨_, window_down hx le.2⟩
    let m := j - 1 - 11 * i - 10
    have k : j - 1 - 11 * (i : ℝ) - 10 = m := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      rfl
    dsimp only [q] at e
    rw [k] at e
    dsimp only [p]
    rw [← per] at e hx' ⊢
    refine window_down (u.estimate (by omega) (by omega) hx' e) ?_
    rw [← k, Nat.cast_add, Nat.cast_one]
    linarith only

theorem recovered {f : HC (ℤ → State θ)}
    (hf : f ≲g[b, (swell θ j τ.P r).box B] a) :
    solveG σ r f ≲g[b, (swell θ (j - 1 - 11 * n) τ.P r).box B] a := by
  have h (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ B.axes)) :
      Ev (vertex s (defect σ.A (solveG σ r f) - σ.kicks τ.P 0 - f = 0)) ∧
      vertex s (solveG σ r f) ≲g[b, swell θ (j - 0.01) τ.P r] a := by
    have l := o.limit s hs
    obtain ⟨M, u⟩ := l.repair hr hg (const_tends r)
    obtain ⟨_, e, hc⟩ := hf.vertex hs
    refine ⟨?_, _, ?_, (Budget.Bound.const M).mul_left hc⟩
    · filter_upwards [u, l.priced.period, e] with _ u p e
      rw [← p] at e
      change defect (vertex s σ).A (solveG (vertex s σ) r (vertex s f)) -
        (vertex s σ).kicks _ 0 - vertex s f = 0
      rw [kicks_zero, sub_zero, (u.solve (by omega) hi e).1, sub_self]
    · filter_upwards [u, l.priced.period, e] with _ u p e
      rw [← p] at e ⊢
      exact (u.solve (by omega) hi e).2
  exact o.estimate hr hg lo hi (loud_valid.evValid.box B).zero hf
    (ev_at.mpr fun _ hs => (h _ hs).1) (fun _ hs => (h _ hs).2)

theorem response {d : HC Drive}
    (hd : d ≲g[b, (τ.loud j R r).box B] a) :
    σ.slices (σ.green r d) ≲g[b, (swell θ (j - 1 - 11 * n) τ.P r).box B] a ∧
    (σ.green r d).body ≲g[b, (Body.sound θ τ.P r).box B] a := by
  have lo' : θ.S + 60 ≤ j := by omega
  have g : Ev (B.At (σ.Streams r d (σ.green r d) ∧ σ.Spool d.tape)) := by
    refine ev_at.mpr fun s hs => ?_
    have l := o.limit s hs
    obtain ⟨_, _, u⟩ := l.make hr hg (const_tends r) o.radius lo' hi
    obtain ⟨_, e, -⟩ := hd.vertex hs
    filter_upwards [u, l.priced.period, e] with _ u p e
    unfold loud at e
    rw [← p] at e
    exact ⟨u.streams ⟨_, e⟩, (Admit.of_ball o.radius e).spool⟩
  have x := o.estimate hr hg lo hi hd (swell_valid.evValid.box B).zero
    (x := σ.slices (σ.green r d))
  have hx : σ.slices (σ.green r d) ≲g[b, (swell θ (j - 1 - 11 * n) τ.P r).box B] a := by
    refine x ?_ ?_
    · filter_upwards [g, o.basic] with _ g v _ hs
      obtain ⟨p, v⟩ := v hs
      obtain ⟨g, h⟩ := g hs
      rw [g.defect_eq v h, p, sub_self]
      exact sub_zero _
    · intro s hs
      have l := o.limit s hs
      obtain ⟨M, _, u⟩ := l.make hr hg (const_tends r) o.radius lo' hi
      obtain ⟨_, e, hc⟩ := hd.vertex hs
      refine ⟨_, ?_, (Budget.Bound.const M).mul_left hc⟩
      filter_upwards [u, l.priced.period, e] with _ u p e
      unfold loud at e
      rw [← p] at e ⊢
      exact u.slices.2 e
  refine ⟨hx, o.body isLowerSet_univ ?_ ?_ (box_window_down hx
    (by upar at o.ready.valid.tower [lo]))⟩
  · filter_upwards [g] with _ g _ hs
    exact ⟨(g hs).1.plays.1, by rw [Song.tape, (g hs).1.drive]; exact (g hs).2⟩
  · refine box_loud_down (hd.box_congr (g.mono fun g _ hs => (g hs).1.drive.symm)) ?_
    exact Nat.cast_le.mpr (by omega)

end Reed

omit [Tracks] [StateAPI] in
theorem edge_op {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : Gauge E} {q : Gauge F} (hp : p.Valid) (hq : q.Valid)
    (hB : Bud b B) (g : HC (E → F))
    (h : ∀ (x : HC E) (s : Hy ℝ), x ≲g[b, p.box B] s → g x ≲g[b, q.box B] s) :
    (fun x => vertex {0} g x - vertex ∅ g x) ≺₀g[b, p.op q] 1 := by
  refine (hp.evValid.op_iff hq.evValid).mpr fun x s hx => ?_
  simp only [one_mul]
  exact (h x s (hx.const_box hp.evValid B)).sub_bud hq.evValid hB

end

public theorem mkMotion [Tracks] [StateAPI] [Fast] [Cold] [Dichotomy] : MotionAPI where
  amp := by intro _ _ _ v _ hr hg _ hR _ lo hi; exact v.make hr hg hR lo hi
  uniform := by intro _ _ _ l _ hr hg _ hr' _ hR _ lo hi; exact l.make hr hg hr' hR lo hi
  follows := by
    intro θ τ σ l r hr hg R hR j lo hi
    obtain ⟨B, b, o⟩ := l.reed hR
    have lo' : θ.S + 60 + 11 * 1 ≤ j := by omega
    let ρ : HC (Take θ) := daisy τ σ
    exact ⟨edge_op loud_valid swell_valid b (fun d => ρ.slices (ρ.green r d))
      (fun _ _ hd => box_window_down (o.response hr hg lo' hi hd).1
        (by push_cast; linarith only)),
      edge_op loud_valid Body.sound_valid b (fun d => (ρ.green r d).body)
        (fun _ _ hd => (o.response hr hg lo' hi hd).2)⟩
  green_box := by
    intro θ τ b B σ l r hr hg R hR j lo hi d a hd
    obtain ⟨g, h⟩ := (l.reed hR).response hr hg (by omega) hi hd
    exact ⟨box_window_down g (by push_cast; linarith only), h⟩

/-! ## Costs for a deck

Given two-sided bounds on the frame embedding at the floor,
all required estimates follow with controlled costs.
-/

variable {θ : Turf} [Tracks] [StateAPI] [Cold] [Dichotomy]
variable {τ : Take θ} {h n : ℕ} {r : ℝ} {f : Frame (State θ) n}

abbrev Cut (τ : Take θ) (r S : ℝ) :=
  Split (stGauge θ θ.floor) (stGauge θ θ.readLevel) τ.A (r * τ.P) S

structure Stringing (θ : Turf) (f : Frame (State θ) n) (L H : ℝ) : Prop where
  lo : Gauge.Lower (stGauge θ θ.floor) f.emb L
  hi : Gauge.ofNorm.op (stGauge θ θ.floor) f.emb H

omit [Cold] [Dichotomy] in
theorem Deck.stringing (d : τ.Deck r f) : ∃ L H, Stringing θ f L H :=
  let ⟨_, e⟩ := st_valid.finite_lower st_sep f.emb d.inj
  let ⟨_, g⟩ := st_valid.finite_upper f.emb fun a => past_mem st_valid (d.emb a)
  ⟨_, _, e, g⟩

def cash (L H S U D W : ℝ) :=
  max (max (U * (S * H)) ((D * W) * (U * (S * H))))
    (max (L * S) (L * (S * H)))

theorem Deck.costs (d : τ.Deck r f) (v : τ.Venue h)
    {L H S U D W} (t : Stringing θ f L H) (s : τ.Cut r S)
    (u : τ.Upgrade h r U) (k : τ.Desk true (-τ.P) (2 * τ.P) θ.mid 1 D)
    (w : ShiftBill (r * τ.P) W) :
    τ.DeckCost r f h (cash L H S U D W) := by
  let T := U * (S * H)
  have le : T ≤ cash L H S U D W := (le_max_left ..).trans (le_max_left ..)
  have hc := (mul_nonneg u.nonneg (mul_nonneg s.nonneg t.hi.1)).trans le
  have hj : θ.S + 60 ≤ h := by upar at v.valid.tower [v.roof]
  let x (a) := τ.slices (τ.slow r f a)
  have eq (a) : x a 0 = f.emb a := (slices_zero ..).trans (d.extends_slow a).slice
  have hom (a) : defect τ.A (x a) = 0 :=
    let e := d.extends_slow a; v.homogeneous e.flows e.drive
  have low {a c} (ha : ‖a‖ ≤ c) :
      past (stGauge θ θ.floor) (r * τ.P) (x a) (S * (H * c)) :=
    s.backward_bound (d.extends_slow a).remembers (hom a) (eq a ▸ t.hi.2 ha)
  have high {a c} (ha : ‖a‖ ≤ c) :
      past (stGauge θ (h - 0.01)) (r * τ.P) (x a) (T * c) := by
    rw [mul_assoc, mul_assoc]
    refine u.interval (isLowerSet_Iic _) (by omega) le_rfl (low ha) ?_
    rw [hom]; exact (past_valid st_valid _).zero_of_nonneg (low ha).1
  have slices {a c} (ha : ‖a‖ ≤ c) :=
    (past_valid st_valid _).mono (high ha)
      (mul_le_mul_of_nonneg_right le ((norm_nonneg _).trans ha))
  refine ⟨⟨hc, fun a _ ha => eq a ▸ past_end (slices ha)⟩, ⟨hc, ?_⟩,
    ⟨hc, fun _ _ ha => slices ha⟩, ⟨hc, ?_⟩, ?_⟩
  · intro x c hx
    have h := s.proj_bound.2 hx
    rw [d.proj ⟨_, hx⟩] at h
    refine (t.lo.bound h).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..))
      (st_valid.nonneg hx)
  · intro a c ha
    have e := d.extends_slow a
    refine tone_valid.mono (k.tone v w e.flows e.spool (isLowerSet_Iic _) ?_
      (window_down (high ha) (start_high hj))) ?_
    · rw [e.drive]; exact loud_valid.zero_of_nonneg (high ha).1
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..))
        (Gauge.ofNorm_valid.nonneg ha)
  · intro i hi a
    have h := (low (a := a) le_rfl).2 i hi
    rw [show x a i = _ from d.slow_slice a i] at h
    refine (t.lo.bound h).trans ?_
    rw [← mul_assoc, ← mul_assoc S, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (norm_nonneg _))
      (w_nn ..)

theorem Deck.fixed [Fast] (d : τ.Deck r f) (v : τ.Venue h) :
    ∃ M, τ.DeckCost r f h M :=
  let ⟨_, _, t⟩ := d.stringing
  let ⟨_, s⟩ := v.split d.rate d.gap
  let ⟨_, u⟩ := v.upgrade d.rate
  let ⟨_, k⟩ := v.desk (wide_lt v.pos) v.spread v.mid zero_lt_one
  let ⟨_, w⟩ := shiftBill (r * τ.P)
  ⟨_, d.costs v t s u k w⟩

theorem Limit.uniform_cost [Fast] {σ : Hy (Take θ)} (l : τ.Limit σ)
    (d : τ.Deck r f) {g : Hy (Frame (State θ) n)}
    (dg : Ev (σ.Deck r g)) {L H : ℝ} (t : Ev (Stringing θ g L H)) :
    ∃ M : ℝ, Ev (σ.DeckCost r g θ.roof M) := by
  obtain ⟨S, s⟩ := (l.split d.rate d.gap (const_tends r)).bound
  obtain ⟨U, u⟩ := l.priced.upgrade d.rate
  obtain ⟨D, k⟩ := l.priced.desk_plain (wide_lt l.ready.pos)
    l.priced.spread l.ready.mid zero_lt_one
  obtain ⟨W, w⟩ := shiftBill (r * τ.P)
  refine ⟨cash L H S U D W, ?_⟩
  filter_upwards [dg, t, s, u, k, l.priced.period] with _ dg t s u k e
  rw [← e] at k w
  exact dg.costs dg.ready t s u k w

/-! ## Frame continuation

Project basis vectors and keep coordinates on this projected basis.
An equivalent property (`heel`) is that the getter takes the old
frame vectors to the corresponding coordinates.
-/

structure Tuning (σ : Take θ) (r : ℝ) (f g : Frame (State θ) n) : Prop where
  deck : σ.Deck r g
  heel (a : V n) : g.get (f.emb a) = a

theorem Deck.read (d : τ.Deck r f) (a : V n) : (stGauge θ θ.readLevel).mem (f.emb a) :=
  (d.ready.ancient d.rate).higher (d.emb a)

omit [Cold] [Dichotomy] [StateAPI] in
theorem Deck.rank (d : τ.Deck r f) :
    Module.finrank ℝ (τ.Un r) = Module.finrank ℝ (V n) := by
  rw [Un, ← d.frames.range_emb]
  exact LinearMap.finrank_range_of_inj d.inj

omit [Cold] [Dichotomy] [StateAPI] in
theorem Deck.tune_choice (d : τ.Deck r f)
    {ρ : Take θ} {S} (s : ρ.Cut r S)
    (hr : Module.finrank ℝ (ρ.Un r) = Module.finrank ℝ (τ.Un r))
    (hi : Function.Injective ((ρ.proj r).comp f.emb)) :
    ρ.Frames r (τ.tuneFrame r f ρ) ∧ (τ.tuneFrame r f ρ).emb = (ρ.proj r).comp f.emb := by
  classical
  by_cases he : ρ = τ
  · subst ρ
    rw [tuneFrame_self]
    exact ⟨d.frames, LinearMap.ext fun a => (s.projects.fixes (d.emb a)).symm⟩
  let := s.fd
  have h := s.frame_of _ hi (Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨a, rfl⟩; exact s.projects.mem _)
    ((LinearMap.finrank_range_of_inj hi).trans (hr.trans d.rank).symm))
  simp only [tuneFrame, ite_eq_right he]
  exact Classical.epsilon_spec h

section
variable {σ : Hy (Take θ)}

theorem Limit.tune (l : τ.Limit σ) (d : τ.Deck r f) :
    Ev (σ.Tuning r f (τ.tuneFrame r f σ)) ∧
    ∃ L H : ℝ, Ev (Stringing θ (τ.tuneFrame r f σ) L H) := by
  have z := l.split d.rate d.gap (const_tends r)
  obtain ⟨S, s⟩ := z.bound
  obtain ⟨_, t⟩ := d.ready.split d.rate d.gap
  obtain ⟨K, k⟩ := st_valid.finite_upper f.emb d.read
  let B : Hy (V n →ₗ[ℝ] State θ) := (σ.proj r).comp f.emb
  obtain ⟨L, e⟩ := st_valid.finite_stability st_sep d.inj (B := B)
    (fun a => (t.projects.fixes (d.emb a)) ▸ z.proj_near (d.read a))
  have g : Ev (σ.Tuning r f (τ.tuneFrame r f σ) ∧
      Stringing θ (τ.tuneFrame r f σ) L (S * K)) := by
    filter_upwards [l.priced.venue, s, z.rank, e] with _ v s h e
    obtain ⟨b, eq⟩ := d.tune_choice s h (e.injective st_valid)
    have dg : σ.Deck r (τ.tuneFrame r f σ) := ⟨v, d.rate, s.gap, b⟩
    refine ⟨⟨dg, fun a => dg.inj ?_⟩, ?_, ?_⟩
    · rw [← dg.proj (d.read a), eq]; rfl
    · rw [eq]; exact e
    · rw [eq]
      exact ⟨mul_nonneg s.nonneg k.1, fun _ _ ha => by
        rw [mul_assoc]; exact s.proj_bound.2 (k.2 ha)⟩
  exact ⟨(ev_and.mp g).1, _, _, (ev_and.mp g).2⟩

structure TuneRel (r : ℝ) (f : Frame (State θ) n) (σ : Hy (Take θ))
    (g : Hy (Frame (State θ) n)) : Prop where
  tune : Ev (σ.Tuning r f g)
  lower : ∃ L : ℝ, Ev (Gauge.Lower (stGauge θ θ.floor) g.emb L)
  cost : ∃ M : ℝ, Ev (σ.DeckCost r g θ.roof M)

theorem Limit.tune_pair [Fast] (l : τ.Limit σ)
    {s : ℝ} (le : r ≤ s) (d : τ.Deck r f) (e : τ.Deck s f) :
    TuneRel r f σ (τ.tuneFrame s f σ) := by
  obtain ⟨t, L, _, k⟩ := l.tune e
  have z := l.split d.rate d.gap (const_tends r)
  obtain ⟨_, a⟩ := z.bound
  have g : Ev (σ.Tuning r f (τ.tuneFrame s f σ)) := by
    filter_upwards [t, z.rank, a] with _ t h a
    have le' := mul_le_mul_of_nonneg_right le t.deck.ready.pos.le
    let := a.fd
    exact ⟨t.deck.lower d.rate le a.gap (Submodule.eq_of_le_of_finrank_eq
      (past_anti st_valid le') (t.deck.rank.trans (h.trans d.rank).symm)).symm, t.heel⟩
  exact ⟨g, ⟨L, k.mono fun k => k.lo⟩, l.uniform_cost d (g.mono fun t => t.deck) k⟩

end

/-! ## Deck variations

Embedding and slice estimates are another use of the impulse.
Getter estimates solve an implicit equation in the coordinates
by the same missing corner method.
-/

theorem Deck.impulse_eq (d : τ.Deck r f) {x : State θ}
    (hx : (stGauge θ θ.readLevel).mem x) {i : ℤ} (hi : i ≤ 0) :
    τ.slices (τ.slow r f (f.get x)) i = (impulse x - solveG τ r (impulse x)) i := by
  obtain ⟨_, s⟩ := d.ready.split d.rate d.gap
  have e := d.extends_slow (f.get x)
  exact s.impulse_past_eq st_valid st_valid
    (mem_st_down hx (by unfold Turf.floor; upar at d.ready.valid.tower))
    hx e.remembers (d.ready.homogeneous e.flows e.drive)
    ((slices_zero ..).trans (e.slice.trans (d.proj hx).symm)) hi

variable {B : Hy Box} {b : Budget} {w : Hy ℝ} {k : ℕ}

section
omit [Tracks] [StateAPI] [Cold] [Dichotomy]

theorem lower_box {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [AddCommGroup F] [Module ℝ F] {p : Gauge F} (hp : p.Valid)
    (hd : Ev (B.dim ≤ k)) (A : HC (E →ₗ[ℝ] F))
    (hl : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) →
      ∃ L : ℝ, Ev (Gauge.Lower p (vertex s A) L))
    (ha : ∀ {y : HC E}, y ≲g[b, Gauge.ofNorm.box B] w → A y ≲g[b, p.box B] w)
    {x : HC E} (hx : A x ≲g[b, p.box B] w) :
    x ≲g[b, Gauge.ofNorm.box B] w := by
  have g (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ B.axes))
      {z : Hy E} {u : Hy ℝ} (hz : vertex s A z ≲g[b, p] u) :
      z ≲g[b, Gauge.ofNorm] u :=
    let ⟨L, e⟩ := hl s hs
    let ⟨_, h, c⟩ := hz
    ⟨_, filter_all _ => (¡e).bound ¡h, (Budget.Bound.const L).mul_left c⟩
  have h : Ev (∅ ⊆ B.axes) := .of_forall (by intro; exact Finset.empty_subset _)
  refine implicit_box hd (fun _ => Gauge.ofNorm) (fun _ => p) (fun _ => Gauge.ofNorm_valid)
    (fun _ => hp) (fun z => A z - A x) (.of_forall (fun _ => sub_self _))
    (g ∅ h (hx.vertex h)) (fun _ _ _ hy => (hp.evValid.box B).sub (ha hy) hx) ?_
  intro _ _ s hs z u _ hz
  exact g s hs (hz.congr (.of_forall (by intro; exact (map_sub ..).symm)))

variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
variable {x y : HC (ℤ → E)}

theorem back_box (hx : x ≲g[b, (full p r).box B] w)
    (h : Ev (B.At (∀ i, i ≤ 0 → y i = x i))) :
    y ≲g[b, (past p r).box B] w :=
  hx.map (h.mono fun h _ e =>
    let k := box_window.mp e
    box_window.mpr ⟨k.1, fun i hi =>
      Gauge.box_congr (full_at k i) (fun _ hs => (h hs i hi).symm)⟩)

theorem back_at (hx : x ≲g[b, (past p r).box B] w)
    {i : ℤ} (hi : i ≤ 0) :
    x i ≲g[b, p.box B] w :=
  let ⟨_, e, c⟩ := hx
  ⟨_, e.mono fun e => (box_window.mp e).2 i hi, c.mul_right (.const _)⟩

end

omit [Cold] [Dichotomy] in
theorem box_st_down {i j : ℝ} {x : HC (State θ)}
    (hx : x ≲g[b, (stGauge θ j).box B] w) (le : i ≤ j) :
    x ≲g[b, (stGauge θ i).box B] w :=
  hx.map (.of_forall fun _ h f hf => st_down (h f hf) le)

structure Stem (τ : Take θ) (r : ℝ) (f : Frame (State θ) n)
    (k : ℕ) (b : Budget) (B : Hy Box) (σ : HC (Take θ))
    (g : HC (Frame (State θ) n)) : Prop where
  le : k ≤ 10
  deck : τ.Deck r f
  cube : τ.Reed 1 k b B σ
  rel (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ B.axes)) : TuneRel r f (vertex s σ) (vertex s g)

namespace Stem

variable {σ : HC (Take θ)} {g : HC (Frame (State θ) n)}
variable (t : τ.Stem r f k b B σ g)
include t

omit [StateAPI] [Cold] [Dichotomy] in
theorem tuning : Ev (B.At (σ.Tuning r f g)) :=
  ev_at.mpr fun _ hs => (t.rel _ hs).tune

/-- The impulse identifies the projected past also in a moving cube. -/
theorem pulse [Fast] {j : ℕ} (lo : θ.S + 60 + 11 * k ≤ j) (hi : j ≤ θ.roof)
    {x : HC (State θ)} (hx : x ≲g[b, (stGauge θ j).box B] w) :
    σ.slices (σ.slow r g (g.get x))
      ≲g[b, (past (stGauge θ (j - 1 - 11 * k)) (r * τ.P)).box B] w := by
  have a : impulse x ≲g[b, (swell θ j τ.P r).box B] w :=
    hx.map (.of_forall fun _ h => Gauge.box_map h impulse (fun _ => full_impulse st_valid))
  have y := t.cube.recovered t.deck.rate t.deck.gap lo hi a
  refine back_box ((swell_valid.evValid.box B).sub (box_window_down a
    (by upar at t.deck.ready.valid.tower)) y) ?_
  obtain ⟨_, e, -⟩ := hx
  filter_upwards [t.tuning, e] with _ h e _ hs i hi
  exact (h hs).deck.impulse_eq
    ⟨_, st_down (Gauge.box_at e hs) (by upar at t.deck.ready.valid.tower [lo])⟩ hi

variable {a : HC (V n)}

theorem emb_zero {j : ℝ}
    (h : σ.slices (σ.slow r g a) ≲g[b, (past (stGauge θ j) (r * τ.P)).box B] w) :
    g.emb a ≲g[b, (stGauge θ j).box B] w :=
  (back_at h le_rfl).box_congr (t.tuning.mono fun g _ hs =>
    (slices_zero ..).trans ((g hs).deck.extends_slow _).slice)

variable [Fast]

theorem slices (ha : a ≲g[b, Gauge.ofNorm.box B] w) :
    σ.slices (σ.slow r g a)
      ≲g[b, (past (stGauge θ (θ.roof - 300)) (r * τ.P)).box B] w := by
  let j := θ.roof - 1
  have e : (j : ℝ) = θ.roof - 1 := by
    rw [Nat.cast_sub (by upar at t.deck.ready.valid.tower), Nat.cast_one]
  have x : f.emb a ≲g[b, (stGauge θ j).box B] w := by
    obtain ⟨M, c⟩ := t.deck.fixed t.deck.ready
    obtain ⟨_, h, u⟩ := ha
    exact ⟨_, h.mono (fun h => Gauge.box_map h f.emb fun _ ha => st_down (c.emb.2 ha)
      (by rw [e]; linarith only)), (Budget.Bound.const M).mul_left u⟩
  have y := t.pulse (by upar at t.deck.ready.valid.tower [t.le])
    (Nat.sub_le ..) x
  exact (box_window_down y (by rw [e]; upar at t.deck.ready.valid.tower [t.le])).box_congr
    (t.tuning.mono fun h _ hs => congrArg σ.slices (congrArg _ ((h hs).heel _)))

theorem emb (ha : a ≲g[b, Gauge.ofNorm.box B] w) :
    g.emb a ≲g[b, (stGauge θ (θ.roof - 300)).box B] w :=
  t.emb_zero (t.slices ha)

theorem body (ha : a ≲g[b, Gauge.ofNorm.box B] w) :
    (σ.slow r g a).body ≲g[b, (Body.pastSound θ τ.P r).box B] w :=
  t.cube.body (isLowerSet_Iic _) (t.tuning.mono fun h _ hs =>
    let e := (h hs).deck.extends_slow a
    ⟨e.flows, e.spool⟩)
    ((loud_valid.evValid.box B).zero.box_congr (t.tuning.mono fun h _ hs =>
      ((h hs).deck.extends_slow a).drive.symm))
    (box_window_down (t.slices ha) (by upar at t.deck.ready.valid.tower))

theorem lower {j : ℝ} (le : θ.floor ≤ j)
    (ha : g.emb a ≲g[b, (stGauge θ j).box B] w) :
    a ≲g[b, Gauge.ofNorm.box B] w :=
  lower_box st_valid t.cube.dim g.emb (fun _ hs => (t.rel _ hs).lower)
    (fun hy => box_st_down (t.emb hy) (by unfold Turf.floor; upar at t.deck.ready.valid.tower))
    (box_st_down ha le)

theorem get {i : ℝ} (le : θ.S + 60 + 11 * (k : ℝ) ≤ i)
    {x : HC (State θ)} (hx : x ≲g[b, (stGauge θ i).box B] w) :
    g.get x ≲g[b, Gauge.ofNorm.box B] w :=
  t.lower (by unfold Turf.floor; push_cast; upar at t.deck.ready.valid.tower)
    (t.emb_zero (t.pulse le_rfl (by upar at t.deck.ready.valid.tower [t.le])
      (box_st_down hx (by push_cast; exact le))))

theorem act (ha : a ≲g[b, Gauge.ofNorm.box B] w) :
    g.action a ≲g[b, Gauge.ofNorm.box B] w :=
  t.lower (by unfold Turf.floor; push_cast; upar at t.deck.ready.valid.tower)
    ((t.cube.apply_A (j := θ.S + 200) (by omega) (by upar at t.deck.ready.valid.tower)
      (box_st_down (t.emb ha) (by push_cast; upar at t.deck.ready.valid.tower))).box_congr
      (t.tuning.mono fun h _ hs => ((h hs).deck.frames.action _).symm))

theorem action (ha : a ≲g[b, Gauge.ofNorm.box B] w) (i : ℤ) :
    (g.action ^ i) a ≲g[b, Gauge.ofNorm.box B] w := by
  obtain hi|hi := le_total i 0
  · exact t.lower (by unfold Turf.floor; upar at t.deck.ready.valid.tower)
      ((back_at (t.slices ha) hi).box_congr
        (t.tuning.mono fun h _ hs => (h hs).deck.slow_slice ..))
  · induction i, hi using Int.leInduction with
    | base => simp only [zpow_zero]; exact ha
    | succ i _ ih =>
      simp only [add_comm i, zpow_add, zpow_one]
      exact t.act ih

theorem box : DeckBox τ.P r b B σ g :=
  ⟨fun hx => t.get (by upar at t.deck.ready.valid.tower [t.le]) hx,
   fun ha => ⟨t.emb ha, t.slices ha, t.body ha⟩, fun ha => t.action ha⟩

end Stem

variable [Fast]

theorem Reed.stem {σ : HC (Take θ)} (o : τ.Reed 1 k b B σ) (hk : k ≤ 10)
    {s} (le : r ≤ s) (d : τ.Deck r f) (e : τ.Deck s f) :
    τ.Stem r f k b B σ (τ.tuneFrame s f σ) :=
  ⟨hk, d, o, fun _ h => (o.limit _ h).tune_pair le d e⟩

/-! ## Near estimates by specializing to infinitesimal edges -/

variable {σ : Hy (Take θ)}

theorem Limit.tune_near (l : τ.Limit σ)
    {s} (le : r ≤ s) (d : τ.Deck r f) (e : τ.Deck s f) :
    τ.NearDeck r f σ (τ.tuneFrame s f σ) := by
  obtain ⟨B, u, o⟩ := l.reed zero_lt_one
  let ρ : HC (Take θ) := daisy τ σ
  let g : HC (Frame (State θ) n) := τ.tuneFrame s f ρ
  have t := o.stem (by decide) le d e
  have v := l.tune_pair le d e
  have hi : θ.high ≤ θ.roof - (300 : ℝ) := by unfold Turf.high; upar at l.ready.valid.tower
  suffices τ.NearDeck r (τ.tuneFrame s f τ) σ (τ.tuneFrame s f σ) by
    simpa only [tuneFrame_self]
  exact ⟨v.tune.mono (fun h => h.deck), v.cost,
    edge_op Gauge.ofNorm_valid st_valid u g.emb
      (fun _ _ ha => box_st_down (t.emb ha) hi),
    edge_op st_valid Gauge.ofNorm_valid u g.get
      (fun _ _ hx => t.get (by unfold Turf.high; push_cast; linarith only) hx),
    edge_op Gauge.ofNorm_valid (past_valid st_valid _) u (fun a => ρ.slices (ρ.slow r g a))
      (fun _ _ ha => box_window_down (t.slices ha) hi),
    edge_op Gauge.ofNorm_valid tone_valid u (fun a => (ρ.slow r g a).body)
      (fun _ _ ha => t.body ha),
    fun i => edge_op Gauge.ofNorm_valid Gauge.ofNorm_valid u (fun a => (g.action ^ i) a)
      (fun _ _ ha => t.action ha i)⟩

public theorem mkTransport : TransportAPI where
  cost d _ v := d.fixed v
  nearDeck l _ _ _ le d e := l.tune_near le d e
  deckBox l _ _ _ le d e := ((l.reed zero_lt_one).stem le_rfl le d e).box

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Take.mkMotion Stabilization.Branching.Stab.Take.mkTransport

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
