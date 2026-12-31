module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiResidue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Victory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Gold
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserHousing
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.BoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.RankOcclusion
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Correction.Correction
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.FillVelocity
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Turn
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopPlans
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Finishing the corrected shrinking arc

This file does the coupling to obtain the corrected arc in `FixM` and its
gold certificate (Hm–Ho). After setting up the full solver hypotheses
(`setlist`) we call the nonlinear correction, then restore the nil
columns by the solver and upgrade them by WP. For spectral exclusion we use the
pin on a fixed outer contour and continue rank along the whole disk
(intersected with power in the unit interval); see `Tunnel`. No detuning or allocator
derivatives of the spectral tests are needed. Nor do we need derivatives
in the twist for this part; derivatives come up later in the centering argument.

## Using the detuning rack in the seam problem

Starting with the tuned canonical pre-correction arc, we line up its
columns to obtain detuning rank. This yields `Audition`: normalized
detuning columns to be used in solving the augmented seam problem.
Similarly we qualify the twisted variations for transfer.

See Hm3–Hm4. Here it is important that the detuning derivative on columns
is for the *whole* field, including the part generated around the tip; the
actual readings can only be made on these whole fields. They can be taken
at the old or new take when transferring rank.
-/

set_option autoImplicit false

public section
noncomputable section
open scoped SmoothBranching.Ultra.UPar
section
namespace Stab.Laser
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Branching.Ultra SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast FastGround Topology

variable {θ : Turf}

local notation "pp" => pulse.poly

theorem Band.wrap {R : ℝ} {c : Band θ} (pos : 0 < R)
    (box : Function.support c.page ⊆ Page.box R) : c.tape.Wrap :=
  ⟨R, pos, Page.In.long (box.trans inter_subset_left) _⟩

section
variable [Tracks] [StateAPI] {s : Hy (Take θ)} {R : ℝ}

theorem SpurR.smul {c : Hy (Band θ)} (h : SpurR s R c) {a : Hy ℝ} (ha : a ≲[pp] 1) :
    SpurR s R (a • c) where
  box := h.box.mono fun h => by
    rw [map_smul]
    refine fun x hx => h fun e => hx ?_
    change a • (c.page x) = 0
    rw [e, smul_zero]
  page n := by simpa only [map_smul, mul_one] using
    (Page.gauge_valid n).evValid.smul ha (h.page n)
  source := by simpa only [map_smul, mul_one] using drum_valid.evValid.smul ha h.source
  plays := h.plays.mono fun g => by rw [map_smul]; exact g.smul _
  shift := h.shift.mono fun g => by rw [map_smul, map_smul, g]
  slice := by simpa only [map_smul, mul_one] using st_valid.evValid.smul ha h.slice

namespace Band

variable [Cusp.Engine] [Cusp.EmitAPI] [Ground.RegAPI] [LawAPI]

theorem Follow.spurR {c : Hy (Band θ)}
    (h : Follow s R (θ.S + 7000 * θ.B) c c.repeats (sp ⁻¹' Ha.ki))
    (pos : 0 < R) (basic : Ev s.Basic)
    (time : Ev (Time s.P c))
    (fits : Ev (Ha.shopI.FitsOn univ c.u)) :
    SpurR s R c := by
  have v : θ.Valid := ev_const.mp (basic.mono fun h => h.valid)
  obtain ⟨g, bd⟩ := h.plays basic fits
    (h.box.mono fun b => (Take.admit_loop (τ := s) (j := 0) (wrap pos b)).spool)
  exact ⟨h.box, h.page, h.drum v, g, time.mono fun h => h.shift_song, bd⟩

theorem spur {c : Hy (Cx (Band θ))} {z : Hy ℂ}
    (h : ∀ w : ℂ,
      Follow s R (θ.S + 7000 * θ.B) (c w) (whirl z c w) (sp ⁻¹' Ha.ki))
    (pos : 0 < R) (basic : Ev s.Basic) (hz : Ev (‖z‖ = 1))
    (twist : Ev (Twist s.P z c))
    (fits : ∀ w : ℂ, Ev (Ha.shopI.FitsOn univ (c w).u)) :
    Spur s R z c := by
  have v : θ.Valid := ev_const.mp (basic.mono fun h => h.valid)
  have box : Ev (∀ w, Function.support (c w).page ⊆ Page.box R) := by
    filter_upwards [(h 1).box, (h (-Complex.I)).box] with _ r i w x hx
    by_contra out
    apply hx
    rw [← c.pair_self, Cx.pair_apply, map_sub, map_smul, map_smul]
    have er : c.re.page x = 0 := not_ne_iff.mp fun e => out (r e)
    have ei : c.im.page x = 0 := not_ne_iff.mp fun e => out (i e)
    change w.re • (c.re.page x) - w.im • (c.im.page x) = 0
    rw [er, ei, smul_zero, smul_zero, sub_self]
  have spool (w : ℂ) : Ev (s.Spool (whirl z c w)) := by
    filter_upwards [box, hz] with _ b hz
    exact (Take.admit_wind (τ := s) (r := 0) (z := z) (p := Cx.map tape c) (j := 0)
      (fun w => wrap pos (b w)) (by simpa) (by simpa using! θ.gain_nonneg) w).spool
  have g (w : ℂ) := (h w).plays basic (fits w) (spool w)
  refine ⟨⟨box, fun n => (Page.gauge_valid n).evValid.cx_iff.mpr
      ⟨(h _).page n, (h _).page n⟩⟩, drum_valid.evValid.cx_iff.mpr
      ⟨(h _).drum v, (h _).drum v⟩, ?_, ?_,
    st_valid.evValid.cx_iff.mpr ⟨(g 1).2, (g _).2⟩⟩
  · filter_upwards [(g 1).1, (g (-Complex.I)).1] with _ r i w
    rw [← (wind z c).pair_self, Cx.pair_apply]
    exact (r.smul _).sub (i.smul _)
  · filter_upwards [twist, hz] with _ t hz
    ext w : 1
    exact t.shift_wind (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)) w

end Band
end

theorem inverse_sigma : pulse.σ⁻¹ ≲[pp] 1 := by
  have h := pulse.σ_poly.2.mul (.refl (pulse.σ⁻¹))
  simp only [one_mul] at h
  exact h.trans (pulse.poly.of_bound ((Bound.refl _).congr (.of_forall rfl)
    (pulse.σ_pos.mono fun h => mul_inv_cancel₀ h.ne')))

namespace Piano

open Album.Base
open Optics.Booth
open Port.Control.Base (show0)

variable [Keys] [Port.Control.Base] [Optics.Booth] [Keys.Index] [Album.Base]
  {e : Cal.Env}

/-- A right inverse for the rack rows on the slow columns. -/
theorem key {target : (cmd e).rack.nodes → ℝ} (track : Album.Track e) :
    ∃ v, (show0 e).dtune (cmd e).rack (beam e v).band.u = target := by
  refine ⟨(0, target ∘ Keys.dkey e, 0, 0), ?_⟩
  funext i
  obtain ⟨j, rfl⟩ := (Keys.dkey e).surjective i
  exact track.d _ j

variable [Tracks] [StateAPI] [Cusp.Engine] [Ground.RegAPI] [Cusp.EmitAPI] [LawAPI] [Piano]

theorem audition
    (house : Round.House (show0 e).toTake (venue e + 4) (arc e) 5.4)
    (pos : 0 < venue e + 4) (track : Album.Track e)
    (l : MR.Licensed (cmd e).rack (show0 e).u)
    (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4))
    (basic : Ev (seat e p).Basic) (hear : Optics.Hearing e p)
    {t : Hy (Take e.θ)} (a : MR.Approach 100 (cmd e).rack.keep uf (fun _ => t.u) (show0 e).u) :
    Audition (seat e p) t (venue e + 4) (cmd e).rack := by
  have valid : e.θ.Valid := ev_const.mp (basic.mono fun h => h.valid)
  have big : 102 ≤ e.θ.S * 97 / 100 := by upar at valid.tower
  have L : 100 ≤ e.θ.L := by upar at valid.tower
  have persists : Ev (MR.Licensed (cmd e).rack t.u) := l.persists a
  have op := (l.diffD_op_iso a big).mono (Budget.base_le pp)
  refine {
    add := persists.mono fun h u v hu hv => by
      simpa using! h.linear (.of_iso hu (by omega)) (.of_iso hv (by omega)) 1 1
    smul := persists.mono fun h u hu c => by
      simpa using! h.linear (.of_iso hu (by omega)) (.of_iso hu (by omega)) c 0
    cost := fun _ h => by simpa using! gbound_ofNorm_iff.mp (op.apply_right h)
    tiny := fun _ h => by simpa using! gbound_ofNorm_iff.mp (op.apply_right h)
    spur := ?_
  }
  intro i
  obtain ⟨v, hv⟩ := key (target := Pi.single i 1) track
  have b : ‖v‖ ≲ 1 := .const _
  refine ⟨_, ((house.vel p hp v b).spurR pos basic (house.vel_time p hp v b)
    (house.vel_fits p hp v b)).smul inverse_sigma, ?_⟩
  rw [← hv]
  simp only [map_smul]
  have D := l.tendsto_diff a ((hear.velocity (v₀ := v) (v := v) tendsto_const_nhds).of_le L)
  intro ε hε
  simpa only [abs_norm, abs_one, mul_one, dist_eq_norm_sub] using!
    (Metric.tendsto_nhds.mp D ε hε).mono (fun _ h => h.le)

end Piano

namespace Footlights

open Port.Control.Base (show0)
open Album.Base
open Optics.Booth
open CutD

variable [Keys] [Port.Control.Base] [Album.Base] [Optics.Booth]
  [Piano] [CutD] [Tracks] [Cusp.Engine]
variable {e : Cal.Env}

abbrev home (e : Cal.Env) := (show0 e).toTake
abbrev rack (e : Cal.Env) := (cmd e).rack
abbrev width (e : Cal.Env) := venue e + 4

/-- Deliverables on the detuning slice, at a neighbor
(eventually: the corrected station). -/
structure Setlist (p : Hy (Cue e)) (s : Hy Props) (k : Hy Cord)
    (b : Hy (Band e.θ)) : Prop where
  fare : Band.Fare (home e) (rack e) (width e) s ((pre e).fn p) b
  matinee : Matinee (home e).P (width e) (((pre e).fn p).take (home e)) (b.take (home e))
  approach : MR.Approach 100 (rack e).keep uf (fun _ => b.u) (home e).u
  rank : Ev (∀ y, ∃ x g, Page.Built e.θ x ∧ (b.take (home e)).Loop x g ∧
    (b.take (home e)).dtune (rack e) g.u = y)
  loaded : Loaded (b.take (home e)) (rack e) k
  circle : Ev (b.take (home e)).Circle
  pin : Ev (∀ z : ℂ, (home e).Pinning (R e) p.1 z false → (b.take (home e)).Controls z (· = 0))
  nil (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    ∃ d : Hy (Cx (Band e.θ)), CueWind (b.take (home e)) (width e) z d ∧
      Cx.map Band.u d - Cx.map Band.u ((pre e).nil p z i)
        ≺₀g[pp, (Ground.Iso (e.θ.S * 97 / 100) univ).cx] 1

variable [Requested] [Keys.Index]
  [Dual.Victory] [StateAPI] [Ground.RegAPI] [Cusp.EmitAPI] [LawAPI]
  [Take.Loom] [SolverAPI]

/-- Coupling to the seam solver. The rank hypotheses come from the
dual victory and the detuning audition, analytic bounds from the loom
(after making compatible WP reports via `Fare`). All work here is at
the pair of points "tuned piano, neighbor"; we also use this with
trivial neighbor, even before correction. -/
theorem setlist
    (he : Requested.valid e)
    (house : Round.House (home e) (width e) (Piano.arc e) 5.4)
    (cut : CutD.Good e)
    (track : Album.Track e) (l : MR.Licensed (rack e) (home e).u)
    (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5))
    (hear : Optics.Hearing e ((tilt e).fn p))
    {k : Hy Cord} (chord : Chord e.θ (width e) k)
    {s : Hy Props}
    (f : Band.Fare (home e) (rack e) (width e) s ((pre e).fn p) ((pre e).fn p))
    {b : Hy (Band e.θ)} (w : Band.Swipe (home e) (rack e) (width e) ((pre e).fn p) b) :
    Setlist p s k b := by
  let x : Hy (Cue e) := (tilt e).fn p
  have hx := cut.map.lt p hp
  have hx' : Ev (‖x‖ < 5.4) := hx.mono fun h => h.trans (by norm_num)
  have duel {z : Hy ℂ} (hz : Ev (‖z‖ = 1)) :=
    Dual.Victory.duel (p := x) (pin := False) ⟨he, hx, f.tune, False.elim, fun _ => hz⟩
  have valid := f.live.valid
  have low : MR.Approach 100 (rack e).keep uf (fun _ => b.u) (home e).u :=
    (hear.approach.of_le (by upar at valid.tower)).change_iso
      (w.high.little_mono (Budget.base_le _)) (by upar at valid.tower)
  have a := Piano.audition house f.pos track l x hx' f.basic hear
    (t := b.take (home e)) low
  have d := duel (z := 1) (.of_forall (by simp))
  have g := f.transfer w
  have m : Matinee _ _ _ _ := ⟨f.pos, f.price, g.price, f.close w⟩
  have sol := SolverAPI.solved m chord
  refine ⟨g, m, low, sol.rank d a, sol.loaded d a,
    ev_forall.mpr (fun _ => ev_imp.mpr fun hz => sol.conquer hz (duel hz)), ?_, ?_⟩
  · refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have pin : Ev ((home e).Pinning (R e) x.1 z false) := by
      filter_upwards [cut.map.power, hz, hp] with _ power hz hp
      simpa only [x, power p (mem_ball_zero_iff.mpr hp)]
    have gamma : 0 < (home e).γ := ev_const.mp (f.price.venue.mono fun v => v.gamma)
    have warm : e.θ.frost < -100 * (home e).γ :=
      ev_const.mp (f.price.venue.mono fun v => v.warmup)
    have upper : ‖z‖ ≲ 1 := by
      refine ⟨|R e| + 1, by positivity, hz.mono fun h => ?_⟩
      simp only [abs_norm, abs_one, mul_one]
      exact h.2.2.1.2.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    exact sol.pin (D := -2 * (home e).γ) (by linarith) (hz.mono fun h => h.2.2.1.1)
      (Budget.of_bound _ upper)
      (Dual.Victory.duel (p := x) ⟨he, hx, f.tune, fun _ => pin, fun g => (g trivial).elim⟩)
  · intro z hz i
    apply sol.nil hz (duel hz)
    exact Band.spur (fun r => house.nil x hx' z hz i r (.const _)) f.pos f.basic hz
      (house.twist x hx' z hz i) (fun r => house.nil_fits x hx' z hz i r (.const _))

end Footlights
end Stab.Laser
end

/-! ## Transfer of the field asymptotics -/

section
namespace Ultra
open SmoothBranching SmoothBranching.Ultra
open Set Branching.Ground SmoothBranching.Ground

theorem GBound.iso_little_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {u : Hy (Ground F)} {k : ℕ}
    (hu : u ≲g[b, Iso (k+1) univ] 1) (hl : u ≺₀g[b, Iso 0 univ] 1) :
    u ≺₀g[b, Iso k univ] 1 := by
  induction k with
  | zero => exact hl
  | succ k ih =>
    obtain ⟨a, ha, hp, h⟩ := EvValid.out (.of_forall Iso_valid)
      (ih (hu.map (.of_forall (by intro _ _ h; exact Iso_of_le h (by omega)))))
    simp only [abs_one, mul_one] at h
    have tiny : a ≺[b] 1 := ha.resolve_left (ev_not.mp (hp.mono fun h => h.ne'))
    have g := GBound.iso_interp (m := k) (j := 1) (k := 2) (θ := 1/2)
      (.of_ball h) hu (by constructor <;> norm_num) (by norm_num)
    simp only [show (1:ℝ)-1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, abs_one,
      Real.sqrt_one, mul_one] at g
    refine g.trans_rel (.inr (fun bad => tiny ?_))
    have worse := bad.mul bad
    simp only [Real.mul_self_sqrt (abs_nonneg _), mul_one] at worse
    exact worse.trans (.of_abs_le (.of_forall (by intro; rw [abs_abs])))

end Ultra
end

section
namespace Stab.Laser
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast FastGround

local notation "pp" => pulse.poly

variable {θ : Turf} {τ : Take θ} {R : ℝ}

theorem Shadow.mk_high {b c : Hy (Band θ)} (v : θ.Valid)
    (poly : c.u ≲g[pp, Iso θ.sound univ] 1)
    (small : b.u - c.u ≺₀g[pp, Iso (θ.S - 100) univ] 1) : Shadow b c := by
  have le : θ.sound ≤ θ.S - 100 := by unfold Turf.sound; upar at v.tower
  have sm := small.iso_of_le le
  exact ⟨by simpa using Iso_evValid.add sm.bound poly, sm.iso_of_le (Nat.sub_le ..)⟩

theorem Shadow.mk_duo {b c : Hy (Band θ)} (v : θ.Valid)
    (poly : c.u ≲g[pp, Iso θ.sound univ] 1)
    (high : b.u ≲g[pp, Iso θ.sound univ] 1)
    (low : b.u - c.u ≺₀g[pp, Iso 0 univ] 1) : Shadow b c := by
  have le : θ.sound - 1000 + 1 ≤ θ.sound := by unfold Turf.sound; upar at v.tower
  exact ⟨high, ((Iso_evValid.sub high poly).iso_of_le le).iso_little_succ low⟩

section Slab

variable [Tracks] [StateAPI]

/-- Improved estimate for a twisted song from the loom Eulerian bound.
Unit twist, so the slab bound suffices on the whole cylinder. -/
theorem sharp_wind {M l : ℝ} {z : ℂ} {p : Cx Page} {v : Cx (Song θ)}
    (hz : ‖z‖ = 1) (hw : τ.Wind z p v) (hk : 0 ≤ τ.rates.κ)
    (venue : τ.Venue θ.roof) (m : τ.SharpEuler 0 (2*τ.P) 0 R M)
    (hp : (Page.ink (θ.S^4) R).cx p l)
    (hs : (stGauge θ (θ.S + 499)).cx (Cx.map (τ.slice 0) v) l) :
    (Iso θ.sound univ).cx (Cx.map Solving.mainLine v) (M*l) := by
  have big : θ.sound ≤ θ.S - 400 - 0 := by unfold Turf.sound; upar at venue.valid.tower
  have le : θ.mid ≤ θ.S + 499 := by unfold Turf.mid; upar at venue.valid.tower
  have pv := Page.ink_valid (θ.S^4) R
  have pos := pv.cx.nonneg hp
  refine Solving.song_global venue.pos hz hw.2.1
    (Iso_valid.cx_unit_iff.mpr fun w wn => ?_)
  have eq : (v w).drive = Drive.wind z p w := congrArg (fun x => x w) hw.1
  have rate : (v w).rates = 0 := congrArg Drive.rates eq
  have force : (v w).force = 0 := congrArg Drive.force eq
  refine Iso_of_le (m.bound (s := v w)
    (venue.restrict (hw.2.2 w).1 (subset_univ _) .univ .zero)
    (st_down (st_valid.cx_unit_iff.mp hs w wn) le) ?_
    (by rwa [rate, norm_zero])
    (by rw [force]; exact WS_valid.mono WS_valid.zero pos)
    (by rw [force]; exact Iso_valid.mono Iso_valid.zero pos)).1 big
  intro j
  have tape : (v w).tape j = p (w * z^j) := congrArg (fun x => x.tape j) eq
  rw [tape]
  refine pv.mono (pv.cx_unit_iff.mp hp _ (by simpa [hz])) ?_
  exact le_mul_of_one_le_right pos (Real.one_le_exp_iff.mpr (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) hk) (abs_nonneg _)))

end Slab

variable [Cusp.Engine] [ResidueAPI] [RegAPI]
  {r : Gear.Rack} {p : Hy Props} {b c : Hy (Band θ)}

theorem Band.Fare.bright (f : Band.Fare τ r R p c b)
    (on : Ev (b.take τ).On) : b.u ≲g[pp, Iso (θ.S - 100) univ] 1 := by
  have s := f.single
  have h := ResidueAPI.light s.stack (s.dim.mono fun h => h.trans (by decide))
    (f := 0) (on.mono fun h _ _ => h.eqn)
    (.of_forall (by intro _ _ _ _ _ _ _; rfl))
    (Iso_evValid.zero.const_box Iso_evValid _) s.rem
  exact (h.vertex (s := ∅) (.of_forall (by intro; exact Finset.empty_subset _))).map
    (.of_forall (by intro _ _ h; exact h.1))

variable [Tracks] [StateAPI] [Take.Loom]

theorem CueWind.high {z : Hy ℂ} {d : Hy (Cx (Band θ))}
    (h : CueWind (b.take τ) R z d) (hz : Ev (‖z‖ = 1))
    (f : Band.Fare τ r R p c b) (on : Ev (b.take τ).On) :
    Cx.map Band.u d ≲g[pp, (Iso θ.sound univ).cx] 1 := by
  obtain ⟨l, hl, bd⟩ := Solving.common (Page.ink_valid ..).evValid.cx
    st_valid.evValid.cx h.ink h.slice
  obtain ⟨M, bM, hM⟩ := Take.Loom.sharp f.single.stack (f.bright on)
    f.slots (Nat.zero_le _) (add_pos f.pos zero_lt_one)
    (mul_pos zero_lt_two f.live.pos) (.of_forall .zero)
  refine ⟨M*l, ?_, by simpa only [mul_one] using bM.mul bd⟩
  filter_upwards [hl, hM, hz, h.wind, f.price.venue] with _ hl m hz w v
  have eq : Cx.map Band.u d = Cx.map Solving.mainLine (Band.wind z d) := by
    ext : 1; rfl
  rw [eq]
  exact sharp_wind hz w f.live.reg.bright.valid.κ_pos.le v m hl.1 hl.2

theorem CueWind.shadow {z : Hy ℂ} {d a : Hy (Cx (Band θ))}
    (h : CueWind (b.take τ) R z d) (hz : Ev (‖z‖ = 1))
    (f : Band.Fare τ r R p c b) (on : Ev (b.take τ).On)
    (low : Cx.map Band.u d - Cx.map Band.u a ≺₀g[pp, (Iso (θ.S * 97 / 100) univ).cx] 1)
    {w : Hy ℂ} (hw : ‖w‖ ≲ 1)
    (poly : (a w).u ≲g[pp, Iso θ.sound univ] 1) :
    Shadow (d w) (a w) := by
  have hw' := Budget.of_bound pp hw
  have u := (h.high hz f on).cx_apply hw'
  have sm := (low.cx_apply hw').iso_of_le (Nat.zero_le _)
  simp only [mul_one] at u sm
  exact Shadow.mk_duo f.live.valid poly u sm

end Stab.Laser
end

/-! ## Stability on the full power slice -/

section
namespace Stab.Report
open SmoothBranching SmoothBranching.Stab
open Branching.Ultra SmoothBranching.Ultra

theorem allowance (b : Budget) (θ : Turf) :
    ∃ K : Hy ℝ, ∀ {p : Hy Props} {s : Hy (Take θ)}, Report b p s → Ev (CheckB p s K) := by
  obtain ⟨K, hp, hk⟩ := b.proper'
  refine ⟨K, ?_⟩
  intro p s f
  obtain ⟨C, hc, h⟩ := f.check
  have g : C ≺[b] K := fun bad => hk ((b.bound_one).mp (bad.trans hc))
  filter_upwards [hp, h, g.strict.lt] with _ pos c lt
  rw [abs_of_pos pos] at lt
  have le := (le_abs_self _).trans lt.le
  exact ⟨pos.le, c.len, c.ready, fun _ high => (c.decay _ high).mono le, c.tropical.mono le⟩
end Stab.Report
end

section
namespace Stab.Laser
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Filter Branching.Ultra SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast FastGround Topology

variable [Keys] [Tracks] [Cusp.Engine] {e : Cal.Env}

local notation "D" => Metric.ball 0 5

/-- Continuation hypotheses on a parameter disk, after correction. -/
structure Tunnel (τ : Take e.θ) (c : Cue e → Band e.θ) (R W : ℝ)
    (s : Props) (C : ℝ) : Prop where
  large : 1 < R
  beyond : 2 * Pole.sun τ.P < R
  width : 0 < W
  past : τ.Un (Real.log R / τ.P) = ⊥
  origin : (c 0).take τ = τ
  play (p) (hp : p ∈ D) : ((c p).take τ).On
  box (p) (hp : p ∈ D) : Page.In W (c p).tape
  check (p) (hp : p ∈ D) : CheckB s ((c p).take τ) C
  pin (p) (hp : p ∈ D) (z) (hz : τ.Pinning R p.1 z false) :
    ((c p).take τ).Controls z (· = 0)
  image (p) (hp : p ∈ D) : (Take.brightness e.θ).Tendsto
    (fun q => ((c q).take τ).image) (𝓝 p) (((c p).take τ).image)
  page (p) (hp : p ∈ D) :
    (Page.gauge (fret e.θ)).Tendsto (fun q => (c q).page) (𝓝 p) (c p).page

namespace Tunnel

variable {τ : Take e.θ} {c : Cue e → Band e.θ} {R W : ℝ} {s : Props} {C : ℝ}
    (f : Tunnel τ c R W s C)

include f

variable {p : Cue e}

theorem near (hp : p ∈ D) {q : Hy (Cue e)} (hq : Near (𝓝 p) q) :
    ((c p).take τ).Near ((c q).take τ) where
  period := .of_forall rfl
  damp := .of_forall rfl
  cut := .of_forall rfl
  setup := Ha.Setup.Approx.refl
  freq := by
    change τ.k⁻¹ - τ.k⁻¹ ≺₀ 1
    simpa only [sub_self] using (Little.zero (y := 1))
  rates := by
    change ‖τ.rates - τ.rates‖ ≺₀ 1
    simpa only [sub_self, norm_zero] using (Little.zero (y := 1))
  tape := by
    refine ⟨W, f.width, (Page.ink_valid ..).tendsto_uf_iff.mp ?_⟩
    intro ε he
    refine hq.tendsto.eventually (show ∀ᶠ x in 𝓝 p,
      Page.ink (Page.cost e.θ) W ((c x).tape - (c p).tape) ε from ?_)
    filter_upwards [Metric.isOpen_ball.eventually_mem hp, f.page p hp ε he] with q hq h
    refine ⟨(f.box q hq).sub (f.box p hp), ?_⟩
    change Weyl.size _ (Page.long _ _ - Page.long _ _) ≤ _
    rw [← map_sub]
    have v := (f.play p hp).valid
    have le : Page.cost e.θ + e.θ.μ ≤ fret e.θ := by
      unfold Page.cost fret; upar at v.tower
    exact (Weyl.size_Dv ..).trans ((Weyl.size_mono le _).trans h)
  image := (Take.brightness_valid _).tendsto_uf_iff.mp fun ε he =>
    hq.tendsto.eventually (f.image p hp ε he)

variable [Take.Loom]

theorem ready (hp : p ∈ D) : ((c p).take τ).Ready :=
  Take.Loom.ready (f.play p hp) ⟨_, f.check p hp⟩

theorem limit (hp : p ∈ D) {q : Hy (Cue e)} (hq : Near (𝓝 p) q) :
    ((c p).take τ).Limit ((c q).take τ) := by
  have m : Ev (q ∈ D) := hq.tendsto.eventually (Metric.isOpen_ball.eventually_mem hp)
  exact Take.Loom.limit (f.play p hp) ⟨_, f.check p hp⟩ (f.near hp hq)
    (m.mono fun h => (f.play _ h).toBasic)
    (m.mono fun h => f.check _ h)

omit f [Tracks] [Cusp.Engine] [Take.Loom] in
private theorem zero_disk : (0 : Cue e) ∈ D := by norm_num

theorem ready_base : τ.Ready := by simpa only [f.origin] using f.ready zero_disk

theorem outer :
    e.θ.frost < Real.log R / τ.P ∧
    Real.exp (Real.log R / τ.P * τ.P) = R ∧
    Real.exp (-τ.γ * τ.P) ≤ R ∧
    Real.exp (-2 * τ.γ * τ.P) ≤ Real.exp (-τ.γ * τ.P) := by
  have v := f.ready_base
  have g := v.gamma
  have neg : -τ.γ < 0 := neg_neg_of_pos g
  have pos : 0 < Real.log R / τ.P := div_pos (Real.log_pos f.large) v.pos
  exact ⟨v.frost_gamma.trans (neg.trans pos),
    by rw [div_mul_cancel₀ _ v.pos.ne', Real.exp_log (zero_lt_one.trans f.large)],
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg neg.le v.pos.le)).trans f.large.le,
    Real.exp_le_exp.mpr ((mul_le_mul_iff_left₀ v.pos).mpr (by linarith))⟩

variable [PinAPI]

theorem avoid (hp : p ∈ D) (pw : p.1.1 ∈ Icc (0:ℝ) 1)
    (z : ℂ) (hl : Real.exp (-τ.γ * τ.P) ≤ ‖z‖) (hu : ‖z‖ ≤ R)
    (alt : p.1.1 = 1 ∨ ‖z‖ = R)
    (far : e.n ≠ 0 → Pole.sun τ.P / 8 ≤ ‖z - Pole.sun τ.P‖) :
    Green.Avoid (stGauge e.θ e.θ.floor) ((c p).take τ).A z := by
  have v := f.ready hp
  refine (PinAPI.controls_zero v ((Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right v.frost_gamma v.pos)).trans_le hl)).mp ?_
  have hm : ‖p.1.2‖ ≤ 6 := (norm_snd_le _).trans
    ((norm_fst_le _).trans ((mem_ball_zero_iff.mp hp).le.trans (by norm_num)))
  exact f.pin p hp z ⟨pw, hm, ⟨f.outer.2.2.2.trans hl, hu⟩, alt, far⟩

variable [StateAPI] [Green.Cold] [Green.Dichotomy]

theorem separated (hp : p ∈ D) (pw : p.1.1 ∈ Icc (0:ℝ) 1) :
    ((c p).take τ).Separated (Real.log R / τ.P) := by
  apply ((f.ready hp).ancient f.outer.1).gap_iff.mpr
  intro z hz
  have eq : ‖z‖ = R := hz.symm.trans f.outer.2.1
  exact f.avoid hp pw z (by rw [eq]; exact f.outer.2.2.1) eq.le (.inr eq)
    (fun _ => Pole.Window.outer_far (f.beyond.le.trans eq.ge))

/-- Beyond the outer contour we don't need any dual argument. We already
know the base unstable rank there is zero; it cannot change on the
restricted disk since the dual argument on the very contour gave a
gap there and the seam-limit theory makes the rank locally constant. -/
theorem gone (hp : p ∈ D) (pw : p.1.1 ∈ Icc (0:ℝ) 1) :
    ((c p).take τ).Un (Real.log R / τ.P) = ⊥ := by
  let pow : Cue e →ₗ[ℝ] ℝ := (LinearMap.fst ..).comp (LinearMap.fst ..)
  let S : Set (Cue e) := D ∩ (pow ⁻¹' Icc 0 1)
  have cv : Convex ℝ S :=
    (convex_ball ..).inter ((convex_Icc _ _).linear_preimage _)
  let r := Real.log R / τ.P
  let rank := fun q => Module.finrank ℝ (((c q).take τ).Un r)
  have cont : ContinuousOn rank S := by
    intro q hq
    apply ContinuousAt.continuousWithinAt
    refine tendsto_const_nhds.congr' (eventually_iff_near.mpr fun x hx => ?_)
    have zz : r - r ≺₀ 1 := by simp only [sub_self]; exact Little.zero
    have eq := ((f.limit hq.1 hx).split f.outer.1 (f.separated hq.1 hq.2) zz).rank
    exact eq.mono fun e => e.symm
  have same : rank p = rank 0 := cv.isPreconnected.constant cont ⟨hp, pw⟩
    ⟨zero_disk, left_mem_Icc.mpr zero_le_one⟩
  let := ((f.ready hp).ancient f.outer.1).fd
  refine Submodule.finrank_eq_zero.mp (same.trans ?_)
  change Module.finrank ℝ (((c 0).take τ).Un (Real.log R / τ.P)) = 0
  rw [f.origin, f.past, finrank_bot]

theorem shade (hp : p ∈ D) (end_ : p.1.1 = 1) :
    ((c p).take τ).Shade e.n := by
  have pw : p.1.1 ∈ Icc (0:ℝ) 1 := by rw [end_]; exact right_mem_Icc.mpr zero_le_one
  have v := f.ready hp
  intro z hz far
  rcases le_total ‖z‖ R with hu | hu
  · exact f.avoid hp pw z hz hu (.inl end_) far
  · exact (v.ancient f.outer.1).zero_iff.mp (f.gone hp pw) z (f.outer.2.1.le.trans hu)

end Tunnel
end Stab.Laser
end

/-! ## Correction and reinstallation of the nil columns -/

section
namespace Stab.Laser
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Branching.Ultra SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast FastGround

local notation "pp" => pulse.poly

theorem Band.built {θ : Turf} {R : ℝ} {c : Band θ} (pos : 0 < R)
    (box : Function.support c.page ⊆ Page.box R) :
    Page.Built θ c.tape :=
  ⟨_, pos, _, box, rfl⟩

namespace Footlights

open Album.Base CutD

variable [Keys] [Port.Control.Base] [Album.Base] [Optics.Booth] [Piano] [CutD] [Tracks]
  [Cusp.Engine] {e : Cal.Env}

@[expose] def Parts (p : Hy (Cue e)) (b : Hy (Band e.θ)) (z : Hy ℂ) (i : OKey e)
    (d : Hy (Cx (Band e.θ))) : Prop :=
  CueWind (b.take (home e)) (width e) z d ∧
    Cx.map Band.u d - Cx.map Band.u ((pre e).nil p z i)
      ≺₀g[pp, (Ground.Iso (e.θ.S * 97 / 100) univ).cx] 1

/-- A certificate kept for the winning arc, including space to record
the nil transfer. Thus we can separately derive both kinds of quality:
approximation and exact PDEs (`FixM.API`); rank and stability (`FixM.Crown`). -/
structure Bill (k : Hy Cord) (s : Hy Props) (c : Arc e (Band e.θ)) : Prop where
  contest : Correction.Contest (home e) (rack e) (width e) k s (pre e)
  win : Correction.Win (home e) (rack e) (width e) (pre e) c
  point (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5)) : Setlist p s k (c.fn p)
  nil (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5)) (z : Hy ℂ)
      (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Parts p (c.fn p) z i (c.nil p z i)

/-- Set the nil columns on the winning arc, now that twisted
playback was obtained at the neighbor too. These columns can be chosen
externally; the ordinary arc and
derivatives are unchanged. -/
theorem restore {k : Hy Cord} {s : Hy Props} {c : Arc e (Band e.θ)}
    (t : Correction.Contest (home e) (rack e) (width e) k s (pre e))
    (w : Correction.Win (home e) (rack e) (width e) (pre e) c)
    (point : ∀ (p : Hy (Cue e)), Ev (‖p‖ < 5) → Setlist p s k (c.fn p)) :
    ∃ c : Arc e (Band e.θ), Bill k s c := by
  let : Nonempty (Hy (Cx (Band e.θ))) := ⟨0⟩
  let d : Arc e (Band e.θ) := { c with
    nil := fun p z i => @Classical.epsilon (Hy (Cx (Band e.θ))) _ (Parts p (c.fn p) z i) }
  refine ⟨d, t,?_, point, fun p hp z hz i => Classical.epsilon_spec ((point p hp).nil z hz i)⟩
  exact { w with }

variable {c : Arc e (Band e.θ)}
    (w : Correction.Win (home e) (rack e) (width e) (pre e) c)
    {p : Hy (Cue e)}

include w in
theorem swipe (pos : 0 < width e) (hp : Ev (‖p‖ < 5))
    (box : Ev (Function.support ((pre e).fn p).page ⊆ Page.box (width e))) :
    Band.Swipe (home e) (rack e) (width e) ((pre e).fn p) (c.fn p) := by
  obtain ⟨d, sm⟩ := w.difference p hp
  have g := (w.plays.and hp).mono fun h => h.1 p h.2
  refine ⟨⟨g.mono (fun h => h.1.toBasic), g.mono (fun h => h.2.2.1), w.like p hp⟩, d, ?_⟩
  apply sm.map
  filter_upwards [box, g] with _ b g
  intro m diff
  change Page.ink _ _ (Page.long _ _ - Page.long _ _) _
  rw [← map_sub]
  refine Solving.long_ball ⟨Page.In.sub (g.2.2.2.trans inter_subset_left) ?_, diff⟩
  exact Page.In.mono (b.trans inter_subset_left) pos (le_add_of_nonneg_right zero_le_one)

section Launch

variable [LawAPI] [Keys.Index] [Ray.Layout]

open Port.Control.Base (show0)
open Optics.Booth (cmd)

omit [Piano] [CutD] in
theorem columns (album : Album.Good e) (pos : 0 < venue e)
    (track : Album.Track e) (basic : (home e).Basic)
    (poised : (show0 e).Poised (cmd e)) (d : (rack e).nodes → ℝ) :
    ∃ v, Phi.Canon v ∧ Function.Periodic v (home e).P ∧
      (Ground.Iso (e.θ.pct 80) univ).mem v ∧ (home e).dtune (rack e) v = d := by
  obtain ⟨x, hx⟩ := Piano.key (target := d) track
  have voice := album.real x (.const _)
  have loop := ev_const.mp voice.loop
  have west := poised.loop (Band.built pos (ev_const.mp voice.melody.box)) loop
  refine ⟨_, ⟨west.per, (Take.Flows.tune loop.2.2.1 basic).fits⟩, Run.periodic_u loop,?_, hx⟩
  exact ⟨_, Ground.Iso_of_le west.smooth.choose_spec (by unfold Turf.pct; omega)⟩

end Launch

@[instance_reducible]
def make : FixM where
  arc e :=
    letI : Nonempty (Arc e (Band e.θ)) := ⟨pre e⟩
    Classical.epsilon fun c => ∃ (k : Hy Cord) (s : Hy Props), Bill k s c

class Certified [FixM] [Requested] : Prop where
  bill {e : Cal.Env} (he : Requested.valid e) :
    ∃ (k : Hy Cord) (s : Hy Props), Bill k s (FixM.arc e)

section

attribute [local instance] make

theorem makeCertified [Requested] [Keys.Index] [Next.West] [Ray.Layout]
    [Spot] [Album.Media] [Album.Disc] [Ray.Layout.Basic]
    [Cal.SiteCore] [Cal.SiteData] [Stage] [StoryAPI] [LatchAPI] [ActAPI]
    [Port.Control.RenderBaseAPI] [Optics.BoothAPI]
    [Piano.API] [Piano.PlayAPI] [Optics.SirenAPI] [Optics.PeriscopeAPI] [Solar.Day]
    [StateAPI] [Ground.RegAPI] [Cusp.EmitAPI] [LawAPI] [RetakeAPI] [Take.Loom]
    [CutD.API] [Dual.Victory] [SolverAPI] [ChordAPI] [Correction.API] :
    Certified where
  bill {e} he := by
    have venue_pos : 0 < venue e := (add_pos (Ray.Layout.Basic.cost_pos he) zero_lt_two).trans
      (Album.good he).roomy
    have pos : 0 < width e := Piano.pos he
    obtain ⟨k, chord⟩ := exists_chord e.θ _ pos
    obtain ⟨s, funds⟩ := Solar.Day.funds he
    have poised := (base_deck he).poised (Optics.BoothAPI.keyed he)
    have house := (Piano.good he).house
    have cut := CutD.good he
    have map : (tilt e).Good 5 5.4 :=
      (Tilt.Good.id (by norm_num)).comp cut.map
    have hp := house.pre map
    have f (x : Hy (Cue e)) (hx : Ev (‖x‖ < 5)) :=
      Piano.fare he _ (map.lt _ hx) (funds _ (map.lt _ hx)) (cut.tune x hx)
    have g (x : Hy (Cue e)) (hx : Ev (‖x‖ < 5)) (b : Hy (Band e.θ)) :=
      setlist (b := b) he house cut (Album.track he) poised.licensed x hx
        (Optics.SirenAPI.hearing he _ (map.lt _ hx)) chord (f x hx)
    have t : Correction.Contest (home e) (rack e) (width e) k s (pre e) := {
      base := (Spot.on he).toLive
      off := Spot.off he
      meters := poised.licensed
      columns := columns (Album.good he) venue_pos (Album.track he) (Spot.on he).toBasic poised
      pos := pos
      chord := chord
      house := hp
      point := by
        intro x hx
        have hx' := map.lt _ hx
        have a := f x hx
        have q := g x hx _ a.swipe
        exact ⟨Piano.playing he _ hx', cut.tune x hx, q.approach,
          Optics.PeriscopeAPI.aim he _ hx',
          (Optics.PeriscopeAPI.close he _ hx').frame 0
            (.of_forall (by intro; exact left_mem_Icc.mpr (Spot.on he).pos.le)),
          a.credit, q.loaded.powered a.price a.basic pos chord⟩
    }
    obtain ⟨c, w⟩ := Correction.API.correct t
    obtain ⟨c', b⟩ := restore t w fun x hx =>
      g x hx _ (swipe w pos hx (hp.chair x hx).box)
    exact Classical.epsilon_spec (show ∃ a : Arc e (Band e.θ),
      ∃ (k : Hy Cord) (s : Hy Props), Bill k s a from ⟨c', k, s, b⟩)

end

variable {k : Hy Cord} {s : Hy Props}

omit [Port.Control.Base] [Album.Base] [Optics.Booth] [Piano] [CutD] [Tracks] [Cusp.Engine] in
theorem widen (hp : Ev (‖p‖ < 4.5)) : Ev (‖p‖ < 5) :=
  hp.mono fun h => h.trans (by norm_num)

namespace Bill

variable (b : Bill k s c)
include b

theorem on (hp : Ev (‖p‖ < 5)) : Ev (((c.fn p).take (home e)).On) :=
  (b.win.plays.and hp).mono fun h => (h.1 p h.2).1

theorem step (hp : Ev (‖p‖ < 5)) :
    Band.Swipe (home e) (rack e) (width e) ((pre e).fn p) (c.fn p) :=
  swipe b.win b.contest.pos hp (b.contest.house.chair p hp).box

theorem fixed [StateAPI] [Ground.RegAPI] [Take.Loom] [ResidueAPI] :
    Fixed (home e) (pre e) c 4.5 := by
  have v := b.contest.base.valid
  have h := b.contest.house
  refine {
    u_jets := b.win.jets_u.mono fun j =>
      (j.mono (Metric.ball_subset_ball (by norm_num))).mono_gauge
        (fun g => Ground.Iso_of_le g (by unfold Turf.sound; upar at v.tower))
    on := fun _ hp => b.on (widen hp)
    loop := fun p hp => (b.win.loop.and (widen hp)).mono fun h a => (h.1 p h.2 a).1
    wind := fun p hp z hz i => (b.nil p (widen hp) z hz i).1.wind
    base := fun p hp => Shadow.mk_high v (h.chair p (widen hp)).u (b.step (widen hp)).high
    vel := fun p hp x hx => Shadow.mk_high v
      (h.vel p (widen hp) x hx).u (b.win.change_vel p (widen hp) x hx).1
    nil := ?_
  }
  intro p hp z hz i a ha
  have g := widen hp
  obtain ⟨win, low⟩ := b.nil p g z hz i
  exact win.shadow hz (b.point p g).fare (b.on g) low ha (h.nil p g z hz i a ha).u

end Bill

variable [FixM] [Requested]

theorem makeAPI [Certified] [CutD.API] [Next.West] [Piano.API] [Ray.Layout] [Album.Media]
    [StateAPI] [Ground.RegAPI] [Take.Loom] [ResidueAPI] : FixM.API where
  tilt he := (CutD.good he).map
  origin {e} he := by
    obtain ⟨_, _, b⟩ := Certified.bill he
    filter_upwards [b.win.exact_at, (Piano.good he).origin, (CutD.good he).map.origin]
      with _ g o t
    have u : (pre e).fn 0 = (zero e).band := (congrArg (Piano.arc e).fn t).trans o
    exact (g 0 (by norm_num) (u.symm ▸ (Album.good he).source)).trans u
  fixed he := by
    obtain ⟨_, _, b⟩ := Certified.bill he
    exact b.fixed

theorem makeCrown [Certified] [FixM.API] [CutD.API]
    [Ray.Layout] [Album.Media] [Optics.PeriscopeAPI]
    [StateAPI] [Ground.RegAPI] [Take.Loom]
    [PinAPI] [Green.Cold] [Green.Dichotomy] :
    FixM.Crown where
  gold {e} he := by
    obtain ⟨k, s, b⟩ := Certified.bill he
    have pos := add_pos b.contest.pos zero_lt_one
    have valid := b.contest.base.valid
    obtain ⟨C, allow⟩ := Report.allowance pp e.θ
    have hall : Ev (Tunnel (home e) (FixM.arc e).fn (R e) (width e + 1) s C) := by
      have check : Ev (∀ p, ‖p‖ < 5 → CheckB s (FixM.now e p) C) :=
        ev_forall.mpr fun p => ev_imp.mpr fun hp => allow (b.point p hp).fare.report
      have pin : Ev (∀ p, ‖p‖ < 5 → ∀ z, (home e).Pinning (R e) p.1 z false →
          (FixM.now e p).Controls z (· = 0)) :=
        ev_forall.mpr fun p => ev_imp.mpr fun hp => (b.point p hp).pin
      have a := Album.good he
      filter_upwards [FixM.origin he, b.win.plays, check, pin, b.win.continuous, b.win.jets_page]
        with _ o play check pin cont page
      exact {
        large := lt_of_le_of_lt (le_max_left ..) a.large
        beyond := a.sun
        width := pos
        past := a.past
        origin := by rw [o]; exact congrArg Run.toTake a.base
        play := fun p hp => (play p (mem_ball_zero_iff.mp hp)).1
        box := fun p hp => Page.In.long
          ((play p (mem_ball_zero_iff.mp hp)).2.2.2.trans inter_subset_left) _
        check := fun p hp => check p (mem_ball_zero_iff.mp hp)
        pin := fun p hp => pin p (mem_ball_zero_iff.mp hp)
        image := fun p hp => cont p (mem_ball_zero_iff.mp hp)
        page := page.cont
      }
    refine ⟨?_, ?_, ?_, fun p hp z hz i => (b.nil p (widen hp) z hz i).1.box.mono
      fun box w => Band.built pos (box w)⟩
    · intro p hp
      have h := b.point p (widen hp)
      filter_upwards [widen hp, hall, h.circle, h.rank, b.win.plays, b.win.jets_u]
        with _ hp path ci rk play j
      obtain ⟨on, _, tune, box⟩ := play p hp
      have mem := mem_ball_zero_iff.mpr hp
      exact ⟨on, j.mem p mem, Band.built pos box, tune, ci, rk, path.shade mem⟩
    · intro p hp t
      let a : Hy (Frame.Slot e.θ.a) := (((pre e).fn p).take (home e)).frame t
      have m := (CutD.good he).map.lt p (widen hp)
      have old : a - (home e).frame t ≲g[Budget.base, Gauge.ofNorm] pulse.σ :=
        gbound_ofNorm_iff.mpr (Budget.bound_base.mpr (Optics.PeriscopeAPI.slot he _
          (m.mono fun h => h.trans (by norm_num)) t))
      have step : (FixM.now e p).frame t - a ≲g[Budget.base, Gauge.ofNorm] pulse.σ :=
        (((b.step (widen hp)).slots.trans pulse.σ_poly.2).little_mono
          (Budget.base_le _)).bound.map (.of_forall (by
            intro _ _ h
            exact (norm_fst_le _).trans (Gauge.cube_apply h (mem_univ t))))
      simpa using! Budget.bound_base.mp (gbound_ofNorm_iff.mp
        (Gauge.ofNorm_valid.evValid.add step old))
    · intro p hp
      have g := widen hp
      have big : 101 ≤ e.θ.S - 100 := by upar at valid.tower
      have license : Ev (MR.Licensed (rack e) (FixM.now e p).u) :=
        b.contest.meters.persists (b.point p g).approach
      filter_upwards [g, b.win.plays, b.win.loop, b.win.jets_u, license] with _ hp play loop j l v
      have mem := mem_ball_zero_iff.mpr hp
      exact ⟨Band.built pos (loop p hp v).2.2, j.diffD_zero mem l big
        ((Metric.isOpen_ball.eventually_mem mem).mono fun q hq =>
          (play q (mem_ball_zero_iff.mp hq)).2.2.1) v⟩

end Footlights
end Stab.Laser
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Footlights.make
  Stabilization.Branching.Stab.Laser.Footlights.makeCertified
  Stabilization.Branching.Stab.Laser.Footlights.makeAPI
  Stabilization.Branching.Stab.Laser.Footlights.makeCrown

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
