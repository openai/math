module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Whole-line solution operators and moving frames

* Application of circle control to pure acceleration.
* Retarded, Green and (at stable takes) response operators, their
  characterizations, and relations among them.
* `MotionAPI`: uniform estimates for exponentially weighted response,
  including box and difference estimates. At a gap (`Venue.green`),
  or given stability (`Venue.response`).
* Use of classical smooth accelerations with the volume gauges.
* Slow modes; `Deck`, `slow`, `cue`, transport of frames. See also
  the section below on moving frames.
-/

set_option autoImplicit false
set_option genSizeOf false

public section

noncomputable section
open scoped SmoothBranching.Ultra.UPar

section
namespace Stab
open SmoothBranching SmoothBranching.Stab

open Set SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf}

/-! ## Consequences for acceleration forcing in the PDE -/

section

open Branching.EAlg SmoothBranching.EAlg

local notation "Field" => Ground (Ten ℝ)

theorem drum_of_iso [Ground.RegAPI] {j : ℝ} {n : ℕ}
    (hn : θ.S * 98 / 100 ≤ n + 1) (hj : j - 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T} {f : Field} {c}, f.Per T → Ground.Iso (n+1) T f c →
      DrumForce θ j T f (C * c) := by
  obtain ⟨C, _, ht⟩ := Ground.Iso_tri (E := Ten ℝ) n
  refine ⟨max C 1, zero_le_one.trans (le_max_right ..), fun h hf => ?_⟩
  have hc := Ground.Iso_valid.nonneg hf
  have hs := Ground.WS_of_le (Ground.Tri_ws_zero (ht hf h)) hj le_rfl
  exact ⟨Ground.WS_valid.mono hs (mul_le_mul_of_nonneg_right (le_max_left ..) hc),
    Ground.Iso_valid.mono (Ground.Iso_of_le hf hn)
      (le_mul_of_one_le_left hc (le_max_right ..))⟩

theorem drum_mem_of_iso [Ground.RegAPI] {j : ℝ} {T : Set ℝ} {f : Field} (h : f.Per T)
    {n : ℕ} (hn : θ.S * 98 / 100 ≤ n + 1) (hj : j - 1 ≤ n)
    (hf : (Ground.Iso (n+1) T).mem f) :
    (DrumForce θ j T).mem f :=
  let ⟨_, _, ht⟩ := drum_of_iso hn hj
  let ⟨_, hf⟩ := hf
  ⟨_, ht h hf⟩

namespace Take

variable [Tracks] [StateAPI] {τ : Take θ} {h : ℕ} {z : ℂ}

/-- Solve with pure acceleration, adding built-in tape so as to realize
a given unit twist. -/
theorem Circle.accel (hc : τ.Circle) (v : τ.Venue h) (hz : ‖z‖ = 1)
    {f : Cx Field} (ht : ∀ w t, f w (t + τ.P) = f (w * z) t)
    (hf : ∀ w, (DrumForce θ θ.high univ).mem (f w)) :
    ∃ p s, (∀ w, Page.Built θ (p w)) ∧
      τ.Echo z (Cx.map Drive.accel f + Drive.wind z p) s ∧
      (Body.volume θ univ).cx.mem (Cx.map Song.body s) := by
  let d := Cx.map Drive.accel f
  have htw : τ.Twists z d := Cx.ext fun w => by
    change Drive.shift τ.P 1 (Drive.accel (f w)) = Drive.accel (f (w * z))
    rw [Drive.shift_accel, Int.cast_one, one_mul, funext (ht w)]
  have hwide (w) : (τ.vol θ.high (wide τ.P) 1).mem (d w) :=
    let ⟨_, h⟩ := hf w
    ⟨_, volume_restrict (volume_accel h) (subset_univ _)⟩
  have hp := v.pitch hz
  obtain ⟨p, s, hb, he⟩ := hc.echo v hz htw (htw.admit hp.ne zero_lt_one hwide)
  obtain ⟨R, hR, _, hi⟩ := Page.wrap_cx (fun w => (hb w).wrap) (θ.S ^ 4)
  have hd (w) : (τ.vol θ.mid univ R).mem (d w) :=
    let ⟨_, h⟩ := hf w; ⟨_, volume_down (volume_accel h) θ.mid_le⟩
  have hd' : (τ.vol θ.mid univ R).cx.mem d :=
    vol_valid.cx_mem.mpr ⟨hd _, hd _⟩
  exact ⟨p, s, hb, he, he.volume v hz hR (vol_valid.cx.add_mem hd' ⟨_, hp.vol hi _⟩)⟩

variable [Ground.RegAPI] [Cusp.Engine] [LawAPI]

/-- Obtain solutions to the physical linear equation in the chamber for
arbitrary smooth acceleration and arbitrary unit multiplier. -/
theorem Circle.force (hc : τ.Circle) (v : τ.Venue h) (hb : τ.Basic) (hk : τ.k = 0)
    (hz : ‖z‖ = 1) {f : Cx Field} (ht : ∀ w t, f w (t + τ.P) = f (w * z) t)
    (hp : ∀ w, (f w).Per univ) (hf : ∀ w n, (Ground.Iso n univ).mem (f w)) :
    ∃ u : Cx Field, (∀ w t, u w (t + τ.P) = u (w * z) t) ∧
      ∀ w, (u w).Per univ ∧ Ha.shopI.FitsOn univ (u w) ∧
        (Ground.Iso (θ.S * 97 / 100) univ).mem (u w) ∧
        ∀ t, EqOn (τ.scene.dF τ.u (u w) t) (f w t) Ha.ki := by
  have hd (w) : (DrumForce θ θ.high univ).mem (f w) :=
    drum_mem_of_iso (hp w) (n := θ.S + 80) (by omega)
      (by unfold Turf.high; push_cast; linarith) (hf w _)
  obtain ⟨p, s, _, he, _, hv⟩ := hc.accel v hz ht hd
  refine ⟨Cx.map Body.u (Cx.map Song.body s), fun w t => ?_, fun w => ?_⟩
  · have g := congrArg (fun a => (a w).u t) he.2.1
    change (s w).u (t + ((1 : ℤ) : ℝ) * τ.P) = _ at g
    rw [Int.cast_one, one_mul] at g
    exact g
  · have h := (he.2.2 w).1.tune hb
    refine ⟨h.per, h.fits, ⟨_, (Gauge.cx_apply hv w).1⟩, fun t => ?_⟩
    have e : (s w).force = f w := by
      rw [Song.force, show (s w).drive = _ from congrArg (· w) he.1]
      simp
    have eq := h.eqn _ (mem_univ t)
    rw [e] at eq
    simpa [linF, dF, hk] using eq

end Take

end

/-! ## Global wave estimates for echoes -/

namespace Take

variable [Tracks] [Cusp.Engine] [LawAPI] {τ : Take θ} {h : ℕ} {z : ℂ}

theorem Flows.wave {s} (hs : τ.Flows s) (hb : τ.Basic) (hp : τ.Spool s.tape)
    {j : ℝ} (hm : ∃ C, ∀ t, stGauge θ j (τ.slice t s) C) :
    (Ground.Wave j univ).mem (τ.drem s) :=
  let ⟨_, hm⟩ := hm
  ⟨_, ((hs.tune hb).slices_iff hb hp .univ |>.mp (fun t _ => hm t)).1⟩

variable [StateAPI]

theorem Echo.wave {d s} (hs : τ.Echo z d s) (v : τ.Venue h)
    (hb : τ.Basic) (hz : ‖z‖ = 1)
    {R} (hR : 0 < R) (hd : (τ.vol θ.mid τ.slab R).cx.mem d) (w : ℂ) :
    (Ground.Wave θ.mid univ).mem (τ.drem (s w)) :=
  let ⟨_, l⟩ := v.desk (fb := true) v.pos .zero v.mid hR
  let ⟨_, hx⟩ := hs.mid
  let ⟨_, hd⟩ := hd
  (hs.2.2 w).1.wave hb (.of_ball hR (Gauge.cx_apply (hs.1.symm ▸ hd) w))
    ⟨_, l.slices v hR hs hz (vol_valid.cx.mono hd (le_max_left ..))
      (st_valid.cx.mono hx (le_max_right ..)) w⟩

theorem Wind.wave {p s} (hs : τ.Wind z p s) (v : τ.Venue h)
    (hb : τ.Basic) (hz : ‖z‖ = 1) (hp : ∀ w, Page.Wrap (p w)) (w : ℂ) :
    (Ground.Wave θ.mid univ).mem (τ.drem (s w)) :=
  let ⟨_, hR, _, hp⟩ := Page.wrap_cx hp (θ.S ^ 4)
  hs.echo.wave v hb hz hR ⟨_, (v.pitch hz).vol hp _⟩ w

theorem Loop.wave {p s} (hs : τ.Loop p s) (v : τ.Venue h)
    (hb : τ.Basic) (hp : Page.Wrap p) :
    (Ground.Wave θ.mid univ).mem (τ.drem s) := by
  simpa using hs.single.wave v hb norm_one (fun _ => by rw [Cx.single_apply]; exact hp.smul _) 1

end Take

/-! ## Muted intervals

Zero drive on a slab means globally no tape or change of rates, and zero
force on the slab. -/

namespace Drive
open SmoothBranching.Stab.Drive

@[expose] def Mute (d : Drive) (T : Set ℝ) : Prop :=
  d.tape = 0 ∧ d.rates = 0 ∧ EqOn d.force 0 T

@[expose] def Early (d : Drive) : Prop := ∃ t : ℝ, d.Mute (Iic t)

variable {d : Drive} {T U : Set ℝ}

theorem mute_accel {f : Ground (EAlg.Ten ℝ)} : (accel f).Mute T ↔ EqOn f 0 T :=
  ⟨fun h => h.2.2, fun h => ⟨rfl, rfl, h⟩⟩

theorem Mute.mono (h : d.Mute T) (hU : U ⊆ T) : d.Mute U :=
  ⟨h.1, h.2.1, h.2.2.mono hU⟩

theorem Mute.shift {P : ℝ} {n : ℤ} (h : d.Mute T) (hU : MapsTo (· + n * P) U T) :
    (Drive.shift P n d).Mute U :=
  ⟨by rw [tape_shift, h.1]; rfl, h.2.1, fun _ ht => h.2.2 (hU ht)⟩

theorem Mute.early {t} (h : d.Mute (Iic t)) : d.Early := ⟨_, h⟩

theorem Early.shift (h : d.Early) (P) (n : ℤ) : (Drive.shift P n d).Early :=
  let ⟨t, ht⟩ := h
  ⟨t - n * P, ht.shift (fun _ h => mem_Iic.mpr (le_sub_iff_add_le.mp (mem_Iic.mp h)))⟩

theorem Mute.volume {P j R g} (h : d.Mute T) : volume θ P j T R g d 0 :=
  ⟨⟨Ground.WS_congr Ground.WS_valid.zero h.2.2.symm,
      Ground.Iso_congr Ground.Iso_valid.zero h.2.2.symm⟩,
    h.1 ▸ (Cusp.tape_valid ..).zero, h.2.1 ▸ le_of_eq (norm_zero)⟩

end Drive

namespace Take

variable [Tracks] {τ : Take θ} {s : Song θ} {d : Drive}

/-- Zero state in the remote past. -/
@[expose] def Distant (τ : Take θ) (s : Song θ) : Prop :=
  ∃ k : ℤ, ∀ n : ℤ, n ≤ k → τ.slices s n = 0

variable [StateAPI] {h : ℕ} {j : ℝ}

theorem Venue.mute_kick (v : τ.Venue h) (hd : d.Mute τ.slab) : τ.kick d = 0 :=
  let ⟨C, _, b⟩ := v.kick_bound v.bottom zero_lt_one
  st_sep (j := θ.bottom) (mul_zero C ▸ b hd.volume)

/-- Remote zero fixes the retarded solution, by slab uniqueness alone. -/
theorem Venue.ret_eq (v : τ.Venue h) (hs : τ.Flows s) (he : τ.Distant s) :
    τ.ret s.drive = s := by
  let X : Submodule ℝ (Song θ) := {
    carrier := {s | τ.Flows s ∧ τ.Distant s}
    zero_mem' := ⟨Submodule.zero_mem _, 0, fun _ _ => by simp⟩
    add_mem' := fun ⟨g, k, x⟩ ⟨g', l, y⟩ =>
      ⟨(τ.flowSpace _ _).add_mem g g', min k l, fun n hn => by
        rw [map_add, Pi.add_apply, x n (le_min_iff.mp hn).1, y n (le_min_iff.mp hn).2, add_zero]⟩
    smul_mem' := fun a _ ⟨g, k, x⟩ =>
      ⟨(τ.flowSpace _ _).smul_mem a g, k, fun n hn => by simp [x n hn]⟩
  }
  refine Green.factorOn_apply X Song.drive LinearMap.id ?_ ⟨hs, he⟩
  rintro t ⟨g, k, x⟩ hd
  apply v.unique g (Submodule.zero_mem _) (by rw [hd, map_zero])
  rw [map_zero]
  have hp : τ.Spool t.tape := by simp [hd]; exact .zero
  funext n
  change τ.slices t n = 0
  obtain hn|hn := le_total n k
  · exact x _ hn
  · induction n, hn using Int.leInduction with
    | base => exact x _ le_rfl
    | succ _ _ ih => rw [v.recurrence g hp, hd, ih]; simp

theorem Venue.mute (v : τ.Venue h) (hs : τ.Flows s) (he : τ.Distant s)
    {t} (hu : s.drive.Mute (Iic t)) :
    τ.slice t s = 0 ∧ s.u t = 0 ∧ s.slots t = 0 := by
  obtain ⟨k, hk⟩ := he
  obtain ⟨n, hn⟩ := exists_int_lt (min (k : ℝ) (t / τ.P))
  have ha := lt_min_iff.mp hn
  have haz := (lt_div_iff₀ v.pos).mp ha.2
  obtain ⟨_, l⟩ := v.desk haz (v.start n) v.bottom zero_lt_one
  have hm := l.bound
    (v.restrict hs (subset_univ _) .univ (v.start n).stage)
    ((hu.mono Icc_subset_Iic_self).volume)
    (by rw [← slices_apply, hk n (Int.cast_le.mp ha.1.le)]; exact st_valid.zero)
  rw [mul_zero] at hm
  have ht := right_mem_Icc.mpr haz.le
  obtain ⟨e, f⟩ := Body.volume_zero hm.1
  exact ⟨st_sep (hm.2 _ ht), e ht, f ht⟩

omit [Tracks] [StateAPI] in
private theorem recurse {E : Type} [Zero E] (p : E → Prop) (f : ℤ → E → E)
    (hp : p 0) (hf : ∀ n x, p x → p (f n x)) {k : ℤ} (hk : ∀ n < k, f n 0 = 0) :
    ∃ x : ℤ → E, (∀ n, p (x n)) ∧ (∀ n, x (n+1) = f n (x n)) ∧ ∀ n ≤ k, x n = 0 := by
  let y : ℕ → E := Nat.rec 0 (fun m => f (k+m))
  let x (n : ℤ) := y (n-k).toNat
  have he (n) (hn : n ≤ k) : x n = 0 := by
    unfold x; rw [show (n-k).toNat = 0 by omega]; rfl
  have h (m) : p (y m) := by induction m with
    | zero => exact hp
    | succ m hm => exact hf _ _ hm
  refine ⟨x, fun n => h _, fun n => ?_, he⟩
  obtain hn|hn := lt_or_ge n k
  · rw [he _ (by omega), he n hn.le, hk n hn]
  · unfold x
    rw [show (n+1-k).toNat = (n-k).toNat+1 by omega]
    change f _ _ = _
    rw [show k + ((n-k).toNat : ℤ) = n by omega]

/-- Behavior of `ret`. -/
structure PlayedBack (τ : Take θ) (j : ℝ) (d : Drive) : Prop where
  flows : τ.Flows (τ.ret d)
  drive : (τ.ret d).drive = d
  distant : τ.Distant (τ.ret d)
  slices (n : ℤ) : (stGauge θ j).mem (τ.slices (τ.ret d) n)
  zero (t : ℝ) (h : d.Mute (Iic t)) :
    τ.slice t (τ.ret d) = 0 ∧ (τ.ret d).u t = 0 ∧ (τ.ret d).slots t = 0
  shift (n : ℤ) : Song.shift τ.P n (τ.ret d) = τ.ret (Drive.shift τ.P n d)

theorem Venue.playedBack (v : τ.Venue h) (hj : θ.Level h j) (hd : τ.Admit j d)
    (ha : d.Early) : τ.PlayedBack j d := by
  obtain ⟨t, ht⟩ := ha
  obtain ⟨k, hk⟩ := exists_int_lt (t / τ.P)
  have rec0 (n : ℤ) (hn : n < k) :
      τ.A 0 + τ.kick (Drive.shift τ.P n d) = 0 := by
    rw [map_zero, zero_add]
    apply v.mute_kick (ht.shift ?_)
    intro a h
    have hnk : (n + 1 : ℝ) * τ.P ≤ t :=
      (le_div_iff₀ v.pos).mp ((by exact_mod_cast hn : (n : ℝ) + 1 ≤ k).trans hk.le)
    change a + n * τ.P ≤ t
    linarith only [hnk, h.2]
  obtain ⟨_, hb⟩ := v.A_bound hj
  obtain ⟨x, hx, e, h0⟩ := recurse (stGauge θ j).mem
    (fun n x => τ.A x + τ.kick (Drive.shift τ.P n d)) st_valid.zero_mem
    (fun n _ ⟨_, hx⟩ => st_valid.add_mem ⟨_, hb.2 hx⟩ (v.admit_kick hj (hd.shift n))) rec0
  obtain ⟨s, hs, rfl, rfl⟩ := v.through hj hd hx e
  have he : τ.Distant s := ⟨k, h0⟩
  constructor <;> rw [v.ret_eq hs he]
  · exact hs
  · exact he
  · exact fun n => hx n
  · exact fun _ => v.mute hs he
  · intro n
    refine (v.ret_eq (v.shift hs n) ?_).symm
    refine ⟨k-n, fun m hm => ?_⟩
    rw [v.slices_shift hs hd.spool, Green.advance_apply]
    exact h0 _ (by omega)

theorem PlayedBack.plays (p : τ.PlayedBack j d) (hj : θ.mid ≤ j) :
    τ.Plays (τ.ret d) :=
  ⟨p.flows, mem_st_down (by simpa using p.slices 0) hj⟩

end Take

/-! ## Full and past gauges on the outputs -/

open SmoothBranching.Green (weight window full past)

namespace Body
open SmoothBranching.Stab.Body

@[expose] def series (θ : Turf) (P : ℝ) : Body θ →ₗ[ℝ] (ℤ → Body θ) :=
  LinearMap.pi (fun n => shift P n)

/-- A body gauge for the whole line with rate r. -/
@[expose] def sound (θ : Turf) (P r : ℝ) : Gauge (Body θ) :=
  (full (volume θ (wide P)) (r * P)).pull (series θ P)

/-- Same for the past (up through the copy n=0 of the wide slab). -/
@[expose] def pastSound (θ : Turf) (P r : ℝ) : Gauge (Body θ) :=
  (past (volume θ (wide P)) (r * P)).pull (series θ P)

variable {P r M : ℝ} {b : Body θ}

theorem sound_valid : (sound θ P r).Valid :=
  (Green.full_valid volume_valid _).pull (map_add _) (map_smul _)

theorem pastSound_valid : (pastSound θ P r).Valid :=
  (Green.past_valid volume_valid _).pull (map_add _) (map_smul _)

theorem sound_at (h : sound θ P r b M) (n : ℤ) :
    volume θ (wide P) (shift P n b) (M * weight (r * P) n) :=
  h.2 n trivial

theorem pastSound_at (h : pastSound θ P r b M) {n : ℤ} (hn : n ≤ 0) :
    volume θ (wide P) (shift P n b) (M * weight (r * P) n) :=
  h.2 n hn

theorem sound_local (h : sound θ P r b M) : volume θ (wide P) b M := by
  simpa using sound_at h 0

end Body

namespace Take

/-! ### Admissible inputs for weighted problems -/

@[expose] def Heard (τ : Take θ) (r : ℝ) (d : Drive) : Prop :=
  ∃ R, 0 < R ∧ (τ.loud θ.high R r).mem d

variable {τ : Take θ} {r : ℝ} {d : Drive}

theorem Heard.admit (h : τ.Heard r d) : τ.Admit θ.high d :=
  let ⟨_, hR, _, b⟩ := h
  Admit.of_ball hR b

theorem Heard.spool (h : τ.Heard r d) : τ.Spool d.tape :=
  h.admit.spool

theorem Heard.shift (h : τ.Heard r d) (n : ℤ) : τ.Heard r (Drive.shift τ.P n d) :=
  let ⟨_, hR, _, b⟩ := h
  ⟨_, hR, _, loudGauge_shift b n⟩

variable [Tracks]

/-- The precise domains of two-sided bounded plays don't require regularity
above the floor. -/
@[expose] def Keeps (τ : Take θ) (r : ℝ) (s : Song θ) : Prop :=
  (full (stGauge θ θ.floor) (r * τ.P)).mem (τ.slices s)

/-- Properties of an exponentially bounded play on a drive. -/
structure Streams (τ : Take θ) (r : ℝ) (d : Drive) (s : Song θ) : Prop where
  plays : τ.Plays s
  drive : s.drive = d
  keeps : τ.Keeps r s

/-- Price for exponential response to any input, with footprint R and estimates
at level j. -/
structure Amp (τ : Take θ) (F : Drive →ₗ[ℝ] Song θ)
    (r R j M : ℝ) : Prop where
  streams {d : Drive} (hd : (τ.loud j R r).mem d) : τ.Streams r d (F d)
  shift {d : Drive} (hd : (τ.loud j R r).mem d) (n : ℤ) :
    Song.shift τ.P n (F d) = F (Drive.shift τ.P n d)
  slices : (τ.loud j R r).op (full (stGauge θ (j - 0.01)) (r * τ.P))
    (fun d => τ.slices (F d)) M
  body : (τ.loud j R r).op (Body.sound θ τ.P r) (fun d => (F d).body) M

/-- Operator norm convergence, allowing a larger loss. Here one uses a fixed
rate (common gap). -/
structure Follows (τ : Take θ) (σ : Hy (Take θ)) (F : Drive →ₗ[ℝ] Song θ)
    (G : Hy (Drive →ₗ[ℝ] Song θ)) (r R j : ℝ) : Prop where
  slices : (fun d => σ.slices (G d) - τ.slices (F d))
    ≺₀g[(τ.loud j R r).op (full (stGauge θ (j - 20)) (r * τ.P))] 1
  body : (fun d => (G d).body - (F d).body)
    ≺₀g[(τ.loud j R r).op (Body.sound θ τ.P r)] 1

/-- Family centered somewhere with a gap. We wish to take mixed differences
on a box B with norms scaled by lengths; difference estimates may be charged
more liberally (budget b) than prices at vertices. -/
structure Organ (τ : Take θ) (b : Budget) (B : Hy Box) (σ : HC (Take θ)) : Prop where
  board : Board b τ.P B σ θ.roof
  limit (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ B.axes)) : τ.Limit (vertex s σ)

end Take

/-- Estimates for the two-sided operators. -/
class MotionAPI [Tracks] : Prop where
  amp {θ : Turf} {τ : Take θ} {h : ℕ} (v : τ.Venue h)
    {r} (hr : θ.frost < r) (hg : τ.Separated r)
    {R} (hR : 0 < R) {j : ℕ} (lo : θ.S + 60 ≤ j) (hi : j ≤ h) :
    ∃ M, τ.Amp (τ.green r) r R j M

  uniform {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (l : τ.Limit σ)
    {r : ℝ} (hr : θ.frost < r) (hg : τ.Separated r)
    {r' : Hy ℝ} (hr' : r' - r ≺₀ 1)
    {R : ℝ} (hR : 0 < R) {j : ℕ} (lo : θ.S + 60 ≤ j) (hi : j ≤ θ.roof) :
    ∃ M : ℝ, 0 ≤ M ∧ Ev (σ.Amp (σ.green r') r' R j M)

  follows {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (l : τ.Limit σ)
    {r : ℝ} (hr : θ.frost < r) (hg : τ.Separated r)
    {R : ℝ} (hR : 0 < R) {j : ℕ} (lo : θ.S + 80 ≤ j) (hi : j ≤ θ.roof) :
    τ.Follows σ (τ.green r) (σ.green r) r R j

  green_box {θ : Turf} {τ : Take θ} {b : Budget} {B : Hy Box} {σ : HC (Take θ)}
    (l : τ.Organ b B σ) {r : ℝ} (hr : θ.frost < r) (hg : τ.Separated r)
    {R : ℝ} (hR : 0 < R) {j : ℕ} (lo : θ.S + 500 ≤ j) (hi : j ≤ θ.roof)
    {d : HC Drive} {a : Hy ℝ} (hd : d ≲g[b, (τ.loud j R r).box B] a) :
    σ.slices (σ.green r d) ≲g[b, (full (stGauge θ (j - 300)) (r * τ.P)).box B] a ∧
    (σ.green r d).body ≲g[b, (Body.sound θ τ.P r).box B] a

namespace Take

namespace Venue

export MotionAPI (amp)
end Venue

namespace Limit

export MotionAPI (uniform follows)
end Limit

namespace Organ

export MotionAPI (green_box)
end Organ

/-! ## Uniqueness and stability -/

variable [Tracks] {τ : Take θ} {h : ℕ} {r : ℝ} {s : Song θ} {d : Drive}

@[expose] def Remembers (τ : Take θ) (r : ℝ) (s : Song θ) : Prop :=
  (past (stGauge θ θ.floor) (r * τ.P)).mem (τ.slices s)

theorem Keeps.remembers (k : τ.Keeps r s) : τ.Remembers r s :=
  let ⟨_, hx⟩ := k
  ⟨_, Green.restrict_window hx (subset_univ _)⟩

variable [StateAPI]

theorem Remembers.mono (k : τ.Remembers r s) (v : τ.Venue h) {t} (ht : t ≤ r) :
    τ.Remembers t s :=
  let ⟨_, hx⟩ := k; ⟨_, Green.past_mono st_valid
    (mul_le_mul_of_nonneg_right ht v.pos.le) hx⟩

theorem Venue.homogeneous (v : τ.Venue h) (hs : τ.Flows s) (hd : s.drive = 0) :
    Green.defect τ.A (τ.slices s) = 0 := by
  refine Green.homogeneous_iff.mpr fun n => ?_
  rw [v.recurrence hs (by simp [hd]; exact .zero), hd, map_zero, map_zero, add_zero]

theorem Venue.zero (v : τ.Venue h) (hs : τ.Flows s) (hd : s.drive = 0)
    (hx : τ.slices s = 0) : s = 0 :=
  v.unique hs (Submodule.zero_mem _) (by rw [hd, map_zero]) (by rw [hx, map_zero])

theorem Venue.green_eq (v : τ.Venue h) (hg : τ.Separated r)
    (hs : τ.Flows s) (k : τ.Keeps r s) : τ.green r s.drive = s :=
  Green.factorOn_apply
    (τ.flowSpace true univ ⊓ ((Green.full_valid st_valid _).dom.comap τ.slices))
    Song.drive LinearMap.id
    (fun _ ⟨f, k⟩ e => v.zero f e ((Green.gap_iff st_valid).mp hg _ k (v.homogeneous f e)))
    ⟨hs, k⟩

theorem Remembers.un (k : τ.Remembers r s) (v : τ.Venue h) (hs : τ.Flows s)
    (hd : s.drive = 0) : τ.slice 0 s ∈ τ.Un r :=
  (Green.mem_past st_valid).mpr ⟨_, k, v.homogeneous hs hd, slices_zero ..⟩

theorem Venue.response_eq (v : τ.Venue h) (st : τ.Stable)
    (hs : τ.Flows s) (k : τ.Remembers (-τ.γ) s) : τ.response s.drive = s := by
  refine Green.factorOn_apply
    (τ.flowSpace true univ ⊓
      ((Green.past_valid st_valid (-τ.γ * τ.P)).dom.comap τ.slices))
    Song.drive LinearMap.id ?_ ⟨hs, k⟩
  rintro t ⟨f, k⟩ e
  have hb : τ.slice 0 t ∈ τ.Un (-τ.γ) := Remembers.un k v f e
  rw [st, Submodule.mem_bot] at hb
  have hx := v.homogeneous f e
  refine v.zero f e ((Green.gap_iff st_valid).mp (Green.gap_of_zero st) _
    ((Green.full_stable st_valid k hx).mpr ?_) hx)
  rw [slices_zero, hb]; exact Submodule.zero_mem _

theorem Streams.eq_response (s' : τ.Streams r d s) (v : τ.Venue h) (st : τ.Stable)
    (hr : -τ.γ ≤ r) : s = τ.response d := by
  rw [← s'.drive]
  exact (v.response_eq st s'.plays.1 (s'.keeps.remembers.mono v hr)).symm

theorem Stable.separated (st : τ.Stable) (v : τ.Venue h) (hr : -τ.γ ≤ r) :
    τ.Separated r :=
  Green.gap_of_zero (eq_bot_iff.mpr (calc
    τ.Un r ≤ τ.Un (-τ.γ) := Green.past_anti st_valid
      (mul_le_mul_of_nonneg_right hr v.pos.le)
    _ = ⊥ := st))

theorem Distant.remembers (e : τ.Distant s) (r)
    (hx : ∀ n, (stGauge θ θ.floor).mem (τ.slices s n)) : τ.Remembers r s := by
  obtain ⟨k, h⟩ := e
  choose c hc using hx
  obtain ⟨M, hM⟩ := ((finite_Icc k 0).image
    (fun n => c n / weight (r * τ.P) n)).bddAbove
  have hn := le_max_left (0 : ℝ) M
  refine ⟨_, hn, fun n hn' => ?_⟩
  obtain ha | ha := le_total n k
  · rw [h _ ha]
    exact st_valid.zero_of_nonneg (mul_nonneg hn (Green.w_nn ..))
  · refine st_valid.mono (hc _) ((div_le_iff₀ (Green.w_pos ..)).mp
      ((hM ?_).trans (le_max_right ..)))
    exact ⟨n, ⟨ha, hn'⟩, rfl⟩

theorem PlayedBack.remembers {j} (p : τ.PlayedBack j d) (hj : θ.floor ≤ j) (r) :
    τ.Remembers r (τ.ret d) :=
  p.distant.remembers r (fun n => mem_st_down (p.slices n) hj)

theorem Venue.response_ret (v : τ.Venue h) (st : τ.Stable)
    (hd : τ.Admit θ.floor d) (ha : d.Early) : τ.response d = τ.ret d :=
  have p := v.playedBack v.floor hd ha
  (congrArg τ.response p.drive).symm.trans (v.response_eq st p.flows (p.remembers le_rfl _))

omit [Tracks] [StateAPI] in
theorem real_shift {P r : ℝ} {s : Song θ}
    (h : Song.shift P 1 s = Real.exp (r * P) • s) (n : ℤ) :
    Song.shift P n s = weight (r * P) n • s := by
  replace h : Song.shift P 1 s = weight (r * P) 1 • s := by simpa [Green.weight]
  induction n using Int.induction_on with
  | zero => simp
  | succ _ ih =>
    rw [← Song.shift_shift, h, map_smul, ih, smul_smul, Green.w_add, mul_comm]
  | pred k ih =>
    apply smul_right_injective _ (Green.w_pos (r * P) 1).ne'
    beta_reduce
    rw [← map_smul, ← h, Song.shift_shift, smul_smul, mul_comm,
        ← Green.w_add, sub_add_cancel, ih]

theorem Venue.response_echo (v : τ.Venue h) (st : τ.Stable)
    (hr : -τ.γ ≤ r) (hs : τ.Plays s) (hp : τ.Spool s.tape)
    (he : Song.shift τ.P 1 s = Real.exp (r * τ.P) • s) :
    τ.response s.drive = s := by
  apply v.response_eq st hs.1
  refine Remembers.mono ?_ v hr
  obtain ⟨C, hC⟩ := hs.2
  refine ⟨C, st_valid.nonneg hC, fun n _ => ?_⟩
  have h := v.slice_shift hs.1 hp n 0
  rw [real_shift he, map_smul, zero_add] at h
  rw [slices_apply, ← h, mul_comm C]
  simpa [abs_of_nonneg (Green.w_nn ..)] using
    st_valid.smul (weight (r * τ.P) n) (st_down hC θ.floor_le)

/-! ## Response at a stable take -/

variable {R j M : ℝ} {F : Drive →ₗ[ℝ] Song θ}

theorem Amp.response (a : τ.Amp F r R j M) (v : τ.Venue h) (st : τ.Stable)
    (hr : -τ.γ ≤ r) : τ.Amp τ.response r R j M :=
  have e {d} (hd : (τ.loud j R r).mem d) := (a.streams hd).eq_response v st hr
  { streams := fun hd => by rw [← e hd]; exact a.streams hd
    shift := fun hd n => by
      rw [← e hd, a.shift hd]
      obtain ⟨_, hc⟩ := hd; exact e ⟨_, loudGauge_shift hc n⟩
    slices := ⟨a.slices.1, fun _ _ hd => by beta_reduce; rw [← e ⟨_, hd⟩]; exact a.slices.2 hd⟩
    body := ⟨a.body.1, fun _ _ hd => by beta_reduce; rw [← e ⟨_, hd⟩]; exact a.body.2 hd⟩ }

section

variable [MotionAPI]

theorem Venue.response_amp (v : τ.Venue h) (st : τ.Stable)
    (hr : -τ.γ ≤ r) (hR : 0 < R) {j : ℕ} (lo : θ.S + 60 ≤ j) (hi : j ≤ h) :
    ∃ M, τ.Amp τ.response r R j M :=
  let ⟨_, a⟩ := v.amp (v.frost_gamma.trans_le hr) (st.separated v hr) hR lo hi
  ⟨_, a.response v st hr⟩

omit [StateAPI] in
theorem Venue.amp_high (v : τ.Venue h) (hr : θ.frost < r)
    (hg : τ.Separated r) (hR : 0 < R) :
    ∃ M, τ.Amp (τ.green r) r R θ.high M := by
  have hi : θ.S + 80 ≤ h := by upar at v.valid.tower [v.roof]
  simpa only [Nat.cast_add, Nat.cast_ofNat, Turf.high] using v.amp hr hg hR (by omega) hi

omit [StateAPI] in
theorem Venue.green (v : τ.Venue h) (hr : θ.frost < r)
    (hg : τ.Separated r) (hd : τ.Heard r d) : τ.Streams r d (τ.green r d) :=
  let ⟨_, hR, h⟩ := hd
  let ⟨_, a⟩ := v.amp_high hr hg hR
  a.streams h

omit [StateAPI] in
theorem Venue.green_shift (v : τ.Venue h) (hr : θ.frost < r)
    (hg : τ.Separated r) (hd : τ.Heard r d) (n : ℤ) :
    Song.shift τ.P n (τ.green r d) = τ.green r (Drive.shift τ.P n d) :=
  let ⟨_, hR, h⟩ := hd
  let ⟨_, a⟩ := v.amp_high hr hg hR
  a.shift h n

theorem Stable.green (st : τ.Stable) (v : τ.Venue h) (hr : -τ.γ ≤ r)
    (hd : τ.Heard r d) : τ.green r d = τ.response d :=
  (v.green (v.frost_gamma.trans_le hr) (st.separated v hr) hd).eq_response v st hr

theorem Venue.response (v : τ.Venue h) (st : τ.Stable) (hr : -τ.γ ≤ r)
    (hd : τ.Heard r d) : τ.Streams r d (τ.response d) :=
  st.green v hr hd ▸ v.green (v.frost_gamma.trans_le hr) (st.separated v hr) hd

theorem Venue.response_shift (v : τ.Venue h) (st : τ.Stable) (hr : -τ.γ ≤ r)
    (hd : τ.Heard r d) (n : ℤ) :
    Song.shift τ.P n (τ.response d) = τ.response (Drive.shift τ.P n d) := by
  rw [← st.green v hr hd, ← st.green v hr (hd.shift n)]
  exact v.green_shift (v.frost_gamma.trans_le hr) (st.separated v hr) hd n

variable [Green.Cold] [Green.Dichotomy] {σ : Hy (Take θ)} {j : ℕ}

theorem Limit.response_uniform (l : τ.Limit σ) (st : τ.Stable)
    (hr : -τ.γ ≤ r) {r' : Hy ℝ} (hl : r' - r ≺₀ 1) (he : Ev (-σ.γ ≤ r'))
    (hR : 0 < R) (lo : θ.S + 60 ≤ j) (hi : j ≤ θ.roof) :
    ∃ M : ℝ, 0 ≤ M ∧ Ev (σ.Amp σ.response r' R j M) := by
  obtain ⟨M, hM, h⟩ := l.uniform (l.ready.frost_gamma.trans_le hr) (st.separated l.ready hr)
    hl hR lo hi
  refine ⟨M, hM, ?_⟩
  filter_upwards [h, l.priced.venue, l.stable st, he] with _ a v t r
  exact a.response v t r

theorem Limit.response_follows (l : τ.Limit σ) (st : τ.Stable)
    (hr : -τ.γ ≤ r) (he : Ev (-σ.γ ≤ r))
    (hR : 0 < R) (lo : θ.S + 80 ≤ j) (hi : j ≤ θ.roof) :
    τ.Follows σ τ.response σ.response r R j := by
  have a := l.follows (l.ready.frost_gamma.trans_le hr) (st.separated l.ready hr) hR lo hi
  have q : Ev (∀ d c, τ.loud j R r d c →
      τ.green r d = τ.response d ∧ σ.green r d = σ.response d) := by
    filter_upwards [l.priced.venue, l.priced.period, l.stable st, he] with _ v hp t e d c hd
    have h : τ.Heard r d := ⟨_, hR, _, loudGauge_down hd
      (by unfold Turf.high; exact_mod_cast lo : θ.high ≤ j)⟩
    exact ⟨st.green l.ready hr h, t.green v e (by unfold Heard loud; rw [hp]; exact h)⟩
  refine ⟨a.slices.map ?_, a.body.map ?_⟩ <;>
    refine q.mono fun p _ b => ⟨b.1, fun d c hd => ?_⟩ <;>
    beta_reduce <;> rw [← (p d c hd).1, ← (p d c hd).2] <;> exact b.2 hd

end

end Take

/-! ## Classical acceleration

Connecting the volume gauges to smooth forcing. -/

end Stab
end

section
namespace Ground
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Ground

open _root_.Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E}
  {T : Set ℝ} {k : ℕ}

/-- Jet-norm periodicity. -/
theorem Per.jnorm (hp : u.Per univ) (k : ℕ) (t : ℝ) :
    Micro.TPer (fun x => SmoothBranching.jnorm k u.uncurry (tx t x)) := by
  intro x i
  have e : (fun z => u.uncurry (z + tx 0 (Micro.grid i))) = u.uncurry := by
    funext z
    simp only [uncurry_apply, Pi.add_apply, tx_zero, add_zero]
    change u (z 0) (sp z + sp (tx 0 (Micro.grid i))) = _
    rw [sp_tx]
    exact hp _ trivial _ _
  have he : tx t (x + Micro.grid i) = tx t x + tx 0 (Micro.grid i) := by
    ext j
    cases j using Fin.cases <;> simp
  beta_reduce
  rw [he, ← jnorm_comp_add_right, e]

theorem Class.jnorm_bound_compact (h : u.Class k T) (hp : u.Per univ)
    (hT : IsCompact T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, z 0 ∈ T → jnorm k u.uncurry z ≤ C := by
  let F (p : ℝ × V 3) := jnorm k u.uncurry (txCLE 3 p)
  have hc : ContinuousOn F (T ×ˢ (Icc 0 1)) :=
    fun _ hx => ((h _ hx.1 _).continuousAt_jnorm.comp (f := txCLE 3)
      (txCLE 3).continuous.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := ((hT.prod isCompact_Icc).image_of_continuousOn hc).bddAbove
  refine ⟨max 0 C, le_max_left .., fun z hz => ?_⟩
  let i : Micro.Λ 3 := fun j => ⌊sp z j⌋
  let y : V 3 := sp z - Micro.grid i
  have hy : y ∈ Icc 0 1 :=
    ⟨fun j => Int.fract_nonneg _, fun j => (Int.fract_lt_one _).le⟩
  have he : y + Micro.grid i = sp z := sub_add_cancel ..
  rw [← tx_sp z, ← he]
  apply le_trans (hp.jnorm k (z 0) y i).le
  exact le_trans (hC ⟨(z 0, y), ⟨hz, hy⟩, rfl⟩) (le_max_right ..)

theorem Class.iso_compact (h : u.Class k T) (hp : u.Per univ)
    (hT : Span T) (hc : IsCompact T) :
    (Iso k T).mem u :=
  let ⟨_, hC⟩ := h.jnorm_bound_compact hp hc
  ⟨_, (Iso_jnorm_iff hT h).mpr hC⟩

/-- Put an exponential weight on a jet bound for a field supported on
a compact set of times. -/
theorem Class.exp_bound (h : u.Class k univ) (hp : u.Per univ)
    (hT : IsCompact T) (h0 : EqOn u 0 Tᶜ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, jnorm k u.uncurry z ≤ C * Real.exp (r * z 0) := by
  obtain ⟨C, hC, hb⟩ := (h.mono (subset_univ _)).jnorm_bound_compact hp hT
  obtain ⟨D, hD⟩ := (hT.image (f := fun t => C / Real.exp (r*t)) (continuous_const.div
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    (fun _ => Real.exp_ne_zero _))).bddAbove
  refine ⟨_, le_max_left 0 D, fun z => ?_⟩
  by_cases hz : z 0 ∈ T
  · exact (hb _ hz).trans ((div_le_iff₀ (Real.exp_pos _)).mp
      ((hD ⟨_, hz, rfl⟩).trans (le_max_right ..)))
  · have e : u.uncurry =ᶠ[nhds z] 0 := by
      have ev : ∀ᶠ x in nhds z, x 0 ∈ Tᶜ :=
        (continuous_apply 0).continuousAt.eventually (hT.isClosed.isOpen_compl.mem_nhds hz)
      filter_upwards [ev] with x hx
      exact congrFun (h0 hx) _
    rw [jnorm_congr e, jnorm_zero_fun]
    exact mul_nonneg (le_max_left ..) (Real.exp_pos _).le

theorem Class.iso_of_compact (h : u.Class k univ) (hp : u.Per univ)
    (hT : IsCompact T) (h0 : EqOn u 0 Tᶜ) :
    (Iso k univ).mem u :=
  let ⟨_, hC, hb⟩ := h.exp_bound hp hT h0 0
  ⟨_, (Iso_jnorm_iff .univ h).mpr ⟨hC, fun z _ => by simpa using hb z⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem move_time (a : ℝ) :
    uncurry (fun t => u (t + a)) = fun z => u.uncurry (z + tx a 0) := by
  funext z
  change u _ _ = u _ (sp z + sp (tx a 0))
  rw [sp_tx, add_zero]
  rfl

theorem Class.move_time (h : u.Class k univ) (a : ℝ) :
    Class (fun t => u (t + a)) k univ := by
  intro t _ x
  rw [Ground.move_time]
  exact (h.at (mem_univ _)).comp (f := fun z => z + tx a 0) _
    (contDiffAt_id.add contDiffAt_const)

theorem jnorm_move_time (a : ℝ) (z) :
    jnorm k (uncurry (fun t => u (t + a))) z = jnorm k u.uncurry (z + tx a 0) := by
  rw [move_time, jnorm_comp_add_right]

end Ground
end

section
namespace Stab
open SmoothBranching SmoothBranching.Stab

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf}

local notation "Field" => Ground (Ten ℝ)

variable [Ground.RegAPI] {j P : ℝ}

theorem loudGauge_of_jet (hP : 0 < P) (r : ℝ) {k : ℕ}
    (hk : θ.S * 98 / 100 ≤ k + 1) (hj : j - 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Field} {c}, 0 ≤ c → f.Per univ → f.Class (k+1) univ →
      (∀ z, jnorm (k+1) f.uncurry z ≤ c * Real.exp (r * z 0)) →
        ∀ {R g}, loudGauge θ P j R g r (Drive.accel f) (C * c) := by
  obtain ⟨D, d, ht⟩ := drum_of_iso hk hj
  obtain ⟨M, m⟩ := (isCompact_Icc (a := -P) (b := 2*P)).image
    (f := fun t => Real.exp (r*t)) (by fun_prop) |>.bddAbove
  have hm := le_max_left 0 M
  refine ⟨_, mul_nonneg d hm, fun {_ c} hc hp hf hb _ _ n => ?_⟩
  rw [Drive.shift_accel, mul_assoc (D * _), mul_assoc D]
  apply volume_accel
  apply ht (fun _ _ => hp _ trivial)
  have hw : Ground.Span (wide P) := .Icc (by linarith only [hP])
  refine (Ground.Iso_jnorm_iff hw ((hf.move_time _).mono (subset_univ _))).mpr
    ⟨mul_nonneg hm (mul_nonneg hc (Green.w_nn ..)), fun z hz => ?_⟩
  rw [Ground.jnorm_move_time]
  refine (hb _).trans ?_
  rw [Pi.add_apply, tx_zero, mul_add, mul_left_comm r, Real.exp_add]
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_right ((m ⟨_, hz, rfl⟩).trans (le_max_right ..))
    (mul_nonneg hc (Real.exp_pos _).le)

namespace Take

variable {τ : Take θ} {f : Field}

theorem admit_accel (hP : 0 < τ.P) {k : ℕ}
    (hk : θ.S * 98 / 100 ≤ k + 1) (hj : j - 1 ≤ k)
    (hp : f.Per univ) (hf : f.Class (k+1) univ) :
    τ.Admit j (Drive.accel f) := by
  refine ⟨_, zero_lt_one, fun n => ?_⟩
  rw [Drive.shift_accel]
  have hw : Ground.Span (wide τ.P) := .Icc (by linarith only [hP])
  have hp' : Ground.Per (fun t => f (t + n * τ.P)) univ := fun _ _ => hp _ trivial
  have hi := ((hf.move_time _).mono (subset_univ _)).iso_compact hp' hw isCompact_Icc
  obtain ⟨_, hd⟩ := drum_mem_of_iso (fun _ _ => hp' _ trivial) hk hj hi
  exact ⟨_, volume_accel hd⟩

theorem heard_accel (hP : 0 < τ.P) (hp : f.Per univ)
    (hf : f.Class (θ.S + 81) univ) {c : ℝ} (hc : 0 ≤ c) {r}
    (hb : ∀ z, jnorm (θ.S + 81) f.uncurry z ≤ c * Real.exp (r * z 0)) :
    τ.Heard r (Drive.accel f) := by
  obtain ⟨_, _, h⟩ := loudGauge_of_jet (θ := θ) hP r (k := θ.S + 80) (j := θ.high)
    (by omega) (by unfold Turf.high; push_cast; linarith)
  exact ⟨_, zero_lt_one, _, h hc hp hf hb⟩

theorem heard_compact (hP : 0 < τ.P) (hp : f.Per univ)
    (hf : f.Class (θ.S + 81) univ) {T} (hT : IsCompact T) (h0 : EqOn f 0 Tᶜ) (r : ℝ) :
    τ.Heard r (Drive.accel f) :=
  let ⟨_, hc, hb⟩ := hf.exp_bound hp hT h0 r
  heard_accel hP hp hf hc hb

private theorem vol_jet (hp : f.Per univ)
    (hf : f.Class (θ.S + 81) univ) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z, jnorm (θ.S + 81) f.uncurry z ≤ c) :
    ∃ C, ∀ n, τ.vol θ.floor univ 1 (Drive.shift τ.P n (Drive.accel f)) C := by
  obtain ⟨D, _, ht⟩ := drum_of_iso (θ := θ) (n := θ.S + 80) (j := θ.floor)
    (by omega) (by unfold Turf.floor; push_cast; linarith)
  refine ⟨D * c, fun n => ?_⟩
  rw [Drive.shift_accel]
  refine volume_accel (ht (fun _ _ => hp _ trivial)
    ((Ground.Iso_jnorm_iff .univ (hf.move_time _)).mpr ⟨hc, fun z _ => ?_⟩))
  rw [Ground.jnorm_move_time]
  exact hb _

variable [Tracks] {h : ℕ}

omit [Ground.RegAPI] in
theorem Streams.volume {d s R C} (g : τ.Streams 0 d s)
    (v : τ.Venue h) (hR : 0 < R)
    (hd : ∀ n, τ.vol θ.floor univ R (Drive.shift τ.P n d) C) [StateAPI] :
    (Body.volume θ univ).mem s.body := by
  rw [← g.drive] at hd
  have hp : τ.Spool s.tape := by
    have := hd 0
    rw [Drive.shift_zero] at this
    exact .of_ball hR this
  obtain ⟨m, hx⟩ := g.keeps
  have haz : 0 < τ.P + 2 * θ.S := add_pos_of_pos_of_nonneg v.pos (by positivity)
  obtain ⟨D, l⟩ := v.desk (fb := true) haz .zero v.floor hR
  refine ⟨D * max C m, Body.volume_univ_of_shift v.pos fun n => ?_⟩
  have hg : stGauge θ θ.floor (τ.slice 0 (Song.shift τ.P n s)) m := by
    rw [v.slice_shift g.plays.1 hp]
    simpa [Green.weight, slices_apply] using Green.full_at hx n
  exact (l.bound
    (v.restrict (v.shift g.plays.1 n) (subset_univ _) .univ .zero)
    (volume_valid.mono (volume_restrict (hd n) (subset_univ _)) (le_max_left ..))
    (st_valid.mono hg (le_max_right ..))).1

variable [MotionAPI] [StateAPI] [Cusp.Engine] [LawAPI]

/-- In the stable situation, compact-in-time smooth accelerations have
bounded global retarded solutions. -/
theorem Stable.force (st : τ.Stable) (v : τ.Venue h) (hb : τ.Basic)
    (hp : f.Per univ) (hf : f.Class (θ.S + 81) univ)
    {a b : ℝ} (ha : EqOn f 0 (Iic a)) (hf' : EqOn f 0 (Ici b)) :
    ∃ u : Field, u.Per univ ∧ Ha.shopI.FitsOn univ u ∧
      (Ground.Iso (θ.S * 97 / 100) univ).mem u ∧ EqOn u 0 (Iic a) ∧
      ∀ t, EqOn (τ.linF true u t) (f t) Ha.ki := by
  have h0 : EqOn f 0 (Icc a b)ᶜ := by
    intro t ht
    obtain ha'|ha' := le_total t a
    · exact ha ha'
    · exact hf' (le_of_not_gt fun e => ht ⟨ha', e.le⟩)
  obtain ⟨c, hc, hc'⟩ := hf.exp_bound hp isCompact_Icc h0 0
  have g := heard_accel v.pos hp hf hc hc'
  obtain ⟨C, hd⟩ := vol_jet (τ := τ) hp hf hc (fun z => by simpa using hc' z)
  have he := Drive.mute_accel.mpr ha
  have h₁ := g.admit.down (θ.floor_le.trans θ.mid_le)
  have p := v.playedBack v.floor h₁ he.early
  have r := v.response st (neg_nonpos.mpr v.gamma.le) g
  rw [v.response_ret st h₁ he.early] at r
  have t := p.flows.tune hb
  obtain ⟨_, hv⟩ := r.volume v zero_lt_one hd
  refine ⟨_, t.per, t.fits, ⟨_, hv.1⟩,
    fun _ ht => (p.zero _ (he.mono (Iic_subset_Iic.mpr ht))).2.1, fun x => ?_⟩
  have eq := t.eqn x trivial
  rw [Song.force, p.drive] at eq
  exact eq

end Take

end Stab
end

/-!
## Slow modes and moving frames

This layer is particularly useful for port calculations (Hi).

* `Deck` records a gap and coordinates on the slow space.
* `slow` gives the corresponding homogeneous solutions, acted on
  by period shift.
* `cue` measures retarded solution minus Green solution in these
  coordinates; also the unstable data left after a pulse.
* Repetition adapters (`Reprise`).
* `TransportAPI`: transport of frames with estimates including
  cubes. The choice depends on a single gap; it respects also
  a lower rate in the same gap.
-/

namespace Stab
open SmoothBranching SmoothBranching.Stab

open Set SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances

variable {θ : Turf} {n : ℕ}

namespace Take

section

variable [Tracks]

/-- Frame and separation information bundled with qualification. -/
structure Deck (τ : Take θ) (r : ℝ) (f : Green.Frame (State θ) n) : Prop where
  ready : τ.Ready
  rate : θ.frost < r
  gap : τ.Separated r
  frames : τ.Frames r f

@[expose] def slow (τ : Take θ) (r : ℝ) (f : Green.Frame (State θ) n) : V n →ₗ[ℝ] Song θ :=
  (τ.unst r).comp f.emb

@[expose] def cue (τ : Take θ) (r : ℝ) (f : Green.Frame (State θ) n) : Drive →ₗ[ℝ] V n :=
  f.get.comp ((τ.slice 0).comp (τ.ret - τ.green r))

end

/-! ## Prices and continuation hypotheses -/

open SmoothBranching.Green (weight past)

variable [Tracks]

/-- Estimates for coordinates and past modes. -/
structure DeckCost (τ : Take θ) (r : ℝ) (f : Green.Frame (State θ) n) (h : ℕ) (M : ℝ) : Prop where
  emb : Gauge.ofNorm.op (stGauge θ (h - 0.01)) f.emb M
  get : (stGauge θ θ.readLevel).op Gauge.ofNorm f.get M
  slices : Gauge.ofNorm.op (past (stGauge θ (h - 0.01)) (r * τ.P))
    (fun a => τ.slices (τ.slow r f a)) M
  body : Gauge.ofNorm.op (Body.pastSound θ τ.P r)
    (fun a => (τ.slow r f a).body) M
  action (i : ℤ) (hi : i ≤ 0) (a : V n) :
    ‖(f.action ^ i) a‖ ≤ M * ‖a‖ * weight (r * τ.P) i

/-- Deck continuation at rate `r`. -/
structure NearDeck (τ : Take θ) (r : ℝ) (f : Green.Frame (State θ) n)
    (σ : Hy (Take θ)) (g : Hy (Green.Frame (State θ) n)) : Prop where
  deck : Ev (σ.Deck r g)
  cost : ∃ M : ℝ, Ev (σ.DeckCost r g θ.roof M)
  emb : (fun a => g.emb a - f.emb a)
    ≺₀g[Gauge.ofNorm.op (stGauge θ θ.high)] 1
  get : (fun x => g.get x - f.get x)
    ≺₀g[(stGauge θ θ.high).op Gauge.ofNorm] 1
  slices :
    (fun a => σ.slices (σ.slow r g a) - τ.slices (τ.slow r f a))
      ≺₀g[Gauge.ofNorm.op (past (stGauge θ θ.high) (r * τ.P))] 1
  body :
    (fun a => (σ.slow r g a).body - (τ.slow r f a).body)
      ≺₀g[Gauge.ofNorm.op (Body.pastSound θ τ.P r)] 1
  action (i : ℤ) :
    (fun a => (g.action ^ i) a - (f.action ^ i) a)
      ≺₀g[Gauge.ofNorm.op Gauge.ofNorm] 1

/-- Cube estimates for the frame g of the takes σ. The level for reading
coordinates is taken a bit higher for cubes. -/
structure DeckBox (P r : ℝ) (b : Budget) (B : Hy Box) (σ : HC (Take θ))
    (g : HC (Green.Frame (State θ) n)) : Prop where
  get {x : HC (State θ)} {w : Hy ℝ} (hx : x ≲g[b, (stGauge θ (θ.S + 500)).box B] w) :
    g.get x ≲g[b, Gauge.ofNorm.box B] w
  slowBox {a : HC (V n)} {w : Hy ℝ} (ha : a ≲g[b, Gauge.ofNorm.box B] w) :
    g.emb a ≲g[b, (stGauge θ (θ.roof - 300)).box B] w ∧
    σ.slices (σ.slow r g a)
      ≲g[b, (past (stGauge θ (θ.roof - 300)) (r * P)).box B] w ∧
    (σ.slow r g a).body ≲g[b, (Body.pastSound θ P r).box B] w
  action {a : HC (V n)} {w : Hy ℝ} (ha : a ≲g[b, Gauge.ofNorm.box B] w) (i : ℤ) :
    (g.action ^ i) a ≲g[b, Gauge.ofNorm.box B] w

/-- Try to extend to σ using projected frame vectors. -/
@[expose] def tuneFrame (τ : Take θ) (r : ℝ) (f : Green.Frame (State θ) n) (σ : Take θ) :
    Green.Frame (State θ) n :=
  open Classical in
  have : Nonempty (Green.Frame (State θ) n) := ⟨f⟩
  if σ = τ then f
  else Classical.epsilon fun g => σ.Frames r g ∧ g.emb = (σ.proj r).comp f.emb

@[simp] theorem tuneFrame_self (τ : Take θ) (r : ℝ) (f : Green.Frame (State θ) n) :
    τ.tuneFrame r f τ = f := by simp [tuneFrame]

end Take

class TransportAPI [Tracks] : Prop where
  cost {θ : Turf} {n : ℕ} {τ : Take θ} {r} {f : Green.Frame (State θ) n}
    (d : τ.Deck r f) {h : ℕ} (v : τ.Venue h) :
    ∃ M, τ.DeckCost r f h M

  /-- The transport uses rate s; get estimates at rate r.
  In particular apply with r = s. -/
  nearDeck {θ : Turf} {n : ℕ} {τ : Take θ} {σ : Hy (Take θ)} (l : τ.Limit σ)
    {f : Green.Frame (State θ) n} {r s} (le : r ≤ s)
    (d : τ.Deck r f) (e : τ.Deck s f) :
    τ.NearDeck r f σ (τ.tuneFrame s f σ)

  deckBox {θ : Turf} {n : ℕ} {τ : Take θ} {b : Budget} {B : Hy Box} {σ : HC (Take θ)}
    (l : τ.Organ b B σ) {f : Green.Frame (State θ) n} {r s} (le : r ≤ s)
    (d : τ.Deck r f) (e : τ.Deck s f) :
    Take.DeckBox τ.P r b B σ (τ.tuneFrame s f σ)

namespace Take

namespace Limit

export TransportAPI (nearDeck)
end Limit

namespace Organ

export TransportAPI (deckBox)
end Organ

namespace Deck

export TransportAPI (cost)
end Deck

/-! ## Existence of decks -/

variable [Tracks] {τ : Take θ} {h : ℕ} {r : ℝ} {f : Green.Frame (State θ) n}

theorem Deck.inj (d : τ.Deck r f) : Function.Injective f.emb :=
  d.frames.injective

theorem Deck.emb (d : τ.Deck r f) (a : V n) : f.emb a ∈ τ.Un r :=
  d.frames.range_emb.le (LinearMap.mem_range_self f.emb a)

theorem Deck.same (d : τ.Deck r f) {s : ℝ} (e : τ.Deck s f) :
    τ.Un r = τ.Un s :=
  d.frames.range_emb.symm.trans e.frames.range_emb

variable [StateAPI]

theorem Deck.lower (d : τ.Deck r f) {t : ℝ} (ht : θ.frost < t) (le : t ≤ r)
    (hg : τ.Separated t) (he : τ.Un t = τ.Un r) :
    τ.Deck t f :=
  ⟨d.ready, ht, hg, d.frames.left, d.frames.range_emb.trans he.symm, d.frames.action,
    fun _ hx => d.frames.kill _ (Green.stable_mono st_valid
      (mul_le_mul_of_nonneg_right le d.ready.pos.le) hx)⟩

variable [Green.Cold] [Green.Dichotomy]

theorem Venue.deck (v : τ.Venue h) (hr : θ.frost < r) (hg : τ.Separated r) :
    ∃ (m : ℕ) (g : Green.Frame (State θ) m), τ.Deck r g :=
  let ⟨_, h⟩ := v.split hr hg
  let ⟨_, _, e⟩ := h.frame
  ⟨_, _, v.ready, hr, hg, e⟩

theorem Venue.decks (v : τ.Venue h) {t : ℝ} (hr : θ.frost ≤ r) (ht : r < t) :
    ∃ (m : ℕ) (g : Green.Frame (State θ) m) (a b : ℝ),
      r < a ∧ a < b ∧ b < t ∧ τ.Deck a g ∧ τ.Deck b g :=
  let ⟨_, _, ha, hab, hb, ga, gb, h⟩ := v.gaps hr ht
  let ⟨_, _, d⟩ := v.deck ((hr.trans_lt ha).trans hab) gb
  ⟨_, _, _, _, ha, hab, hb, d.lower (hr.trans_lt ha) hab.le ga h, d⟩

variable {x : State θ}

theorem Deck.proj (d : τ.Deck r f) (hx : (stGauge θ θ.readLevel).mem x) :
    τ.proj r x = f.emb (f.get x) :=
  let ⟨_, h⟩ := d.ready.split d.rate d.gap
  (h.impulse_frame d.frames hx).symm

theorem Deck.get_A (d : τ.Deck r f) (hx : (stGauge θ θ.readLevel).mem x) :
    f.get (τ.A x) = f.action (f.get x) := by
  obtain ⟨_, h⟩ := d.ready.split d.rate d.gap
  obtain ⟨_, hA⟩ := d.ready.A_bound d.ready.readLevel
  have ha : (stGauge θ θ.readLevel).mem (τ.A x) := let ⟨_, hx⟩ := hx; ⟨_, hA.2 hx⟩
  apply d.inj
  rw [d.frames.action, ← d.proj ha, ← d.proj hx]
  exact h.comm hx

/-! ## Full homogeneous solutions from past data -/

variable {s : Song θ}

theorem Venue.unst_eq (v : τ.Venue h) (hr : θ.frost < r)
    (hs : τ.Flows s) (hd : s.drive = 0) (hk : τ.Remembers r s) :
    τ.unst r (τ.slice 0 s) = s := by
  let X := τ.flowSpace true univ ⊓ (LinearMap.ker Song.drive ⊓
    (Green.past_valid (p := stGauge θ θ.floor) st_valid (r * τ.P)).dom.comap τ.slices)
  refine Green.factorOn_apply X (τ.slice 0) LinearMap.id ?_ ⟨hs, hd, hk⟩
  rintro t ⟨f, e, k⟩ g
  exact v.zero f e ((v.ancient hr).unique k (v.homogeneous f e)
    ((slices_zero ..).trans g))

structure Extends (τ : Take θ) (r : ℝ) (x : State θ) (s : Song θ) : Prop where
  flows : τ.Flows s
  drive : s.drive = 0
  slice : τ.slice 0 s = x
  remembers : τ.Remembers r s

theorem Extends.eq_unst (e : τ.Extends r x s) (v : τ.Venue h) (hr : θ.frost < r) :
    s = τ.unst r x := by
  rw [← e.slice]
  exact (v.unst_eq hr e.flows e.drive e.remembers).symm

theorem Venue.unst (v : τ.Venue h) (hr : θ.frost < r) (hx : x ∈ τ.Un r) :
    τ.Extends r x (τ.unst r x) := by
  obtain ⟨y, hy, g, rfl⟩ := (Green.mem_past st_valid).mp hx
  have ok (i) : (stGauge θ θ.floor).mem (y i) := by
    obtain hi|hi := le_total i 0
    · obtain ⟨_, hy⟩ := hy; exact ⟨_, hy.2 i hi⟩
    · induction i, hi using Int.leInduction with
      | base => exact Green.past_mem st_valid hx
      | succ _ _ h =>
        rw [Green.homogeneous_iff.mp g]
        obtain ⟨_, hA⟩ := v.A_bound v.floor
        obtain ⟨_, h⟩ := h; exact ⟨_, hA.2 h⟩
  obtain ⟨s, f, e, h⟩ := v.through v.floor .zero ok (fun i => by
    rw [map_zero, map_zero, add_zero]; exact Green.homogeneous_iff.mp g i)
  subst y
  have ext : τ.Extends r (τ.slices s 0) s := ⟨f, e, (slices_zero ..).symm, hy⟩
  rwa [← ext.eq_unst v hr]

theorem Deck.extends_slow (d : τ.Deck r f) (a : V n) :
    τ.Extends r (f.emb a) (τ.slow r f a) :=
  d.ready.unst d.rate (d.emb _)

theorem Deck.slow_injective (d : τ.Deck r f) :
    Function.Injective (τ.slow r f) :=
  fun _ _ h => d.inj (by rw [← (d.extends_slow _).slice, ← (d.extends_slow _).slice, h])

omit [Green.Cold] [Green.Dichotomy] [StateAPI] in
theorem Extends.spool (e : τ.Extends r x s) : τ.Spool s.tape :=
  by simp [e.drive]; exact .zero

omit [Green.Cold] [Green.Dichotomy] in
theorem Extends.next (e : τ.Extends r x s) (v : τ.Venue h) :
    τ.Extends r (τ.A x) (Song.shift τ.P 1 s) := by
  have eq := Green.homogeneous_iff.mp (v.homogeneous e.flows e.drive)
  refine ⟨v.shift e.flows _, by simp [e.drive], ?_, ?_⟩
  · rw [← slices_zero, v.slices_shift e.flows e.spool, Green.advance_apply, eq,
        slices_zero, e.slice]
  unfold Remembers
  rw [v.slices_shift e.flows e.spool]
  obtain ⟨_, hA⟩ := v.A_bound v.floor
  obtain ⟨_, hk⟩ := e.remembers
  refine ⟨_, mul_nonneg hA.1 hk.1, fun i hi => ?_⟩
  rw [Green.advance_apply, eq, mul_assoc]
  exact hA.2 (hk.2 i hi)

theorem Deck.slow_next (d : τ.Deck r f) (a : V n) :
    Song.shift τ.P 1 (τ.slow r f a) = τ.slow r f (f.action a) := by
  have e := (d.extends_slow a).next d.ready
  rw [← d.frames.action] at e
  exact e.eq_unst d.ready d.rate

theorem Deck.slow_shift (d : τ.Deck r f) (a : V n) (i : ℤ) :
    Song.shift τ.P i (τ.slow r f a) = τ.slow r f ((f.action ^ i) a) := by
  induction i using Int.induction_on with
  | zero => rw [Song.shift_zero, zpow_zero]; rfl
  | succ _ ih =>
    rw [add_comm, ← Song.shift_shift, ih, d.slow_next, zpow_add, zpow_one]
    rfl
  | pred k ih =>
    have e : f.action ^ (-k : ℤ) = f.action * f.action ^ (-(k:ℤ) - 1) := by
      rw [show f.action ^ (-k : ℤ) = f.action ^ (1 + (-(k:ℤ) - 1)) by
        rw [add_comm, sub_add_cancel], zpow_add, zpow_one]
    rw [e, LinearEquiv.mul_apply, ← d.slow_next] at ih
    have h := congrArg (Song.shift τ.P (-1)) ih
    rw [Song.shift_shift, Song.shift_shift, neg_add_cancel, Song.shift_zero, add_comm] at h
    exact h

theorem Deck.slow_slice (d : τ.Deck r f) (a : V n) (i : ℤ) :
    τ.slices (τ.slow r f a) i = f.emb ((f.action ^ i) a) := by
  have e := d.extends_slow a
  rw [← (d.extends_slow ((f.action ^ i) a)).slice, ← d.slow_shift,
      d.ready.slice_shift e.flows e.spool, zero_add]
  rfl

theorem Deck.slow_eq (d : τ.Deck r f) (hs : τ.Flows s)
    (hd : s.drive = 0) (hk : τ.Remembers r s) :
    s = τ.slow r f (f.get (τ.slice 0 s)) := by
  change s = τ.unst r (f.emb _)
  rw [d.frames.emb_get (hk.un d.ready hs hd), d.ready.unst_eq d.rate hs hd hk]

theorem Deck.plays_slow [TransportAPI] (d : τ.Deck r f) (a : V n) :
    τ.Plays (τ.slow r f a) := by
  have e := d.extends_slow a
  obtain ⟨_, c⟩ := d.cost d.ready
  refine ⟨e.flows, ?_⟩
  rw [e.slice]
  exact ⟨_, st_down (c.emb.2 le_rfl) (by unfold Turf.mid; upar at d.ready.valid.tower)⟩

/-! ## After a pulse -/

namespace Deck

section Cue

variable [MotionAPI] {w : Drive}

theorem slow_cue (d : τ.Deck r f) (hw : τ.Heard r w) (he : w.Early) :
    τ.slow r f (τ.cue r f w) = τ.ret w - τ.green r w := by
  have g := d.ready.green d.rate d.gap hw
  have p := d.ready.playedBack d.ready.high hw.admit he
  symm
  refine d.slow_eq ((τ.flowSpace true univ).sub_mem p.flows g.plays.1)
    (by rw [map_sub, p.drive, g.drive, sub_self]) ?_
  unfold Remembers
  rw [map_sub]
  exact (Green.past_valid st_valid _).sub_mem (p.remembers (θ.floor_le.trans θ.mid_le) _)
    g.keeps.remembers

theorem cue_shift (d : τ.Deck r f) (hw : τ.Heard r w) (he : w.Early) (i : ℤ) :
    τ.cue r f (Drive.shift τ.P i w) = (f.action ^ i) (τ.cue r f w) := by
  apply d.slow_injective
  rw [d.slow_cue (hw.shift i) (he.shift _ i), ← d.slow_shift,
      d.slow_cue hw he, map_sub,
      (d.ready.playedBack d.ready.high hw.admit he).shift, d.ready.green_shift d.rate d.gap hw]

omit [Green.Cold] [Green.Dichotomy] in
theorem green_stable (d : τ.Deck r f) (hw : τ.Heard r w) (ha : w.Mute (Ici 0)) :
    τ.slice 0 (τ.green r w) ∈ Green.Stable (stGauge θ θ.floor) τ.A (r * τ.P) := by
  have g := d.ready.green d.rate d.gap hw
  have hp : τ.Spool (τ.green r w).tape := by rw [Song.tape, g.drive]; exact hw.spool
  have e (k : ℕ) : τ.slices (τ.green r w) k = (τ.A ^ k) (τ.slice 0 (τ.green r w)) := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [pow_succ', Nat.cast_succ, d.ready.recurrence g.plays.1 hp, g.drive, hk,
          d.ready.mute_kick (ha.shift ?_), add_zero]
      · rfl
      · exact fun _ ht => mem_Ici.mpr (add_nonneg ht.1
          (mul_nonneg (by positivity) d.ready.pos.le))
  obtain ⟨_, h⟩ := g.keeps
  exact (Green.mem_stable st_valid).mpr ⟨_, fun k => by rw [← e]; exact Green.full_at h k⟩

omit [Green.Cold] [Green.Dichotomy] in
theorem cue_after_zero (d : τ.Deck r f) (hw : τ.Heard r w)
    (ha : w.Mute (Ici 0)) :
    τ.cue r f w = f.get (τ.slice 0 (τ.ret w)) := by
  change f.get (τ.slice 0 (τ.ret w - τ.green r w)) = _
  rw [map_sub, map_sub, d.frames.kill _ (d.green_stable hw ha), sub_zero]

theorem cue_after (d : τ.Deck r f) (hw : τ.Heard r w) (he : w.Early)
    (i : ℤ) (ha : w.Mute (Ici (i * τ.P))) :
    (f.action ^ i) (τ.cue r f w) = f.get (τ.slices (τ.ret w) i) := by
  have p := d.ready.playedBack d.ready.high hw.admit he
  have hp : τ.Spool (τ.ret w).tape := by rw [Song.tape, p.drive]; exact hw.spool
  rw [← d.cue_shift hw he, d.cue_after_zero (hw.shift i) (ha.shift ?_),
      ← p.shift, d.ready.slice_shift p.flows hp, zero_add]
  · rfl
  · exact fun _ ht => mem_Ici.mpr (le_add_of_nonneg_left ht)

omit [MotionAPI] [Green.Cold] [Green.Dichotomy] in
theorem cue_before_zero (d : τ.Deck r f) (hw : τ.Heard r w)
    (ha : w.Mute (Iic 0)) :
    τ.cue r f w = -f.get (τ.slice 0 (τ.green r w)) := by
  have p := d.ready.playedBack d.ready.high hw.admit ha.early
  change f.get (τ.slice 0 (τ.ret w - τ.green r w)) = _
  rw [map_sub, (p.zero _ ha).1, zero_sub, map_neg]

end Cue

/-! ## Consistency in a gap -/

variable {t : ℝ}

theorem slow_same (d : τ.Deck r f) (e : τ.Deck t f) (le : r ≤ t) :
    τ.slow t f = τ.slow r f := by
  refine LinearMap.ext fun a => ?_
  have p := e.extends_slow a
  change _ = τ.unst r (f.emb a)
  rw [← p.slice, d.ready.unst_eq d.rate p.flows p.drive (p.remembers.mono d.ready le)]

variable [MotionAPI] {w : Drive}

theorem green_same (d : τ.Deck r f) (e : τ.Deck t f) (le : r ≤ t)
    (hr : τ.Heard r w) (ht : τ.Heard t w) : τ.green t w = τ.green r w := by
  have p := d.ready.green d.rate d.gap hr
  have q := e.ready.green e.rate e.gap ht
  let s := τ.green t w - τ.green r w
  have hs : τ.Flows s := (τ.flowSpace true univ).sub_mem q.plays.1 p.plays.1
  have hz : s.drive = 0 := by rw [map_sub, q.drive, p.drive, sub_self]
  have hm : τ.Remembers r s := by
    unfold Remembers
    rw [map_sub]
    exact (Green.past_valid st_valid _).sub_mem (q.keeps.remembers.mono d.ready le)
      p.keeps.remembers
  have hx : τ.slice 0 s ∈ Green.Stable (stGauge θ θ.floor) τ.A (t * τ.P) := by
    obtain ⟨A, a⟩ := q.keeps
    obtain ⟨B, b⟩ := p.keeps
    rw [← slices_zero]
    refine (Green.mem_stable st_valid).mpr ⟨A + B, fun k => ?_⟩
    rw [← Green.forward_zero (d.ready.homogeneous hs hz), map_sub, Pi.sub_apply, add_mul]
    exact st_valid.sub (Green.full_at a _) (st_valid.mono (Green.full_at b _)
      (mul_le_mul_of_nonneg_left (Green.w_future
        (mul_le_mul_of_nonneg_right le d.ready.pos.le) (by positivity)) b.1))
  exact sub_eq_zero.mp (show s = 0 by rw [d.slow_eq hs hz hm, e.frames.kill _ hx, map_zero])

theorem cue_same (d : τ.Deck r f) (e : τ.Deck t f) (le : r ≤ t)
    (hr : τ.Heard r w) (ht : τ.Heard t w) : τ.cue t f w = τ.cue r f w := by
  change f.get (τ.slice 0 (τ.ret w - τ.green t w)) = f.get (τ.slice 0 (τ.ret w - τ.green r w))
  rw [d.green_same e le hr ht]

end Deck

end Take

/-! ## Repetition -/

namespace Take

@[expose] def encore (f : Green.Frame (State θ) n) (k : ℕ) : Green.Frame (State θ) n :=
  { f with action := f.action ^ k }

variable [Tracks] {τ σ : Take θ} {k : ℕ}

namespace Reprise

variable {r : ℝ} {s : Song θ}

private theorem samples (h : τ.Reprise σ k)
    (e : ∀ t, σ.slice t s = τ.slice t s) (i : ℤ) :
    σ.slices s i = τ.slices s (i * k) := by
  rw [slices_apply, slices_apply, e, h.period, Int.cast_mul, Int.cast_natCast, mul_assoc]

private theorem weight (h : τ.Reprise σ k) (r : ℝ) (i : ℤ) :
    Green.weight (r * σ.P) i = Green.weight (r * τ.P) (i * k) := by
  rw [Green.weight, Green.weight, h.period, Int.cast_mul, Int.cast_natCast, mul_assoc,
      mul_left_comm r]

theorem plays (h : τ.Reprise σ k) (hs : τ.Plays s)
    (hp : s.tape = 0) (hr : s.rates = 0) : σ.Plays s :=
  let ⟨f, e⟩ := h.accel hs.1 hp hr
  ⟨f, by rw [e]; exact hs.2⟩

theorem extended (h : τ.Reprise σ k) {x : State θ} (p : τ.Extends r x s) :
    σ.Extends r x s := by
  obtain ⟨f, e⟩ := h.accel p.flows (by simp [p.drive]) (by simp [p.drive])
  obtain ⟨_, m, b⟩ := p.remembers
  refine ⟨f, p.drive, (e 0).trans p.slice, _, m, fun i hi => ?_⟩
  rw [h.weight, h.samples e]
  exact b _ (mul_nonpos_of_nonpos_of_nonneg (mem_Iic.mp hi) (Int.natCast_nonneg _))

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [RepriseAPI]
  {f : Green.Frame (State θ) n}

omit [Green.Cold] [Green.Dichotomy] [StateAPI] in
theorem gap (h : τ.Reprise σ k) (v : τ.Ready) (v' : σ.Ready)
    (hg : τ.Separated r) : σ.Separated r := by
  change Disjoint (σ.Un r) _
  rw [(h.spaces v v' _).1, (h.spaces v v' _).2]
  exact hg

theorem deck (h : τ.Reprise σ k) (d : τ.Deck r f) (v : σ.Ready) :
    σ.Deck r (encore f k) := by
  obtain ⟨hu, hs⟩ := h.spaces d.ready v r
  refine ⟨v, d.rate, h.gap d.ready v d.gap, d.frames.left, d.frames.range_emb.trans hu.symm,
    fun a => ?_, fun x hx => d.frames.kill x (hs.le hx)⟩
  have e := d.extends_slow a
  obtain ⟨_, e'⟩ := h.accel e.flows (by simp [e.drive]) (by simp [e.drive])
  have g := Green.homogeneous_iff.mp
    (v.homogeneous (h.extended e).flows e.drive) 0
  rw [zero_add, slices_zero, e', e.slice, h.samples e', one_mul, d.slow_slice, zpow_natCast] at g
  exact g

omit [RepriseAPI] in
theorem slow (h : τ.Reprise σ k) (d : τ.Deck r f) (v : σ.Ready) :
    σ.slow r (encore f k) = τ.slow r f :=
  LinearMap.ext fun a => ((h.extended (d.extends_slow a)).eq_unst v d.rate).symm

end Reprise

namespace Reprise

variable [StateAPI] {w : Drive}

theorem ret (h : τ.Reprise σ k) (v : τ.Ready) (v' : σ.Ready)
    (hw : τ.Admit θ.floor w) (he : w.Early) : σ.ret w = τ.ret w := by
  have p := v.playedBack v.floor hw he
  obtain ⟨a, ha⟩ := he
  have hp : (τ.ret w).tape = 0 := by rw [Song.tape, p.drive, ha.1]
  have hr : (τ.ret w).rates = 0 := by rw [Song.rates, p.drive, ha.2.1]
  obtain ⟨f, e⟩ := h.accel p.flows hp hr
  refine (congrArg σ.ret p.drive.symm).trans (v'.ret_eq f ?_)
  obtain ⟨i, hi⟩ := exists_int_lt (a / σ.P)
  refine ⟨i, fun n hn => ?_⟩
  rw [slices_apply, e]
  exact (p.zero _ (ha.mono (Iic_subset_Iic.mpr ((le_div_iff₀ v'.pos).mp
    ((Int.cast_le.mpr hn).trans hi.le))))).1

variable [MotionAPI] [RepriseAPI] {r : ℝ}

theorem green (h : τ.Reprise σ k) (v : τ.Ready) (v' : σ.Ready)
    (hr : θ.frost < r) (hg : τ.Separated r) (hw : τ.Heard r w)
    (hp : w.tape = 0) (ha : w.rates = 0) :
    σ.green r w = τ.green r w := by
  have g := v.green hr hg hw
  rw [← g.drive] at hp ha
  obtain ⟨f, e⟩ := h.accel g.plays.1 hp ha
  obtain ⟨_, m, b⟩ := g.keeps
  refine (congrArg (σ.green r) g.drive.symm).trans
    (v'.green_eq (h.gap v v' hg) f ⟨_, m, fun i _ => ?_⟩)
  rw [h.samples e, h.weight]
  exact b _ trivial

theorem cue {f : Green.Frame (State θ) n} (h : τ.Reprise σ k) (d : τ.Deck r f) (v : σ.Ready)
    (hw : τ.Heard r w) (he : w.Early) :
    σ.cue r (encore f k) w = τ.cue r f w := by
  have p := d.ready.playedBack d.ready.high hw.admit he
  have g := d.ready.green d.rate d.gap hw
  have e := h.ret d.ready v (hw.admit.down (θ.floor_le.trans θ.mid_le)) he
  obtain ⟨_, hp, ha, _⟩ := he
  have e' := h.green d.ready v d.rate d.gap hw hp ha
  change f.get (σ.slice 0 (σ.ret w - σ.green r w)) =
    f.get (τ.slice 0 (τ.ret w - τ.green r w))
  have z : (τ.ret w - τ.green r w).drive = 0 := by rw [map_sub, p.drive, g.drive, sub_self]
  rw [e, e', (h.accel ((τ.flowSpace true univ).sub_mem p.flows g.plays.1)
    (by rw [Song.tape, z, map_zero]) (by rw [Song.rates, z, map_zero])).2]

end Reprise

end Take

end Stab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
