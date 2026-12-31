module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinFar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Spin.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Meshwork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeWhirl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinSampling
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Nonlinear spin averaging via vacancies

Reflecting proof. This is the main argument for `SpinLaw`, leaving
the snapshot (the concrete motion through the lattice) for later.

* `strings`: modified input; scale packets by an amplitude,
  and rotate (including phase correction for the winding).
  `Player`: basic hypotheses to have such inputs admissible.
* `Probe`: admissible observable. We will want its behavior
  on turning the packets in some sectors (`score`).
  We'll show it's insensitive to turning in nearly axial wings
  (little change *even with varying plates*: telescope).
* `Chorus`: these hypotheses plus snapshot property.
  With vacancy modifications, on the inner core and even though
  it may not be axial at all, we can simulate rotations by
  shifting the lattice: the observable plays under rotation
  (at an index i, we need to shift that index along as well
  if it's in the core). Thus the observable is actually
  rotation-independent at a fixed index off the core.
* `project`: interpolate back from vacant inputs.
  The observable has this same behavior up to any desired price,
  where the price also determines the vacancy location.
  Get inclination estimate on changes, and actual play with
  rotation in non-axial windows. In particular, for scalar
  observables we get independence of turning entire sectors.
* `Chorus.axial`, `.slow`, `.tipped`: apply with all sectors
  and equivariance.
* `Chorus.vanish`: apply to the scalar "work against a sector's
  packets," then use reciprocity (gradient closure) on slices
  parameterized by amplitude and angle there, for torque cancellation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

namespace Spin

variable [Request] [Design] [Block] [Loom]

/-- Change just the packets. -/
def setX (v : Boat) (X : Bank) : Boat := {v with x := X}

structure Tuned (a : Dose) : Prop where
  lifts : Lifts a
  price : Price (-5) a
  primary : a 0 = 1

theorem Tuned.one : Tuned 1 where
  lifts := .const 1
  price _ := Price.one.mono (by norm_num)
  primary := rfl

variable [Loft] [Vapor]

/-- The inputs we'll sample. -/
def strings (x : Sh) (a φ : Dose) : Boat :=
  setX x.day (fun i => a i • Sheaf.turn (Loft.wind i) (φ i) (x.X i))

private theorem strings_ext (x : Sh) (a φ ψ : Dose)
    (h : ∀ i, Sheaf.turn (Loft.wind i) (φ i) (x.X i) =
      Sheaf.turn (Loft.wind i) (ψ i) (x.X i)) :
    strings x a φ = strings x a ψ :=
  congrArg (setX x.day) (funext fun i => congrArg (a i • ·) (h i))

def stand (φ : Dose) : Tray :=
  fun i => (Loft.tray i).rotate (KS3.az (φ i))

structure Player (x : Sh) : Prop where
  base : Fair x.day x.lam Loft.tray
  filled (i) : x.day.grid.u i ≠ 0
  size : Price (-c 40) x.X
  tip : Tipped (-c 40) x.X

section
variable {x : Sh} (h : Player x)
include h

theorem Player.primary [LoftLaws] {a : Dose} (ha : Tuned a) (φ) :
    (strings x a φ).x 0 = x.day.x 0 := by
  have tip := h.tip 0
  rw [LoftLaws.tilt_zero, Sheaf.tilt_zero_iff] at tip
  change a 0 • Sheaf.turn _ _ _ = _
  rw [ha.primary, one_smul, tip]
  rfl

/-- To check the aperture with changed packets. -/
theorem Player.seat {X : Bank} {ψ}
    (hf : Bank.Fits (stand ψ) false 1.1 X)
    (hp : Price (-Jj) X) (he : X 0 = x.day.x 0) :
    Fair (setX x.day X) x.lam (stand ψ) := by
  obtain ⟨d, r, b, o, g⟩ := h.base
  exact {
    deck := { d with
      valid := fun i hi => (d.valid i hi).rotate _
      full := fun i => (d.full i).rotate _
      drop := fun i => (d.drop i).rotate _
      fits := hf
      absent := fun i hi => (h.filled i hi).elim
      x_price := hp.mono (by price []) }
    ridge := { r with
      size := hp
      near := by
        obtain ⟨φ, hφ⟩ := r.near
        refine ⟨φ, ?_⟩
        change Price _ (X 0 - _)
        rwa [he] }
    cabin := ⟨b.1, hp.mono (by price []), b.2.2⟩
    occ := o
    axial := g }

variable [FitTheory]

theorem Player.plain (i) : Sheaf.Plain (x.X i) := h.base.deck.plain.site i

/-- Small additional angles do not require moving the plate. -/
theorem Player.retune [KPolarAPI] (i) {φ ψ} (hp : Price 20 (φ - ψ)) :
    Sheaf.Fits ((Loft.tray i).rotate (KS3.az ψ)) false 1.1
      (Sheaf.turn (Loft.wind i) φ (x.X i)) := by
  have buf := h.base.deck.buffered i (h.filled i)
  have id : φ = ψ + (φ - ψ) := by ring
  rw [id, Sheaf.orbit_add]
  apply Sheaf.Fits.act _ buf
  apply ((h.base.deck.fits.site i).retain buf).near
  rw [← azimuth_zero]
  exact (azimuth_high (by norm_num) (by simpa using hp.high (by norm_num : (10:ℝ)<20))).price

variable [LoftLaws]

private theorem Player.joint_packet {A R : Type} [Reps A R] {i : A → Site}
    (hi : Lifts i) {a φ : A → K} (ha : Lifts a) (hl : Lifts φ) :
    Sheaf.Joint (fun z => a z • Sheaf.turn (Loft.wind (i z)) (φ z) (x.X (i z))) Set.univ := by
  have d := h.base.deck.fits.lifts.bySite.compJ hi (fun _ _ => trivial)
  exact (d.act (KS3.lifts_az.comp hl (fun _ _ => trivial))
    (hl.smul (LoftLaws.wind_lifts.comp hi (fun _ _ => trivial)))).smulJ ha

theorem Player.fair_near [KPolarAPI] {a} (ha : Tuned a)
    {φ ψ} (hl : Lifts φ) (hp : Price 20 (φ - ψ)) :
    Fair (strings x a φ) x.lam (stand ψ) := by
  apply h.seat _ _ (h.primary ha φ)
  · exact ⟨fun i => (h.retune i (hp i)).smul (a i),
      (h.joint_packet .id ha.lifts hl).mono (fun _ hz => ⟨trivial, hz⟩)⟩
  · intro i
    exact ((ha.price i).smul (Sheaf.price_act (h.size i) _ _)).mono (by price [])

theorem Player.fair [KPolarAPI] {a} (ha : Tuned a) {φ} (hl : Lifts φ) :
    Fair (strings x a φ) x.lam (stand φ) :=
  h.fair_near ha hl (by rw [sub_self]; exact .zero)

theorem Player.joint {a φ : K → Dose} (ha : Lifts (Function.uncurry a))
    (hl : Lifts (Function.uncurry φ)) :
    Boat.Joint (fun t => strings x (a t) (φ t)) Set.univ where
  speed := .const _
  grid := ⟨h.base.deck.reg.lifts_q.comp (.snd .id) (fun _ _ => trivial),
    h.base.deck.reg.lifts_u.comp (.snd .id) (fun _ _ => trivial)⟩
  x := (h.joint_packet (.snd .id) ha hl).comp
    (.pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id)))
    (fun _ hz => ⟨trivial, hz.2⟩)

theorem Player.move [KPolarAPI] {a φ : K → Dose} (ha : Arc a) (hl : Arc φ)
    (hp : ∀ t ∈ delta, Price (c 41) (φ t - φ 0)) :
    Boat.Move (fun t => strings x (a t) (φ t)) where
  speed := .const _
  grid := .const _
  x i := (ha i).gsmul ((h.plain i).orbit_arc (hl i)
    (fun _ ht => (hp _ ht i).high (by price [])) (LoftLaws.wind_price i) (by price []))

end

/-! ## Period -/

omit [Loft] [Vapor] [Loom] in
private theorem az_period {n} (hn : IntK n) : KS3.az (4*K.pi*n) = 1 := by
  let u : KS2 := ⟨arr3 0 0 1, by simp [arr3, dotProduct, Fin.sum_univ_succ]⟩
  rw [← KS3.exp_az, show 4*K.pi*n/2 = n*(2*K.pi) by ring]
  change KS3.exp (_ • u.1) = _
  rw [← KS3.polar_exp]
  have hc : K.cos (n*(2*K.pi)) = 1 := by simpa using congrArg KC.re (KC.phase_int_mul_two_pi hn)
  have hs : K.sin (n*(2*K.pi)) = 0 := by simpa using congrArg KC.im (KC.phase_int_mul_two_pi hn)
  apply KS3.ext_xyz_z
  · rw [KS3.xyz_polar, hs, zero_smul, KS3.xyz_one]
  · rw [KS3.z_polar, hc, KS3.z_one]

omit [Loft] [Vapor] in
private theorem int_dot {u v : Word} (hu : IntWord u) (hv : IntWord v) :
    IntK (u ⬝ᵥ v) :=
  Finset.sum_induction _ IntK (fun _ _ => IntK.add) .zero (fun i _ => (hu i).mul (hv i))

variable [FitTheory]

theorem Player.period [LoftLaws] {x : Sh} (h : Player x) (i) {n} (hn : IntK n) (θ) :
    Sheaf.turn (Loft.wind i) (θ + 4*K.pi*n) (x.X i) = Sheaf.turn (Loft.wind i) θ (x.X i) := by
  have ht : IntK 2 := one_add_one_eq_two (R := K) ▸ IntK.one.add IntK.one
  have hw : IntWord (Loft.wind i) := fun j => by
    simpa only [div_mul_cancel₀ _ (two_ne_zero : (2:K) ≠ 0)] using (LoftLaws.wind_even i j).mul ht
  rw [Sheaf.orbit_add]
  congr 1
  rw [Sheaf.turn, az_period hn, Sheaf.act_one]
  funext w
  by_cases he : x.X i w = 0
  · rw [he, smul_zero]
  rw [smul_dotProduct, smul_eq_mul, show 4*K.pi*n*(Loft.wind i ⬝ᵥ w) =
    (2*n*(Loft.wind i ⬝ᵥ w)) * (2*K.pi) by ring,
    KC.phase_int_mul_two_pi ((ht.mul hn).mul (int_dot hw ((h.plain i).short he).int)), one_smul]

/-! ## Global rotations -/

omit [Loft] [Vapor] [FitTheory] in
theorem act_sub (r φ) (x y : Sheaf) :
    Sheaf.act r φ (x - y) = Sheaf.act r φ x - Sheaf.act r φ y :=
  eq_sub_iff_add_eq.mpr (by rw [← Sheaf.act_add, sub_add_cancel])

omit [Vapor] in
theorem Fair.phase {v lam plate} (h : Fair v lam plate) (φ) :
    Fair (v.phase φ) lam plate := by
  have packet : (v.phase φ).x = v.x.act 1 φ := (Bank.act_one ..).symm
  refine ⟨h.deck.phase φ, { h.ridge with size := ?_, near := ?_ }, ?_, h.occ, h.axial⟩
  · rw [packet]
    exact Bank.price_act h.ridge.size _ _
  · obtain ⟨ψ, hp⟩ := h.ridge.near
    rw [← Sheaf.act_one] at hp
    refine ⟨φ 0 + ψ, ?_⟩
    rw [← Sheaf.act_one, packet]
    change Price _ (Sheaf.act 1 (φ 0) (v.x 0) - _)
    simpa only [act_sub, Sheaf.act_act, mul_one] using Sheaf.price_act hp 1 (φ 0)
  · refine ⟨h.cabin.1, ?_, h.cabin.2.2⟩
    rw [packet]
    exact Bank.price_act h.cabin.2.1 _ _

variable [LoftLaws] [KPolarAPI]

def twine (θ : K) : Phase :=
  ⟨fun i => θ • Loft.wind i, .smul (.const θ) LoftLaws.wind_lifts⟩

omit [KPolarAPI] [Vapor] in
theorem spiral (θ) (X : Bank) (i) :
    (X.rotate θ).phase (twine θ) i = Sheaf.turn (Loft.wind i) θ (X i) := by
  rw [← Bank.act_one, Bank.rotate, Bank.act_act, add_zero, one_mul]
  rfl

omit [KPolarAPI] in
theorem strings_const (x) (θ) :
    strings x 1 (fun _ => θ) = (x.day.rotate θ).phase (twine θ) :=
  Boat.ext rfl rfl (funext fun i => (one_smul K _).trans (spiral θ (x.day.x) i).symm)

theorem Player.rotate {x} (h : Player x) (θ) :
    ∃ plate, Fair (x.day.rotate θ) x.lam plate := by
  have g := (h.fair Tuned.one (.const θ)).phase (-(twine θ))
  rw [strings_const] at g
  have undo (v : Boat) (φ) : (v.phase φ).phase (-φ) = v := by
    refine Boat.ext rfl rfl ?_
    change (v.x.phase _).phase _ = _
    rw [← Bank.act_one, ← Bank.act_one, Bank.act_act, neg_add_cancel, mul_one, Bank.act_id]
  rw [undo] at g
  exact ⟨_, g⟩

theorem Player.spin {x Y} (h : Player x) (y : Feature Y) (θ i) :
    Y (strings x 1 (fun _ => θ)) x.lam i =
      Sheaf.turn (Loft.wind i) θ (Y x.day x.lam i) := by
  obtain ⟨_, b⟩ := h.rotate θ
  rw [strings_const, y.phase b (b.phase _), y.rotate h.base h.rotate, spiral]

theorem Player.read {x Y} (h : Player x) (y : Readout Y) (θ n) :
    Y (strings x 1 (fun _ => θ)) x.lam (KS2.rotate (KS3.az θ) n) =
      Y x.day x.lam n := by
  obtain ⟨_, b⟩ := h.rotate θ
  rw [strings_const, y.phase b (b.phase _), y.rotate h.base h.rotate]

end Spin

namespace Spin
open Angle
open scoped Classical

/-! ## A common interface for observables -/

variable [Request] [Design] [Block] [Loom]

def shade (E : Site → Prop) (θ : K) : Dose :=
  fun i => if E i then θ else 0

def volume (E : Site → Prop) (s : K) : Dose :=
  fun i => if E i then s else 1

theorem lifts_shade {E} (h : Patch Set.univ E) (θ) : Lifts (shade E θ) :=
  h.ite (.const _) (.const _)

theorem lifts_volume {E} (h : Patch Set.univ E) (s) : Lifts (volume E s) :=
  h.ite (.const _) (.const _)

theorem volume_one (E) : volume E 1 = 1 :=
  funext fun _ => ite_self _

theorem volume_price (E) {s} (hs : Price (-1) s) : Price (-1) (volume E s) := by
  intro i
  unfold volume
  split
  exact hs
  exact Price.one.mono (by norm_num)

theorem tuned_volume {E} (h : Patch Set.univ E) (he : ¬ E 0) {s} (hs : Price (-1) s) :
    Tuned (volume E s) where
  lifts := lifts_volume h _
  primary := ite_eq_right he
  price := (volume_price E hs).mono (by norm_num)

variable [Loft]

abbrev Obs := Boat → Dose → Dose

structure Probe (E : Site → Prop) (p : ℝ) (P : Obs) : Prop where
  size {v lam plate} : Fair v lam plate → Price p (P v lam)
  arc {V : K → Boat} {lam : K → Dose} {plate} :
    Boat.Move V → Arc lam → (∀ t ∈ delta, Fair (V t) (lam t) plate) →
    Arc (fun t => P (V t) (lam t))
  lifts {V : K → Boat} {lam} :
    Boat.Joint V Set.univ → (∀ t, ∃ plate, Fair (V t) lam plate) →
    ∀ i, Lifts (fun t => P (V t) lam i)
  reindex {v w lam plate plate'} {e : Site ≃ Site} :
    Fair v lam plate → Fair w (lam ∘ e) plate' → Boat.Reindex e v w →
    (∀ i, E (e i) ↔ E i) →
    ∀ i, P w (lam ∘ e) i = P v lam (e i)
  ghost {v w lam lam' plate plate'} :
    Fair v lam plate → Fair w lam' plate' → Boat.Flux v w →
    (∀ i, v.x i ≠ 0 → lam' i = lam i) → P w lam' = P v lam

variable [Vapor]

def sample (P : Obs) (x : Sh) (a φ : Dose) : Dose :=
  P (strings x a φ) x.lam

def score (P : Obs) (x : Sh) (a : Dose) (E : Site → Prop) (θ : K) : Dose :=
  sample P x a (shade E θ)

variable [FitTheory] [LoftLaws] {P : Obs} {x : Sh}

theorem score_period (h : Player x) (a E i θ n) (hn : IntK n) :
    score P x a E (θ + 4*K.pi*n) i = score P x a E θ i := by
  suffices strings x a (shade E (θ + 4*K.pi*n)) = strings x a (shade E θ) by
    rw [score, score, sample, sample, this]
  apply strings_ext
  intro j
  unfold shade
  split
  · exact h.period j hn θ
  · rfl

namespace Probe

variable [KPolarAPI] {E D : Site → Prop} {p : ℝ}
  (f : Probe E p P) (h : Player x)
include f h

theorem sample_lifts {a} (ha : Tuned a) {φ : K → Dose}
    (hl : Lifts (Function.uncurry φ)) (i) :
    Lifts (fun t => sample P x a (φ t) i) :=
  f.lifts (h.joint (ha.lifts.comp (.snd .id) (fun _ _ => trivial)) hl)
    (fun t => ⟨_, h.fair ha (hl.comp (.pair (.const t) .id) (fun _ _ => trivial))⟩) i

theorem sample_arc {a φ : K → Dose}
    (ha : Arc a) (ht : ∀ t ∈ delta, Tuned (a t))
    (hb : Arc φ) (hl : ∀ t ∈ delta, Lifts (φ t))
    (hp : ∀ t ∈ delta, Price (c 41) (φ t - φ 0)) :
    Arc (fun t => sample P x (a t) (φ t)) :=
  f.arc (h.move ha hb hp) (.const _) (fun t hz =>
    h.fair_near (ht _ hz) (hl _ hz) ((hp t hz).mono (by price [])))

theorem score_lifts {a} (ha : Tuned a) (hd : Patch Set.univ D) (i) :
    Lifts (fun θ => score P x a D θ i) :=
  f.sample_lifts h ha
    ((hd.comp (.snd .id) (fun _ _ => trivial)).ite (.fst .id) (.const _)) i

theorem score_arc {a} (ha : Tuned a) (hd : Patch Set.univ D) (i θ) :
    Arc (fun z => score P x a D (θ + mon (0.004 * Jj) * z) i) := by
  unfold score
  refine f.sample_arc h (.const _) (fun _ _ => ha) ?_
    (fun _ _ => lifts_shade hd _) ?_ i
  · intro j
    unfold shade
    by_cases hj : D j
    · simpa only [ite_eq_left hj] using (Arc.const θ).add ((Arc.const _).mul .id)
    · simp only [ite_eq_right hj]
      exact .const _
  · intro z hz j
    simp only [Pi.sub_apply, shade, mul_zero, add_zero]
    split
    · rw [add_sub_cancel_left]
      zprice [hz]
    · rw [sub_self]
      exact Price.zero

/-! ## Insensitivity to turning nearly axial packets

We gain the small factor from the packet difference. To apply an
arc bound, we have to join inputs within a common plate, so first
we do a small step. The aperture has plenty of room in packet
amplitude, so in fact there's a bonus which pays even for telescoping
around the orbit.
-/

variable [ArcTheory]

private theorem step {a φ ψ} (ha : Tuned a) {M : ℝ} (hM : 0 ≤ M)
    (hl : Lifts φ) (hl' : Lifts ψ)
    (hp : Price 20 (φ - ψ))
    (ht : ∀ i, φ i ≠ ψ i → Price (M - 0.5 * Jj) (Loft.tilt i))
    (i) :
    Price (p + (M+23)) (sample P x a φ i - sample P x a ψ i) := by
  let X := (strings x a φ).x
  let Y := (strings x a ψ).x
  let k := M + 23
  have hXY : Price (-Jj + k) (X - Y) := by
    intro j
    change Price _ (a j • Sheaf.turn _ (φ j) _ - a j • Sheaf.turn _ (ψ j) _)
    by_cases e : φ j = ψ j
    · rw [e, sub_self]
      exact Price.zero
    rw [← smul_sub, ← sub_sub_sub_cancel_right _ _ (x.X j)]
    obtain ⟨_, u, id⟩ := (h.tip j (φ j)).sub (h.tip j (ψ j))
    rw [id]
    exact ((ha.price j).smul ((ht j e).smul u)).mono (by unfold k; price [])
  let V (t : K) := setX x.day (Y + (t / mon k) • (X - Y))
  have hv : Boat.Move V :=
    ⟨.const _, .const _, (Arc.const _).gadd (by
      simp only [div_eq_mul_inv]
      exact (Arc.id.mul (.const _)).gsmul (.const _))⟩
  have ok (t) (hz : t ∈ delta) : Fair (V t) x.lam (stand ψ) := by
    have g := h.fair ha hl'
    apply h.seat
    · exact g.deck.fits.add
        (((h.fair_near ha hl hp).deck.fits.sub g.deck.fits).smul _)
    · have hz' : Price (-k) (t / mon k) := by zprice [hz]
      exact g.ridge.size.add ((hz'.smul hXY).mono (by price []))
    · change Y 0 + (_ : K) • (X 0 - Y 0) = _
      have hx : X 0 = _ := h.primary ha φ
      have hy : Y 0 = _ := h.primary ha ψ
      rw [hx, hy, sub_self, smul_zero, add_zero]
  have g := (f.arc hv (.const _) ok i).price_sub
    (fun _ hz => f.size (ok _ hz) i)
    (show mon k ∈ delta by unfold k; zprice [hM]) zero_mem_delta
    (show Price k _ by rw [sub_zero]; exact .mon k)
  simp only [V, div_self (mon_pos _).ne', zero_div, one_smul, zero_smul,
    add_zero, add_sub_cancel] at g
  exact g

private theorem chain {a φ ψ} (ha : Tuned a) {M : ℝ} (hM : 0 ≤ M)
    (hl : Lifts φ) (hl' : Lifts ψ) (hp : Price 0 (φ - ψ))
    (ht : ∀ i, φ i ≠ ψ i → Price (M - 0.5 * Jj) (Loft.tilt i)) (i) :
    Price (p + M) (sample P x a φ i - sample P x a ψ i) := by
  let n := K.floor (mon (-21))
  have hn : ExactPrice (-21) n := Sampling.tick_floor (by norm_num)
  let z (t : K) := ψ + (t * n⁻¹) • (φ - ψ)
  have lz (t) : Lifts (z t) := hl'.add (.smul (.const (t*n⁻¹)) (hl.sub hl'))
  have lg : Lifts (fun t => sample P x a (z t) i) :=
    f.sample_lifts h ha (φ := z)
      ((hl'.comp (.snd .id) (fun _ _ => trivial)).add
        (((LiftsOn.id.fst).mul (.const n⁻¹)).smul
          ((hl.sub hl').comp (.snd .id) (fun _ _ => trivial)))) i
  have next (t) : Price (p + (M+23))
      (sample P x a (z (t+1)) i - sample P x a (z t) i) := by
    apply f.step h ha hM (lz _) (lz _)
    · simp only [z, add_mul, one_mul, add_smul, add_sub_add_left_eq_sub, add_sub_cancel_left]
      have hh : Price 21 n⁻¹ := by zprice [hn]
      exact (hh.smul hp).mono (by norm_num)
    · intro j hj
      apply ht
      intro e
      apply hj
      simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, e, sub_self, smul_zero]
  have g := Sampling.telescope (by norm_num : (0:ℝ) < 23) (lg.mono (Set.subset_univ _))
    (fun t _ _ => next t) (show IntK n from .floor _) (by zprice [hn])
  simpa only [z, zero_mul, mul_inv_cancel₀ hn.ne_zero, one_smul, zero_smul,
    add_zero, add_sub_cancel, ← add_assoc, add_sub_cancel_right] using g

/-- Disregard rotation on the wings. -/
theorem wing {a} (ha : Tuned a) {M : ℝ} (hM : 0 ≤ M)
    (he : Patch Set.univ E) (hd : Patch Set.univ D) (sub : ∀ {j}, D j → E j)
    (ht : ∀ j, E j → ¬ D j → Price (M - 0.5 * Jj) (Loft.tilt j)) (θ i) :
    Price (p+M) (score P x a E θ i - score P x a D θ i) := by
  let y := θ / (4*K.pi)
  let b := 4*K.pi * (y - y.floor)
  have pb : Price 0 b := by unfold b; zprice [floor_err y]
  have e : θ = b + 4*K.pi*y.floor := by
    unfold b
    rw [mul_sub, sub_add_cancel]
    exact (mul_div_cancel₀ _ (by zprice [])).symm
  rw [e, score_period h _ _ _ _ _ (.floor _), score_period h _ _ _ _ _ (.floor _)]
  apply f.chain h ha hM (lifts_shade he b) (lifts_shade hd b)
  · intro j
    simp only [Pi.sub_apply, shade]
    split_ifs <;> zprice [pb]
  · intro j hj
    simp only [shade] at hj
    split_ifs at hj with u v v
    · exact (hj rfl).elim
    · exact ht _ u v
    · exact (u (sub v)).elim
    · exact (hj rfl).elim

end Probe

end Spin

namespace Spin
open Angle Motif
open scoped Classical

/-! ## The snapshot condition and interpolation out of vacancies -/

variable [Request] [Design] [Block] [Loom] [Script]

def sockets (E : Site → Prop) (s : K) (m : Dose) : Dose :=
  fun i => if E i then s * m i else 1

abbrev Vacancy.dials {E M} (v : Vacancy E M) (s : K) : Dose :=
  sockets E s v.mask

theorem Theater.zero {E} (h : Theater E) : ¬ E 0 :=
  fun h' => h.ne h' rfl

theorem Theater.sockets {E} (h : Theater E) {s} (hs : Price (-1) s)
    {m} (hl : Lifts m) (hp : Price (-4) m) :
    Tuned (sockets E s m) where
  lifts := h.patch.ite
    ((LiftsOn.const _).mul (hl.mono (Set.subset_univ _))) (.const _)
  price i := by
    unfold Spin.sockets
    split
    · exact (hs.mul (hp i)).mono (by norm_num)
    · exact Price.one.mono (by norm_num)
  primary := ite_eq_right h.zero

theorem Vacancy.tuned {E M} (v : Vacancy E M) (e : Theater E) {s} (hs : Price (-1) s) :
    Tuned (v.dials s) :=
  e.sockets hs v.lifts (v.price.mono (by norm_num))

variable [Loft] [Vapor]

abbrev Vacancy.showing {E M} (v : Vacancy E M) (P : Obs) (x : Sh) (s : K) :=
  score P x (v.dials s) v.core

/-- Slow play with rotation on a moving core.
The probe index may be on the moving core or may stay fixed. -/
structure Shown {E M} (v : Vacancy E M) (B : K → Dose) : Prop where
  fixed {i} : ¬ v.core i → ∀ θ,
    Plays slowRate (fun n => B (θ - turnStep * n) i)
  moved {i} : v.core i → v.live i → ∀ θ,
    Plays slowRate (fun n => B (θ - turnStep * n) (i.offset n))

/-- Information obtained later, at slowly playing station inputs. -/
structure Chorus (x : Sh) : Prop extends Player x where
  taper (i : Site) :
    PriceTilt (-c 70) (Script.t i) (Loft.tilt i) ∧
    PriceTilt (-c 70) (Loft.tilt i) (Script.t i)
  offset {i n} : Loft.tilt i ≠ 0 → IntK n → High (-slowRate) n →
    (i.offset n : K) = (i : K) + n
  snapshot {E M s p P} : Theater E → Price (-1) s → Probe E p P →
    ∀ (v : Vacancy E M), Shown v (v.showing P x s)

namespace Chorus

variable {E : Site → Prop} {P : Obs} {x : Sh} {s : K} {p M : ℝ}
  (h : Chorus x)
include h

private theorem tilt {i} (g : Price M (Script.t i)) :
    Price (M - c 70) (Loft.tilt i) := by
  obtain ⟨_, a, e⟩ := (h.taper i).1
  rw [e]
  exact g.mul a

private theorem wing {i} (g : High (M + c 70) (Loft.tilt i)) :
    High M (Script.t i) := by
  obtain ⟨_, a, e⟩ := (h.taper i).2
  rw [e]
  simpa only [add_neg_cancel_right, smul_eq_mul] using g.mul_price a

variable [FitTheory] [LoftLaws] [KPolarAPI] [ArcTheory]
  (f : Probe E p P) (e : Theater E) (hs : Price (-1) s)
include f e hs

private theorem steady [SpinFar] (v : Vacancy E M) {i} (hi : ¬ v.core i) :
    ∀ θ, v.showing P x s θ i = v.showing P x s 0 i :=
  SpinFar.one (f.score_lifts h.toPlayer (v.tuned e hs) v.patch i)
    (score_period h.toPlayer _ _ _)
    (f.score_arc h.toPlayer (v.tuned e hs) v.patch i)
    (fun θ => ((h.snapshot e hs f v).fixed hi θ).weaken (by price []))

private theorem cost (hM : 0 < M) (v : Vacancy E M) (θ i) :
    Price (p+M) (score P x (v.dials s) E θ i - v.showing P x s θ i) := by
  refine f.wing h.toPlayer (v.tuned e hs) hM.le e.patch v.patch v.sub ?_ θ i
  intro j je jc
  apply (h.tilt (M := M) (by
    by_contra hp
    exact jc (v.deep je hp).1)).mono
  price []

variable [ScriptOK] [GridLaw] [ElemTheory]

/-- Interpolate, replacing the node values by the vacancies (no
rotation on the wings there). -/
private theorem project (hM : 0 < M) :
    ∃ (N : ℕ) (w : Fin N → K) (v : Fin N → Vacancy E M),
      ∀ θ i, Price (p+M)
        (score P x (volume E s) E θ i - ∑ k, w k * (v k).showing P x s θ i) := by
  obtain ⟨N, hN⟩ := exists_nat_gt M
  obtain ⟨w, hw, _, hw'⟩ := Sampling.newton (r := 2) (by norm_num)
    (.mon 2) (Price.mon 2).neg N
  obtain ⟨m, hp, hl, hv⟩ := vacancies e hM N
  choose v hv using hv
  refine ⟨N, w, v, fun θ i => ?_⟩
  let a (z : K) := sockets E s (fun j => 1 - (z * (mon 2)⁻¹ + 1) * m j)
  have start : a (-(mon 2)) = volume E s := by
    funext
    simp only [a, neg_mul, mul_inv_cancel₀ (mon_pos _).ne', neg_add_cancel,
      zero_mul, sub_zero, sockets, volume, mul_one]
  have node (k : Fin N) : a (mon 2 * k.val) = (v k).dials s := by
    rw [Vacancy.dials, hv]
    unfold a
    rw [mul_comm (mon 2), mul_assoc, mul_inv_cancel₀ (mon_pos _).ne', mul_one]
  have ok (z) (hz : z ∈ delta) : Tuned (a z) :=
    e.sockets hs ((LiftsOn.const _).sub ((LiftsOn.const _).mul hl))
      (fun j => by zprice [hp j, hz])
  have motion : Arc a := by
    intro j
    unfold a sockets
    by_cases hj : E j
    · simp only [ite_eq_left hj]
      exact (Arc.const _).mul ((Arc.const _).sub
        (((Arc.id.mul (.const _)).add (.const _)).mul (.const _)))
    · simp only [ite_eq_right hj]
      exact .const _
  have l := lifts_shade e.patch θ
  have bound := hw' (fun z => score P x (a z) E θ i) p
    (f.sample_arc h.toPlayer motion ok (.const _) (fun _ _ => l)
      (fun _ _ => by rw [sub_self]; exact .zero) i)
    (fun _ hz => f.size (h.fair (ok _ (hz.high (by norm_num))) l) i)
  simp only [start, node] at bound
  rw [← sub_add_sub_cancel _ (∑ k, w k * score P x ((v k).dials s) E θ i)]
  refine (bound.mono (by linarith only [hN])).add ?_
  rw [← Finset.sum_sub_distrib]
  refine Price.sum fun k _ => ?_
  rw [← mul_sub]
  simpa only [zero_add] using (hw k).mul (h.cost f e hs hM (v k) θ i)

/-- On a nonzero-tilt window we can interpolate with arbitrary
accuracy and get slow play under rotation. -/
theorem moving [PlayLaw] {i} (hi : E i) (ht : Loft.tilt i ≠ 0) (θ) :
    Plays slowRate
      (fun n => score P x (volume E s) E (θ - turnStep * n) (i.offset n)) := by
  apply Plays.of_approx (by price [])
  intro r
  obtain ⟨q, hq⟩ := exists_exact ht
  let z := max (q + c 70 + 1) (max 1 (r-p))
  have miss : ¬ Price z (Script.t i) := fun hz =>
    hq.low ((h.tilt hz).high (by unfold z; price []))
  obtain ⟨N, w, v, b⟩ := h.project f e hs (show 0 < z by unfold z; price [])
  have pl (k) := (h.snapshot e hs f (v k)).moved
    ((v k).deep hi miss).1 ((v k).deep hi miss).2 θ
  exact ⟨_, Plays.sum (fun k _ => (Plays.const (w k)).mul (pl k)),
    fun _ _ _ => (b _ _).mono (by unfold z; price [])⟩

variable [SpinFar]

private theorem still (hM : 0 < M) {i} (hi : ∀ v : Vacancy E M, ¬ v.core i) (θ) :
    Price (p + M)
      (score P x (volume E s) E θ i - score P x (volume E s) E 0 i) := by
  obtain ⟨N, w, v, b⟩ := h.project f e hs hM
  have b' := b θ i
  simp only [fun k => h.steady f e hs (v k) (hi _) θ] at b'
  simpa only [sub_sub_sub_cancel_right] using b'.sub (b 0 i)

/-- Angle independence at the stationary primary. -/
theorem anchor (θ) :
    score P x (volume E s) E θ 0 = score P x (volume E s) E 0 0 := by
  apply eq_of_price
  intro r
  exact (h.still f e hs (show 0 < max 1 (r-p) by price [])
    (fun v c => e.zero (v.sub c)) θ).mono (by price [])

/-- Insensitivity at a site of small tilt: put the vacancies so the
site is on a stationary wing whenever interpolation is needed. -/
theorem inclination (θ i) :
    PriceTilt (p - 0.001 * Jj) (Loft.tilt i)
      (score P x (volume E s) E θ i - score P x (volume E s) E 0 i) := by
  have cost {q} (g : Price q (Loft.tilt i)) :
      Price (p - 0.001 * Jj + q)
        (score P x (volume E s) E θ i - score P x (volume E s) E 0 i) := by
    rcases le_or_gt q (0.001 * Jj) with l|l
    · have bd (t) := f.size (h.fair (tuned_volume e.patch e.zero hs) (lifts_shade e.patch t)) i
      exact ((bd θ).sub (bd 0)).mono (by price [l])
    · have t := h.wing (M := q - 0.001 * Jj) (g.high (by price []))
      exact (h.still f e hs (sub_pos.mpr l) (fun v c => v.low c t) θ).mono (by price [])
  by_cases hi : Loft.tilt i = 0
  · rw [hi, priceTilt_zero_iff, sub_eq_zero]
    apply eq_of_price
    intro q
    exact (cost (q := q + 0.001 * Jj - p) (by rw [hi]; exact .zero)).mono (by price [])
  · rw [priceTilt_iff hi]
    obtain ⟨q, hq⟩ := exists_exact hi
    exact (hq.inv.price.smul (cost hq.price)).mono (by price [])

end Chorus

end Spin

/-! ## Consequences for the station laws -/

section Coordinates
variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  {p : ℝ} {s : K}

omit [Arcs A] in
private theorem tiltPi {I : Type} {x : I → A} (g : ∀ i, PriceTilt p s (x i)) :
    PriceTilt p s x := by
  choose y h e using g
  exact ⟨y, h, funext e⟩

variable [Cart A]

private theorem tiltCoord {x : A} (g : ∀ i, PriceTilt p s (Cart.coord x i)) :
    PriceTilt p s x := by
  obtain ⟨y, h, e⟩ := tiltPi g
  refine ⟨Cart.coord.symm y, Cart.price_iff.mpr ?_, Cart.coord.injective ?_⟩
  · rwa [LinearEquiv.apply_symm_apply]
  · rwa [map_smul, LinearEquiv.apply_symm_apply]

private theorem playsCoord {f : K → A}
    (g : ∀ i, Plays p (fun n => Cart.coord (f n) i)) : Plays p f := by
  obtain ⟨z, h, e⟩ := Plays.of_apply g
  refine ⟨fun t => Cart.coord.symm (z t), Cart.arc_iff.mpr ?_, fun n hn hh => ?_⟩
  · simp only [LinearEquiv.apply_symm_apply]
    exact h
  · beta_reduce
    rw [e n hn hh, LinearEquiv.symm_apply_apply]

end Coordinates

namespace Spin

variable [Request] [Design] [Block] [Loom] [Loft]

private theorem Readout.probe {Y p} (y : Readout Y) (b : Bound p Y) (n) (E) :
    Probe E p (fun v l _ => Y v l n) where
  size g _ := b g n
  arc a c g _ := y.arc a c g n
  lifts a g _ := y.lifts a g n
  reindex a c g _ _ := congrFun (y.reindex a c g) n
  ghost a c g l := by rw [y.ghost a c g l]

private theorem Feature.probe {Y p} (y : Feature Y) (b : Bound p Y)
    (w z) (k : Cart.Index Pack.Hel) (E) :
    Probe E p (fun v l i => Cart.coord (Y v l i w z) k) where
  size g i := Cart.price_iff.mp (b g i w z) k
  arc a c g i := Cart.arc_iff.mp (y.arc a c g i w z) k
  lifts {V l} a g i := by
    apply LiftsOn.coord_iff.mp _ k
    by_cases hw : IntWord w
    · exact (y.joint a g).comp (.pair .id (.const (i, w, z))) (fun _ _ => ⟨trivial, hw⟩)
    · apply (LiftsOn.const 0).congr
      intro t _
      obtain ⟨_, d⟩ := g t
      have : Y (V t) l i w = 0 := by
        by_contra h
        exact hw (((y.plain d).site i).short h).int
      exact congrFun this.symm z
  reindex a c g _ i := by rw [y.reindex a c g]
  ghost a c g l := by rw [y.ghost a c g l]

section Global

variable [Vapor] [LoftLaws] {x : Sh}

private theorem Player.unshade (h : Player x) (θ) :
    strings x (volume (· ≠ 0) 1) (shade (· ≠ 0) θ) = strings x 1 (fun _ => θ) := by
  rw [volume_one]
  apply strings_ext
  intro i
  by_cases hi : i = 0
  · have tip := h.tip 0
    rw [LoftLaws.tilt_zero, Sheaf.tilt_zero_iff] at tip
    rw [hi, tip, tip]
  · exact congrArg (fun b => Sheaf.turn _ b _) (ite_eq_left hi)

omit [Loft] [Vapor] [Loom] [LoftLaws] in
private theorem unit : Price (-1) (1 : K) := Price.one.mono (by norm_num)

open Motif
variable [Script] [ScriptOK] [GridLaw] [ElemTheory] [ArcTheory] [FitTheory] [KPolarAPI] {p : ℝ}
  (h : Chorus x)
include h

/-- Axiality of scalar readouts (at the stationary primary probe). -/
theorem Chorus.axial [SpinFar] {Y} (y : Readout Y) (b : Bound p Y) :
    KS2.Axial (Y x.day x.lam) := by
  intro θ n
  have e := h.anchor (y.probe b (KS2.rotate (KS3.az θ) n) _) theater_all unit θ
  simp only [score, sample] at e
  rw [h.unshade, h.unshade, h.read y] at e
  have z : strings x 1 (fun _ => 0) = x.day := by
    refine Boat.ext rfl rfl (funext fun i => ?_)
    exact (one_smul K _).trans (Sheaf.orbit_zero _ _)
  rw [z] at e
  exact e.symm

variable {Y : Boat → Dose → Bank} (y : Feature Y) (b : Bound p Y)
include y b

theorem Chorus.tipped [SpinFar] : Tipped (p - 0.001 * Jj) (Y x.day x.lam) := by
  intro i θ
  refine tiltPi (fun w => tiltPi (fun z => tiltCoord (fun k => ?_)))
  have g := h.inclination (y.probe b w z k _) theater_all unit θ i
  simp only [score, sample, h.unshade, h.spin y, Sheaf.orbit_zero] at g
  rw [Pi.sub_apply, Pi.sub_apply, map_sub, Pi.sub_apply]
  exact g

theorem Chorus.slow [PlayLaw] : SpinSlow (Y x.day x.lam) := by
  intro i hi
  have he : i ≠ 0 := by
    rintro rfl
    exact hi LoftLaws.tilt_zero
  refine Plays.of_apply (fun w => Plays.of_apply (fun z => playsCoord (fun k => ?_)))
  apply (h.moving (y.probe b w z k _) theater_all unit he hi (-i.spin)).congr
  intro n hn hh
  have shift : -i.spin - turnStep * n = -(i.offset n).spin := by
    unfold Site.spin
    rw [h.offset hi hn hh]
    ring
  simp only [score, sample, h.unshade, h.spin y, shift, Site.unturn]

end Global

open scoped Classical
open Angle

/-! ## Sector work -/

private def part (E : Site → Prop) (x : Bank) : Bank :=
  fun i => shade E 1 i • x i

section
variable {E : Site → Prop} (e : Patch Set.univ E)
include e

omit [Loft] in
private theorem joint_part {x : K → Bank} (j : Bank.Joint x Set.univ) :
    Bank.Joint (fun t => part E (x t)) Set.univ :=
  ((lifts_shade e 1).comp (.fst (.snd .id)) (fun _ _ => trivial)).smul j

variable [FitTheory]

omit [Loft] in
private theorem plain_part {x : Bank} (h : Bank.Plain x) :
    Bank.Plain (part E x) where
  lifts := ((lifts_shade e 1).comp (.fst .id) (fun _ _ => trivial)).smul h.lifts
  site i := (h.site i).smul _

variable [Degree.PairTheory]

/-- Pair the feature against packets in the selected sectors. -/
private theorem Feature.work {Y p} (y : Feature Y) (b : Bound p Y) :
    Probe E (p + -Jj - 40 - Jj) (fun v l _ => Bank.costPair l (Y v l) (part E v.x)) where
  size g _ := Bank.price_costPair (y.plain g) (plain_part e g.deck.plain)
    (b g) (fun i => by
      unfold part shade
      split
      · rw [one_smul]
        exact g.ridge.size i
      · rw [zero_smul]
        exact Price.zero) g.occ.lifts (g.occ.high.price.mono (by price []))
  arc a c g _ := Bank.arc_costPair (fun _ ht => y.plain (g _ ht))
    (fun _ ht => plain_part e (g _ ht).deck.plain)
    (y.arc a c g) (fun i => (Arc.const _).gsmul (a.x i))
    (fun _ ht => (g _ ht).occ.lifts) c
  lifts a g _ := by
    choose _ d using g
    exact Bank.liftsOn_costPair (fun t _ => y.plain (d t))
      (fun t _ => plain_part e (d t).deck.plain)
      (y.joint a (fun t => ⟨_, d t⟩)) (joint_part e a.x)
      ((d 0).occ.lifts.comp (.snd .id) (fun _ _ => trivial))
  reindex {v w lam _ _ σ} a c r s _ := by
    have hy : Y w (lam ∘ σ) = (Y v lam) ∘ σ := funext (y.reindex a c r)
    have hw : part E w.x = part E v.x ∘ σ := funext fun i => by
      simp only [Function.comp_apply, part, shade, s, r.x]
    rw [hy, hw]
    exact Bank.costPair_reindex (y.plain a) (plain_part e a.deck.plain) a.occ.lifts r.lifts
  ghost {v _ _ _ _ _} a c g l := by
    rw [y.ghost a c g l, g.x]
    funext _
    refine integralZ_congr (fun i _ => ?_)
    by_cases hi : v.x i = 0
    · simp only [part, hi, smul_zero, budPair_bilinear.zero_right]
    · rw [l i hi]

end

/-! ## Using reciprocity -/

section
variable [ArcTheory]

omit [Loom] [Loft] in
private theorem cancel_parameter {f g : K → K} (hf : Arc f) (hg : Arc g)
    (e : ∀ t ∈ delta, t * f t = t * g t) {t} (ht : t ∈ delta) :
    f t = g t := by
  by_cases h : t = 0
  · have hd := HasDifZ.id.mul (hf.hasDifZ zero_mem_delta 1)
    have hd' := HasDifZ.id.mul (hg.hasDifZ zero_mem_delta 1)
    simp only [one_mul, zero_mul, add_zero] at hd hd'
    rw [h]
    refine hd'.uniq (hd.congr ?_) |>.symm
    filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)] with t ht using e t ht
  · exact mul_left_cancel₀ h (e t ht)

omit [ArcTheory] [Loft] in
private theorem dif_radial (b : Bank) (t : K) :
    HasDifZ (fun z => z • b) t 1 b := by
  intro p
  refine ⟨0, fun z _ hz => ?_⟩
  beta_reduce
  rw [smul_eq_mul, mul_one, add_smul, add_sub_cancel_left, inv_smul_smul₀ hz, sub_self]
  exact Price.zero

variable {Y : Boat → Dose → Bank}

/-- Shift one of the test arcs in reciprocity. -/
private theorem Closed.shift (c : Closed Y)
    {v : Boat} {lam plate} {X Z : K → Bank} (a : Arc X) (b : Arc Z)
    {t} (ht : t ∈ delta) (e : X t = Z 0)
    (g : ∀ r ∈ delta, Fair (setX v (X r)) lam plate)
    (g' : ∀ r ∈ delta, Fair (setX v (Z r)) lam plate) :
    Bank.costPair lam (difZ (fun r => Y (setX v (X r)) lam) t 1) (difZ Z 0 1) =
    Bank.costPair lam (difZ (fun r => Y (setX v (Z r)) lam) 0 1) (difZ X t 1) := by
  rw [← difZ_line (f := X), ← difZ_line (x := t)]
  have stay : Set.MapsTo (fun r : K => t + r • (1:K)) delta delta := by
    intro r hr
    simpa only [smul_eq_mul, mul_one, mem_delta] using High.add ht hr
  exact c (a.gcomp (.gline ..) stay) b (by simpa using e) (fun _ hr => g _ (stay hr)) g'

omit [ArcTheory] in
private theorem Feature.arc_packet (y : Feature Y)
    {v : Boat} {lam plate} {X : K → Bank} (a : Arc X)
    (g : ∀ r ∈ delta, Fair (setX v (X r)) lam plate) :
    Arc (fun r => Y (setX v (X r)) lam) :=
  y.arc ⟨.const _, .const _, a⟩ (.const _) g

/-- Variation by radial amplitude t and a second parameter u.
If radial work doesn't change in u, tangential work vanishes. -/
private theorem Feature.reciprocity [Degree.PairTheory] [FitTheory]
    (y : Feature Y) (c : Closed Y)
    {v : Boat} {lam plate} {A : Bank} {B : K → Bank} (b : Arc B)
    (plain : ∀ u ∈ delta, Bank.Plain (B u))
    (ok : ∀ t ∈ delta, ∀ u ∈ delta, Fair (setX v (A + t • B u)) lam plate)
    (work : ∀ t ∈ delta, ∀ u ∈ delta,
      Bank.costPair lam (Y (setX v (A + t • B u)) lam) (t • B u) =
      Bank.costPair lam (Y (setX v (A + t • B 0)) lam) (t • B 0))
    {s} (hs : s ∈ delta) :
    Bank.costPair lam (Y (setX v (A + s • B 0)) lam) (s • difZ B 0 1) = 0 := by
  let F (t u : K) := Y (setX v (A + t • B u)) lam
  let d := difZ B 0 1
  let T (t) := Bank.costPair lam (F t 0) (t • d)
  have z := zero_mem_delta
  have lift := (ok 0 z 0 z).occ.lifts
  have pl {t u} (ht : t ∈ delta) (hu : u ∈ delta) : Bank.Plain (F t u) := y.plain (ok _ ht _ hu)
  have ax (u) : Arc (fun t : K => A + t • B u) := (Arc.const _).gadd (Arc.id.gsmul (.const _))
  have ax' (t : K) : Arc (fun u => A + t • B u) :=
    (Arc.const _).gadd ((Arc.const _).gsmul b)
  have af {u} (hu : u ∈ delta) : Arc (fun t => F t u) :=
    y.arc_packet (ax u) (fun _ ht => ok _ ht _ hu)
  have ar {u} (hu : u ∈ delta) : Arc (fun t => Bank.costPair lam (F t u) (B u)) :=
    Bank.arc_costPair (fun _ ht => pl ht hu) (fun _ _ => plain _ hu)
      (af hu) (.const _) (fun _ _ => lift) (.const _)
  have pd (t : K) (_ : t ∈ delta) : Bank.Plain (t • d) :=
    (Bank.solid_plain.dif b plain z).smul t
  have ad : Arc (fun t : K => t • d) := Arc.id.gsmul (.const _)
  have a : Arc T := Bank.arc_costPair (fun _ ht => pl ht z) pd
    (af z) ad (fun _ _ => lift) (.const _)
  change T s = 0
  rw [a.eq_of_difZ_zero _ hs]
  · unfold T
    rw [zero_smul, Bank.costPair_bilinear.zero_right]
  intro t ht
  have dt := Bank.hasDifZ_costPair (fun _ h => pl h z) pd (af z) ad lift ht
  rw [(dif_radial d t).difZ] at dt
  have af' : Arc (F t) := y.arc_packet (ax' t) (ok _ ht)
  have du := Bank.hasDifZ_costPair (fun _ hu => pl ht hu) plain af' b lift z
  have dx := (HasDifZ.const A).add (dif_radial (B 0) t)
  have dx' := (HasDifZ.const A).add ((Bank.solid_plain.hasDifZ b plain z).const_smul t)
  have swap := c.shift (ax 0) (ax' t) ht rfl (fun _ h => ok _ h 0 z) (ok _ ht)
  rw [dx.difZ, dx'.difZ, zero_add, zero_add] at swap
  refine dt.difZ.trans ?_
  rw [swap]
  apply du.uniq
  refine (HasDifZ.const (Bank.costPair lam (F t 0) (B 0))).congr ?_
  filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near z)] with u hu
  exact cancel_parameter (ar z) (ar hu) (fun r hr => by
    rw [← Bank.costPair_bilinear.smul_right, ← Bank.costPair_bilinear.smul_right]
    exact (work r hr u hu).symm) ht

end

/-! ## Sector torque -/

open Motif

variable [Vapor]

private def torque (x : Sh) : Bank :=
  fun i => Sheaf.rTurn axisZ (x.X i) + Sheaf.rPhase (Loft.wind i) (x.X i)

variable [Script] [LoftLaws] [FitTheory] [ArcTheory] [KPolarAPI] [Degree.PairTheory]
  [ScriptOK] [GridLaw] [ElemTheory] [SpinFar]
  {Y : Boat → Dose → Bank} {p : ℝ} {x : Sh}
  (h : Chorus x) (y : Feature Y) (b : Bound p Y) (cY : Closed Y)

include h y b cY

private theorem Chorus.cancel {E} (e : Theater E) :
    Bank.costPair x.lam (Y x.day x.lam) (part E (torque x)) = 0 := by
  let μ := mon (c 41)
  let s := mon 1
  have s0 : s ≠ 0 := (mon_pos _).ne'
  have hs : s ∈ delta := by unfold s; zprice []
  let V (t u : K) := strings x (volume E (t * s⁻¹)) (shade E (u*μ))
  have rise {t} (ht : Price 0 t) : Price (-1) (t * s⁻¹) := by unfold s; zprice [ht]
  have fair {t u} (ht : Price 0 t) (hu : u ∈ delta) : Fair (V t u) x.lam (stand 0) := by
    apply h.fair_near (tuned_volume e.patch e.zero (rise ht)) (lifts_shade e.patch _)
    rw [sub_zero]
    intro i
    unfold shade μ
    split <;> zprice [hu]
  have hit : V s 0 = x.day := by
    unfold V
    rw [mul_inv_cancel₀ s0, volume_one, zero_mul]
    refine Boat.ext rfl rfl (funext fun i => (one_smul K _).trans ?_)
    simp only [shade, ite_self, Sheaf.orbit_zero]
    rfl
  -- Radial form A + t B(u).
  let A : Bank := fun i => if E i then 0 else x.X i
  let B (u : K) : Bank := fun i =>
    if E i then s⁻¹ • Sheaf.turn (Loft.wind i) (u*μ) (x.X i) else 0
  have base (t u) : setX x.day (A + t • B u) = V t u := by
    refine Boat.ext rfl rfl (funext fun i => ?_)
    simp only [V, strings, setX, A, B, Pi.add_apply, Pi.smul_apply, volume, shade]
    split
    · rw [zero_add, mul_smul]
    · rw [smul_zero, add_zero, Sheaf.orbit_zero, one_smul]
  have band (t u) : t • B u = part E (V t u).x := by
    rw [← base]
    funext i
    simp only [setX, part, shade, A, B, Pi.add_apply, Pi.smul_apply]
    split
    · rw [zero_add, one_smul]
    · rw [smul_zero, zero_smul]
  have plain (u) (hu : u ∈ delta) : Bank.Plain (B u) := by
    rw [← one_smul K (B u), band]
    exact plain_part e.patch (fair Price.one hu).deck.plain
  have spin : Arc B := by
    intro i
    unfold B
    split
    · apply (Arc.const _).gsmul
      refine (h.plain i).orbit_arc (Arc.id.mul (.const _)) ?_ (LoftLaws.wind_price i) (by price [])
      intro u hu
      unfold μ
      zprice [hu]
    · exact Arc.const _
  have d : s • difZ B 0 1 = μ • part E (torque x) := by
    funext i
    have d' := (Bank.solid_plain.hasDifZ spin plain zero_mem_delta).apply i
    by_cases hi : E i
    · unfold B at d'
      simp only [ite_eq_left hi] at d'
      have kick : HasDifZ (fun u : K => Sheaf.turn (Loft.wind i) (u*μ) (x.X i)) 0 1
          (μ • torque x i) := by
        rw [torque, show axisZ = arr3 0 0 1 from funext (by intro k; fin_cases k <;> rfl)]
        refine (((h.plain i).rotation.hasDifZ_az (Loft.wind i)).dir_smul μ).congr_line ?_
        exact .of_forall (by simp [Sheaf.turn])
      have dd : difZ B 0 1 i = s⁻¹ • μ • torque x i := d'.uniq (kick.const_smul _)
      rw [Pi.smul_apply, Pi.smul_apply, dd, smul_inv_smul₀ s0, part, shade, ite_eq_left hi, one_smul]
    · have zz : difZ B 0 1 i = 0 :=
        d'.uniq ((HasDifZ.const 0).congr (.of_forall (fun _ => (ite_eq_right hi).symm)))
      simp only [Pi.smul_apply, zz, part, shade, ite_eq_right hi, smul_zero, zero_smul]
  have ok : ∀ t ∈ delta, ∀ u ∈ delta, Fair (setX x.day (A + t • B u)) x.lam (stand 0) :=
    fun t ht u hu => base t u ▸ fair (mem_delta.mp ht).price hu
  have spinOff := y.reciprocity cY spin plain ok (fun t ht u _ => by
    rw [base, base, band, band]
    unfold V
    rw [zero_mul]
    exact h.anchor (y.work e.patch b) e (rise (mem_delta.mp ht).price) (u * μ)) hs
  rw [base, hit, d, Bank.costPair_bilinear.smul_right] at spinOff
  exact (mul_eq_zero.mp spinOff).resolve_left (mon_pos _).ne'

theorem Chorus.vanish (i) (hi : i ≠ 0) :
    (∫ᶻ j, (if Script.lo i ≤ j ∧ (j : K) ≤ Script.hi i then
      budPair (x.lam j) (Y x.day x.lam j)
        (Sheaf.rTurn axisZ (x.X j) + Sheaf.rPhase (Loft.wind j) (x.X j)) else 0) ∂siteZ) = 0 := by
  refine Eq.trans (integralZ_congr ?_) (h.cancel y b cY (theater_one hi))
  intro j _
  simp only [part, shade, torque]
  split
  · rw [one_smul]
  · rw [zero_smul, budPair_bilinear.zero_right]

end Spin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
