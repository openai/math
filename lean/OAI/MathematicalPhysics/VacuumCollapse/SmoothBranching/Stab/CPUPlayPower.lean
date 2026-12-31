module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamModeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationDisplay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock

/-!
# Station response estimates for playback

Here are the performance predicates from ordinary station dynamics that we will
need in the scale arguments. See Cg and Vq.

* We need the *same linear map* on drives to handle many slopes (rates),
  page perturbations and accelerations, pure symmetry modes and disk-local
  forcing. It is `Take.response` from the stable seam theory.
* Slopes are exponent parameters `e` per longitudinal unit; `e * κ` is
  the rate per unit time in the seam.
* We relax the regularity reserve on output as slope increases, but not
  for the **remainder**: we still have high spatial wave order there
  provided the acceleration has extra regularity.
* Budgets need only be witness upper bounds, not best constants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
namespace Take
open scoped Ultra

open EAlg Weyl Set
open scoped FastInstances Weyl.Fast

variable {θ : Turf} (τ : Take θ)

/-- Exponential envelope, with level `l` measured at time zero. -/
def amp (e l : ℝ) (p : ℤ) : ℝ :=
  l * Real.exp (e * τ.rates.κ * (p * τ.P))

/-- Wide slab at period index `p`, in absolute time. -/
def span (p : ℤ) : Set ℝ :=
  Icc ((p - 1 : ℝ) * τ.P) ((p + 2 : ℝ) * τ.P)

abbrev Slope (θ : Turf) (e : ℝ) : Prop := e ∈ Icc (-(θ.α ^ 9)) (θ.B : ℝ)

structure WordLoad (e l : ℝ) (w : ℤ → WOp (Fin 2) (Fin 2)) : Prop where
  depth (p : ℤ) : (w p).depth ≤ θ.B
  norm (p : ℤ) : ‖w p‖ ≤ τ.amp e l p

def Fee (k : ℕ) (e l : ℝ) (f : Ground (Ten ℝ)) : Prop :=
  ∀ p, Ground.Iso k (τ.span p) f (τ.amp e l p)

structure Load (e l : ℝ) (d : Drive) : Prop where
  slope : Slope θ e
  nonneg : 0 ≤ l
  word : ∃ w, τ.WordLoad e l w ∧ d.tape = (τ.wordDrive w).tape
  rates : d.rates = 0
  per : d.force.Per univ
  fee : τ.Fee (θ.S + 1000) e l d.force

@[upar_def] def rating (θ : Turf) (k : ℕ) := θ.S - 901 - 11 * k / 10
@[upar_def] def lead (θ : Turf) := θ.S * 95 / 100

variable [Cusp.Engine] [Tracks]

/-- Guarantees at level `l`. -/
structure PlaysBack (e l : ℝ) (d : Drive) (s : Song θ) : Prop where
  drive : s.drive = d
  spool : τ.Spool d.tape
  tune : τ.TuneOn true univ s
  shift (p : ℤ) : τ.response (Drive.shift τ.P p d) = Song.shift τ.P p s
  u_cd {k} (hk : k ≤ θ.B) (he : e ≤ k) :
    s.u.Class (rating θ k) univ
  u_iso {k} (hk : k ≤ θ.B) (he : e ≤ k) (p) :
    Ground.Iso (rating θ k) (τ.span p) s.u (τ.amp e l p)
  u_bound {k} (hk : k ≤ θ.B) (he : e ≤ k) (p) {x : V 4} (hx : x 0 ∈ τ.span p) :
    jnorm (rating θ k) s.u.uncurry x ≤ τ.amp e l p
  slots_cd : ContDiff ℝ (lead θ) s.slots
  slots_cube (p) :
    Gauge.ofNorm.cube (lead θ) (τ.span p) s.slots (τ.amp e l p)
  slots_bound (p) {t} (ht : t ∈ τ.span p) :
    jnorm (lead θ) s.slots t ≤ τ.amp e l p

/-- Flat-rate eligibility of an acceleration that starts after a seam. -/
structure Pulse (p : ℤ) (f : Ground (Ten ℝ)) : Prop where
  per : f.Per univ
  iso : (Ground.Iso (θ.S + 1000) univ).mem f
  zero ⦃t : ℝ⦄ : t ≤ p * τ.P → f t = 0

structure Power (C : ℝ) : Prop where
  one : 1 ≤ C
  golden : τ.Golden
  image : brightness θ τ.image C
  u_cd : τ.u.Class (rating θ 0) univ
  u_bound (x : V 4) : jnorm (rating θ 0) τ.u.uncurry x ≤ C
  slots_cd : ContDiff ℝ (lead θ) τ.slots
  slots_bound (t) : jnorm (lead θ) τ.slots t ≤ C
  load {e l d} : τ.Load e l d → τ.PlaysBack e (C * l) d (τ.response d)
  high {e l d} : τ.Load e l d → τ.Fee (θ.S + 2 * θ.B) e l d.force →
    ∀ p, Ground.Wave (θ.S + 1.8 * θ.B) (τ.span p)
      (τ.drem (τ.response d)) (τ.amp e (C * l) p)
  echo {e l w} : Slope θ e → τ.WordLoad e l w →
    ∀ s : Song θ, s.drive = τ.wordDrive w → τ.TuneOn true univ s →
      Song.shift τ.P 1 s = (Real.exp (e * τ.rates.κ * τ.P)) • s →
      (Ground.Phase.gauge θ.mid).mem ((τ.drem s).pair 0) →
      τ.response (τ.wordDrive w) = s
  early {p f} : τ.Pulse p f → ∀ t, t ≤ p * τ.P →
    (τ.response (Drive.accel f)).u t = 0 ∧ (τ.response (Drive.accel f)).slots t = 0
  disk {p f g} : τ.Pulse p f → τ.Pulse p g → ∀ r ∈ Icc (0.132:ℝ) 0.1326,
    (∀ t x, rad x ≤ r → f t x = g t x) →
    (∀ t x, rad x ≤ r →
      (τ.response (Drive.accel f)).u t x = (τ.response (Drive.accel g)).u t x) ∧
    (τ.response (Drive.accel f)).slots = (τ.response (Drive.accel g)).slots

end Take
end

section

open Ultra Param

/-- Uniform guarantees on tiny requests. -/
class PowerChannel [Cusp.Engine] [Tracks] [Bench] [Scope] [Venue] [Display] [Stock]
    [Cal.Device] [Cal.Program] : Prop where
  now : ∃ C : Hy ℝ, Std YY C ∧ ∀ q : Hy Req, IsTiny q →
    Ev ((view (factory q) turf).toTake.Power C)

end

namespace Take

open EAlg Weyl Set
open scoped FastInstances Weyl.Fast

variable {θ : Turf} {τ : Take θ} {k : ℕ} {e l m C : ℝ} {p : ℤ}
  {w : ℤ → WOp (Fin 2) (Fin 2)} {f g : Ground (Ten ℝ)} {d : Drive} {s : Song θ}

@[simp] theorem amp_zero (p : ℤ) : τ.amp 0 l p = l := by simp [amp]

@[simp] theorem amp_seam : τ.amp e l 0 = l := by simp [amp]

theorem amp_mul (τ : Take θ) (e c l : ℝ) (p) :
    τ.amp e (c*l) p = c * τ.amp e l p :=
  mul_assoc ..

theorem amp_mono (h : l ≤ m) : τ.amp e l p ≤ τ.amp e m p :=
  mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem amp_nonneg (h : 0 ≤ l) : 0 ≤ τ.amp e l p :=
  mul_nonneg h (Real.exp_pos _).le

theorem WordLoad.mono (h : τ.WordLoad e l w) (hle : l ≤ m) : τ.WordLoad e m w :=
  ⟨h.depth, fun p => (h.norm p).trans (amp_mono hle)⟩

theorem WordLoad.zero (h : 0 ≤ l) : τ.WordLoad e l 0 where
  depth := by simp
  norm := by intro; rw [Pi.zero_apply, norm_zero]; exact amp_nonneg h

theorem WordLoad.nonneg (h : τ.WordLoad e l w) : 0 ≤ l :=
  (norm_nonneg _).trans ((h.norm 0).trans_eq amp_seam)

theorem Fee.nonneg (h : τ.Fee k e l f) : 0 ≤ l :=
  (Ground.Iso_valid.nonneg (h 0)).trans_eq amp_seam

theorem Fee.zero (h : 0 ≤ l) : τ.Fee k e l 0 :=
  fun _ => Ground.Iso_valid.zero_of_nonneg (amp_nonneg h)

theorem Fee.flat (τ : Take θ) (h : Ground.Iso k univ f l) : τ.Fee k 0 l f := by
  intro
  rw [amp_zero]
  exact Ground.Iso_mono h (subset_univ _)

theorem Fee.mono (h : τ.Fee k e l f) (hle : l ≤ m) : τ.Fee k e m f :=
  fun p => Ground.Iso_valid.mono (h p) (amp_mono hle)

theorem Load.mono (h : τ.Load e l d) (hle : l ≤ m) : τ.Load e m d :=
  let ⟨_, hw, ht⟩ := h.word
  ⟨h.slope, h.nonneg.trans hle, ⟨_, hw.mono hle, ht⟩, h.rates, h.per, h.fee.mono hle⟩

theorem Load.word_accel (he : Slope θ e) (hw : τ.WordLoad e l w)
    (hp : f.Per univ) (hf : τ.Fee (θ.S + 1000) e l f) :
    τ.Load e l (τ.wordDrive w + Drive.accel f) where
  slope := he
  nonneg := hw.nonneg
  word := ⟨_, hw, by simp⟩
  rates := by simp [wordDrive_apply]
  per := by simpa only [map_add, wordDrive_apply, Drive.force_signal,
    Drive.force_accel, zero_add] using hp
  fee := by simpa only [map_add, wordDrive_apply, Drive.force_signal,
    Drive.force_accel, zero_add] using hf

theorem Load.wordDrive (he : Slope θ e) (hw : τ.WordLoad e l w) :
    τ.Load e l (τ.wordDrive w) :=
  ⟨he, hw.nonneg, ⟨_, hw, rfl⟩, rfl, fun _ _ _ _ => rfl, Fee.zero hw.nonneg⟩

theorem Load.accel (he : Slope θ e) (hp : f.Per univ) (hf : τ.Fee (θ.S + 1000) e l f) :
    τ.Load e l (Drive.accel f) := by
  simpa only [map_zero, zero_add] using Load.word_accel he (WordLoad.zero hf.nonneg) hp hf

theorem Pulse.sub (hf : τ.Pulse p f) (hg : τ.Pulse p g) : τ.Pulse p (f - g) where
  per t ht x n := congrArg₂ (· - ·) (hf.per t ht x n) (hg.per t ht x n)
  iso := Ground.Iso_valid.sub_mem hf.iso hg.iso
  zero _ h := by rw [Pi.sub_apply, hf.zero h, hg.zero h, sub_self]

theorem Slope.zero : Slope θ 0 := ⟨by unfold Turf.α; exact neg_nonpos.mpr (by positivity), by positivity⟩

theorem Pulse.load (hf : τ.Pulse p f) : ∃ l, τ.Load 0 l (Drive.accel f) :=
  let ⟨_, h⟩ := hf.iso
  ⟨_, .accel .zero hf.per (Fee.flat τ h)⟩

variable [Cusp.Engine] [Tracks]

theorem PlaysBack.mono (h : τ.PlaysBack e l d s) (hle : l ≤ m) :
    τ.PlaysBack e m d s :=
  { h with
    u_iso := fun hk he p => Ground.Iso_valid.mono (h.u_iso hk he p) (amp_mono hle)
    u_bound := fun {_} hk he p {_} hx => (h.u_bound hk he p hx).trans (amp_mono hle)
    slots_cube := fun p => (Gauge.ofNorm_valid.cube ..).mono (h.slots_cube p) (amp_mono hle)
    slots_bound := fun p {_} ht => (h.slots_bound p ht).trans (amp_mono hle) }

theorem Power.mono (h : τ.Power C) (hle : C ≤ m) : τ.Power m :=
  { h with
    one := h.one.trans hle
    image := (brightness_valid θ).mono h.image hle
    u_bound := fun x => (h.u_bound x).trans hle
    slots_bound := fun t => (h.slots_bound t).trans hle
    load := fun d => (h.load d).mono (mul_le_mul_of_nonneg_right hle d.nonneg)
    high := fun d hf p => Ground.Wave_valid.mono (h.high d hf p)
      (amp_mono (mul_le_mul_of_nonneg_right hle d.nonneg)) }

theorem Power.iso (h : τ.Power C) : Ground.Iso (θ.S - 100) univ τ.u C := h.image.1

theorem Power.slots (h : τ.Power C) : Gauge.ofNorm.cube θ.pitch univ τ.slots C := h.image.2.1

theorem Power.crown (h : τ.Power C) : Ground.Wave θ.crown univ τ.rem C := h.image.2.2

end Take

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
