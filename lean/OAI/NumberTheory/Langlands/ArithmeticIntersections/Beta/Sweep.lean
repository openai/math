module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Blade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RampHit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Quotients

/-!
# Profiles for a whole-tape ramp
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open Mixed Arith

variable {p : Nat.Primes} {a : Params p} {R : Arith}

/-- Parameters for the whole-tape profile of mixed:whole,
through level `T`. For the full ramp take `T = 1/γ` where
`γ > 0` is less than `b.r.b / b.r.a`. -/
structure Sweep (a : Params p) where
  b : Blade p
  fits : b.Fits a
  γ : ℝ
  nonneg : 0 ≤ γ
  T : ℝ
  pos : 0 < T

namespace Sweep
variable (q : Sweep a)

def base (u : ℝ) := Real.toNNReal (1 - q.γ * u) • q.b.r.A

def leg (k : ℤ) := q.b.r.leg p k (q.b.color k)

/-- Full profile. -/
def whole (k : ℤ) (u : ℝ) := q.base u + q.leg k u

def density (u : ℝ) :=
  max (1 - q.γ * u) 0 * q.b.r.A.mass +
    max (q.b.r.a - q.b.r.b * u) 0 * q.b.r.area

lemma base_anti : Antitone q.base := by
  intro i j h x
  simp only [base, Profile.smul_apply, Real.coe_toNNReal']
  exact mul_le_mul_of_nonneg_right (max_le_max (by gcongr; exact q.nonneg) le_rfl)
    (q.b.r.A.nonneg x)

lemma leg_anti (k) : Antitone (q.leg k) :=
  q.fits.fits.leg_antitone k _

lemma whole_anti (k) : Antitone (q.whole k) :=
  fun _ _ h => add_le_add (q.base_anti h) (q.leg_anti k h)

lemma base_le {t} (ht : 0 ≤ t) : q.base t ≤ q.b.r.A := by
  simpa [base] using q.base_anti ht

lemma base_step (t) : (q.base t).Step :=
  q.fits.fits.step.smul _

lemma density_continuous : Continuous q.density := by
  unfold density
  fun_prop

/-! ## Sweep by slices -/

def request (t : ℝ) : Request q.b.F :=
  { q.b.r with A := q.base t, b := q.b.r.b * t }

def Live (t : ℝ) := 0 < t ∧ q.b.r.b * t ≤ q.b.r.a

lemma request_fits {t} (h : q.Live t) : (q.request t).Fits p q.b.width :=
  ⟨q.base_step t, mul_pos q.fits.fits.slope h.1, h.2,
   q.fits.fits.len, q.fits.fits.short, lt_of_le_of_lt
     (add_le_add (Profile.mass_le_mass (q.base_le h.1.le)) le_rfl) q.fits.fits.slack⟩

open Classical in
def slice (k : ℤ) (t u : ℝ) :=
  if q.Live t then q.base t + q.leg k u else q.base t

lemma slice_le_whole (k) {t u} (h : u ≤ t) : q.slice k t u ≤ q.whole k u := by
  rw [slice, whole]
  split
  · exact add_le_add (q.base_anti h) le_rfl
  · exact (q.base_anti h).trans le_self_add

lemma slice_end (k) {t} (h : 0 < t) : q.slice k t t = q.whole k t := by
  rw [slice, whole]
  split
  · rfl
  next hn =>
    have hl : q.b.r.a ≤ q.b.r.b * t := le_of_not_ge (fun k => hn ⟨h,k⟩)
    have : q.leg k t = 0 := by
      ext x
      simp [leg, Request.leg, Profile.colored, Profile.coe_bar, max_eq_right (sub_nonpos.mpr hl)]
    rw [this, add_zero]

lemma slice_anti (k) {s t u v} (hp : 0 < s) (h : s ≤ t) (l : u ≤ v) :
    q.slice k t v ≤ q.slice k s u := by
  rw [slice, slice]
  split
  next ht =>
    have hs : q.Live s := ⟨hp,(mul_le_mul_of_nonneg_left h q.fits.fits.slope.le).trans ht.2⟩
    rw [ite_eq_left hs]
    exact add_le_add (q.base_anti h) (q.leg_anti k l)
  split
  · exact (q.base_anti h).trans le_self_add
  · exact q.base_anti h

/-! ## Flags at level parameter u / T -/

section
variable (s : Spindle R)

abbrev X := s.X q.b.width

abbrev slot := s.slot q.b.width q.b.F

/-- Use only `.level`, not `.mass` here. -/
def bulk (k : ℤ) : LayerRamp (q.X s) :=
  ⟨0,fun r => q.slot s (q.whole k (r * q.T))⟩

def low (t : ℝ) : LayerRamp (q.X s) :=
  ⟨R.rank (q.slot s (q.base t)).obj, fun _ => q.slot s (q.base t)⟩

open Classical in
def layer (k : ℤ) (t : ℝ) : LayerRamp (q.X s) :=
  if q.Live t then (s.target q.b.width p (q.request t)).ramp k (q.b.color k) else q.low s t

lemma layer_level (k t r) :
    (q.layer s k t).level r = q.slot s (q.slice k t (r * t)) := by
  rw [layer, slice]
  split
  · change q.slot s ((q.request t).level p k (q.b.color k) r) = _
    simp only [Request.level, leg, Request.leg, request, mul_assoc, mul_comm t r]
  · rfl

lemma low_good (t) : (q.low s t).Good :=
  ⟨fun _ _ _ _ _ => le_rfl, 0, fun _ _ => by rw [mul_zero, add_zero]; rfl⟩

end

variable {s : Spindle R} {A} (hs : s.Valid A Set.univ 1)
include hs

lemma rank_pos : 0 < (q.X s).rank :=
  hs.rank_pos q.fits.fits

lemma layer_good (k t) : (q.layer s k t).Good := by
  rw [layer]
  split
  · exact (hs.target_good trivial (q.request_fits ‹_›)).ramp ..
  · exact q.low_good ..

lemma mono : Monotone (q.slot s) :=
  ((hs.holds q.fits.fits.width_pos.le).active trivial).mono

lemma rational (k u) : (q.X s).Rational (q.slot s (q.whole k u)) :=
  hs.step_rational q.fits.fits.width_pos.le trivial ((q.base_step _).add (q.b.r.leg_step ..))

lemma whole_rank (k) {u} (hu : 0 ≤ u) :
    R.rank (q.slot s (q.whole k u)).obj = q.density u := by
  have hw := (hs.holds q.fits.fits.width_pos.le).active (F := q.b.F) trivial
  have hh : (q.whole k u).mass < _ :=
    lt_of_le_of_lt (Profile.mass_le_mass (add_le_add (q.base_le hu) le_rfl))
      (q.fits.fits.level_mass_lt k (q.b.color k) hu)
  rw [slot, hw.slot_rank, one_mul, min_eq_right hh.le]
  rw [density, whole, Profile.mass_add, leg, q.fits.fits.leg_mass, base,
    Profile.mass_smul, Real.coe_toNNReal']

end Sweep
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
