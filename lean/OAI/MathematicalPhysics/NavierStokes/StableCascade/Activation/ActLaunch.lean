module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Landing
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Charter
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.VX.License
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientVelocitySpaces
import OAI.Analysis.AsymptoticField.ValuationHistory.Retime

/-!
# Launch vouchers for activation

At a late individual scale. We give conditions on a raw trial
sufficient for the solver requests on both legs:

* `Trial.Forecast` and `Trial.Booked` let us satisfy
  the input bounds for preparation, even for its echo.
  With the landing estimates this provides the seed for the
  second leg.
* The forecast also buys the weather eligibility for that second
  leg; if conditions are sharper, we can also afford the special
  response requests there.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Chamber trial: forecast

A raw activation trial specifies both input and direction,
including slip and mist slots. It has a price regime (precision,
voucher), and a light bit (for special tangent matching).

Here are its weather conditions. Derive global wind and speed
receipts from these. Also clip the low phase to use as data through
preparation; this is useful because the low reading there has
much sharper charges than we need on later legs. There is no
matching requirement between weather phases.
-/

namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade LayerGeneration Main R Chamber Set Cage
open scoped ContDiff FastVector FastVorticity

variable [Scale] [p : Params] {i : ℕ}

/-- Raw trial. -/
structure Trial [Screens] (i : ℕ) where
  x : Inp i
  d : Inp i
  e : R3 → R3
  j : R3 → R3
  mist : Movie
  dmist : Movie
  W : ℝ
  ε : ℝ
  light : Prop

abbrev Env := AmbientField.Raw.WEnv
abbrev lo (x : Env i) : Movie := fun t => x.1.1 t
abbrev hi (x : Env i) : Movie := fun t => x.1.2 t
abbrev ρ (x : Env i) := x.2.1

/-! Regularity of tapes. -/

section
omit [Scale] p

private lemma rate_cad (f : Cad ℝ) {I} : BRCOn f I :=
  ⟨f.continuousOnR, ‖f‖, fun t _ => f.norm_apply_le t⟩

private lemma brc_mul {f g : ℝ → ℝ} {I} (h : BRCOn f I) (k : BRCOn g I) :
    BRCOn (fun t => f t * g t) I :=
  h.bilin k (ContinuousLinearMap.mul ℝ ℝ)

end

lemma Air.cut {f g : Movie} {I} (h : Air i f I) (k : Air i g I) (a : ℝ) :
    Air i (fun t => if t < a then f t else g t) I := by
  have u := rate_cad (Cad.before a (Cad.const 1)) (I := I)
  refine (((h.sub k (period i)).smul_time u (period i)).add k (period i)).congr ?_
  intro t _
  by_cases ht : t < a <;> simp [ht]

private lemma air_cad {r} (hr : 0 < r) (f : Cad (SolG r (AmbientField.P i))) {I} :
    Air i (fun t => ⇑(f t)) I :=
  ⟨(SmTime.ofGev hr 0 f).cxr.mono (subset_univ _), fun t _ => funext (f t).div⟩

lemma air_lo (x : Env i) {I} : Air i (lo x) I :=
  air_cad (scalePower_pos ..) _

lemma air_hi (x : Env i) {I} : Air i (hi x) I :=
  air_cad (scalePower_pos ..) _

private lemma rate_reg (x : Env i) {I} : BRCOn (rate x) I :=
  (rate_cad (Cad.segment 1 (lastTime i) x.2.2)).congr fun t _ =>
    by rw [Cad.segment_apply]; rfl

private lemma speed_reg (x : Env i) {I} : BRCOn (speed x) I :=
  (BRCOn.const 1).add (rate_reg x)

variable [Downbeat]

abbrev fore (i) := Ico (0.18:ℝ) (Downbeat.stop i)
abbrev aft (i) := Ico (Downbeat.stop i) (lastTime i)

private lemma air_read (x : Env i) {I} : Air i (read x) I :=
  Air.cut (air_lo x) (air_hi x) (Downbeat.stop i)

variable [LayerGeneration.Cache] [LayerGeneration.Premiere]

/-- Weather request, base component. -/
structure BaseWind [Cloud] (ε : ℝ) (x : Env i) : Prop where
  low {t} : t ∈ fore i → ∀ k, JetBoundOn k 2 (farRadius i) (lo x t - Cloud.sky i t) univ
    (ε ^ 2000 * incident i t)
  high {t} : t ∈ aft i → ∀ k, JetBoundOn k 2 (shortRadius i) (hi x t - Cloud.sky i t) univ (ε ^ 2000)
  viscosity : |ρ x - 1| ≤ vpow (-0.00108) i
  ticking (t) : |rate x t| ≤ ε ^ 2000

/-- Sharp weather request, directional component. -/
structure DotWind (ε : ℝ) (light : Prop) (d : Env i) : Prop where
  low {t} : t ∈ fore i → ∀ k, JetBoundOn k 2 (farRadius i) (lo d t) univ (big 859.2 i * incident i t)
  high {t} : t ∈ aft i → ∀ k, JetBoundOn k 2 (shortRadius i) (hi d t) univ (big 859.2 i)
  soft {t} : light → t ∈ fore i → t ∈ (score i).deep →
    ∀ k, JetBoundOn k 2 (farRadius i) (lo d t) univ (vpow (-0.00009) i)
  viscosity : |ρ d| ≤ vpow (-0.00108) i
  ticking (t) : |rate d t| ≤ ε ^ 2000

variable [Cloud] [Almanac] [Screens]

namespace Trial

variable (z : Trial i)

-- The no-mist loads, and then all three coefficients.
abbrev dry := load z.x.2
abbrev dry₁ := dload z.x.2 z.d.2

abbrev A := plus z.dry z.mist
abbrev B := plus z.dry₁ z.dmist
abbrev C := ddload z.d.2

abbrev path := Load.path z.A z.B z.C

/-- Clipped low weather. -/
def clip : Movie :=
  fun t => if t < Downbeat.stop i then lo z.x.2 t - Cloud.sky i t else 0

def clip₁ : Movie :=
  fun t => if t < Downbeat.stop i then lo z.d.2 t else 0

/-- Weather and pricing requirements for this trial. Neither slip nor
memory constraint here (those enter the booking). -/
structure Forecast : Prop where
  rail : Rail i z.W z.ε
  wind : BaseWind z.ε z.x.2
  dot : DotWind z.ε z.light z.d.2
  mist : Mist i z.mist
  mist₁ : Mist i z.dmist
  capital : Capital i
  day : Day i

section

omit [LayerGeneration.Cache] [LayerGeneration.Premiere] [Almanac]

lemma speed_A : z.A.σ = speed z.x.2 := add_zero _
lemma visc_A (t) : z.A.ν t = vpow (-2) i * (speed z.x.2 t * ρ z.x.2) := add_zero _

omit [Cloud]

lemma speed_B : z.B.σ = rate z.d.2 := add_zero _
lemma visc_B (t) :
    z.B.ν t = vpow (-2) i * (speed z.x.2 t * ρ z.d.2 + rate z.d.2 t * ρ z.x.2) :=
  add_zero _

omit [Downbeat]

lemma visc_C (t) : z.C.ν t = vpow (-2) i * (rate z.d.2 t * ρ z.d.2) := rfl

end

omit [LayerGeneration.Cache] [LayerGeneration.Premiere] [Almanac] in
lemma ambient_path (s t) :
    (z.path s).H t = z.A.H t + s • z.B.H t :=
  (congrArg (_ + ·) (smul_zero (s^2) : (s^2) • z.C.H t = 0)).trans (add_zero _)

namespace Forecast

variable {z} (h : z.Forecast)
include h

/-! ### Regularity of clipped and full loads -/

lemma clip_air : Air i z.clip (page i) :=
  Air.cut ((air_lo _).sub (h.day.sky.mono h.capital.page_sub) (period i)) .zero _

lemma air_dry : Air i z.dry.H (life i) :=
  Air.cut (air_read _) h.day.sky _

omit h [LayerGeneration.Cache] [LayerGeneration.Premiere] [Cloud] [Almanac] in
lemma clip_air₁ : Air i z.clip₁ (page i) :=
  Air.cut (air_lo _) .zero _

omit h [LayerGeneration.Cache] [LayerGeneration.Premiere] [Cloud] [Almanac] in
lemma air_dry₁ : Air i z.dry₁.H (life i) :=
  Air.cut (air_read _) .zero _

lemma air : Air i z.A.H (life i) :=
  h.air_dry.add h.mist.toClosedTwo (period i)

lemma air₁ : Air i z.B.H (life i) :=
  (air_dry₁ (z := z)).add h.mist₁.toClosedTwo (period i)

lemma reg : z.A.Reg (AmbientField.P i) (life i) := by
  refine ⟨?_, z.speed_A.symm ▸ speed_reg _, h.air.reg⟩
  rw [funext z.visc_A]
  exact brc_mul (.const _) (brc_mul (speed_reg _) (.const _))

lemma reg₁ : z.B.Reg (AmbientField.P i) (life i) := by
  refine ⟨?_, z.speed_B.symm ▸ rate_reg _, h.air₁.reg⟩
  rw [funext z.visc_B]
  exact brc_mul (.const _) ((brc_mul (speed_reg _) (.const _)).add (brc_mul (rate_reg _) (.const _)))

omit h [Downbeat] [LayerGeneration.Cache] [LayerGeneration.Premiere] [Cloud] [Almanac] in
lemma reg₂ : z.C.Reg (AmbientField.P i) (life i) :=
  ⟨brc_mul (.const _) (brc_mul (rate_reg _) (.const _)), .const 0, .zero⟩

variable [Separated p] [Funded i] {t : ℝ}

/-! ### Prices on auxiliary ambient and actual loading -/

section

omit [Funded i]

lemma clip (ht : t ∈ page i) :
    ∀ k, JetBoundOn k 2 (farRadius i) (z.clip t) univ (z.ε ^ 2000 * incident i t) := by
  intro k
  unfold Trial.clip
  split
  · exact h.wind.low ⟨ht.1, ‹_›⟩ k
  · exact fun _ _ => JetBoundAt.zero.weaken (by bank [h.rail.min, h.capital.incident_min ht])

lemma clip₁ (ht : t ∈ page i) :
    ∀ k, JetBoundOn k 2 (farRadius i) (z.clip₁ t) univ (big 859.2 i * incident i t) := by
  intro k
  unfold Trial.clip₁
  split
  · exact h.dot.low ⟨ht.1, ‹_›⟩ k
  · exact fun _ _ => JetBoundAt.zero.weaken (by bank [h.capital.incident_min ht])

lemma soft (hl : z.light) (ht : t ∈ (score i).deep) :
    ∀ k, JetBoundOn k 2 (farRadius i) (z.clip₁ t) univ (z.ε ^ 2000 * incident i t) := by
  intro k
  unfold Trial.clip₁
  split
  · exact (h.dot.soft hl ⟨(h.capital.deep_sub ht).1, ‹_›⟩ ht k).weaken
      (by bank [h.rail.min, h.capital.deep_min ht])
  · exact fun _ _ => JetBoundAt.zero.weaken (by bank [h.rail.min, h.capital.deep_min ht])

end

lemma dry (ht : t ∈ life i) (k) :
    JetBoundOn k 2 (shortRadius i) (z.dry.H t - Cloud.sky i t) univ (z.ε ^ 2000) ∧
    JetBoundOn k 2 (shortRadius i) (z.dry₁.H t) univ (big 859.2 i) := by
  have base : 0 ≤ z.ε ^ 2000 := pow_nonneg h.rail.positive.le _
  have tangent : 0 ≤ big 859.2 i := (scalePower_pos ..).le
  simp only [Trial.dry, Trial.dry₁, load, dload, Load.H_mk]
  split
  · unfold R.read
    split
    · have ht' : t ∈ fore i := ⟨ht.1, ‹_›⟩
      have cheap := h.capital.incident_le_one ⟨ht.1, ht'.2.le⟩
      exact ⟨((h.wind.low ht' k).shrink short_le).weaken (mul_le_of_le_one_right base cheap),
        ((h.dot.low ht' k).shrink short_le).weaken (mul_le_of_le_one_right tangent cheap)⟩
    · have ht' : t ∈ aft i := ⟨le_of_not_gt ‹_›, ‹_›⟩
      exact ⟨h.wind.high ht' k, h.dot.high ht' k⟩
  · rw [sub_self]
    exact ⟨fun _ _ => JetBoundAt.zero.weaken base, fun _ _ => JetBoundAt.zero.weaken tangent⟩

lemma dawn : Dawn i z.dry := by
  intro t ht
  refine JetBoundOn.sup_le ?_ univ_nonempty
  rw [← sub_add_cancel (z.dry.H t) (Cloud.sky i t)]
  exact ((ordinary (h.dry ht _).1).add (h.day.stock ht)).weaken
    (by bank [h.rail.ceiling, h.rail.positive])

lemma cool (ht : t ∈ life i) :
    JetBoundOn m 1 1 (z.A.H t - Cloud.sky i t) univ (big 930 i)⁻¹ := by
  change JetBoundOn _ _ _ (z.dry.H t + z.mist t - _) _ _
  rw [add_sub_right_comm]
  exact (((ordinary (h.dry ht _).1).order (by decide)).add
    (h.mist.cost _ ht)).weaken (by bank [h.rail.ceiling, h.rail.positive])

lemma breeze (ht : t ∈ life i) :
    JetBoundOn m 1 1 (z.B.H t) univ (big 859.3 i) :=
  (((ordinary (h.dry ht _).2).order (by decide)).add
    (h.mist₁.cost _ ht)).weaken (by bank [])

lemma bill (ht : t ∈ life i) :
    JetBoundOn m 1 1 (z.A.H t) univ (big 511 i) := by
  rw [← sub_add_cancel (z.A.H t) (Cloud.sky i t)]
  exact ((h.cool ht).add ((h.day.stock ht).order (by decide))).weaken (by bank [])

lemma cool_path {s} (hs : |s| ≤ Landing.radius i) (ht : t ∈ life i) :
    JetBoundOn 1 1 1 ((z.path s).H t - Cloud.sky i t) univ (big 800 i)⁻¹ := by
  rw [z.ambient_path, add_sub_right_comm]
  exact (((h.cool ht).add ((h.breeze ht).const_smul s)).order (by decide)).weaken
    (by bank [hs])

/-! Speed and viscosity. -/

omit [Separated p] [Funded i] in
lemma speed_A (t) : |z.A.σ t - 1| ≤ z.ε ^ 2000 := by
  rw [z.speed_A, speed, add_sub_cancel_left]
  exact h.wind.ticking t

omit [Separated p] [Funded i] in
lemma speed_B (t) : |z.B.σ t| ≤ z.ε ^ 2000 :=
  z.speed_B.symm ▸ h.dot.ticking t

lemma visc_A (t) :
    |z.A.ν t - vpow (-2) i| ≤ z.ε ^ 100 * vpow (-2) i := by
  rw [z.visc_A, speed, ← sub_add_cancel (ρ z.x.2) 1,
    show ∀ a b c : ℝ, a * ((1 + b) * (c+1)) - a = a * (c + b * (c+1)) from
      fun _ _ _ => by ring]
  bank [h.rail.min, h.rail.ceiling, h.wind.viscosity, h.wind.ticking t]

lemma visc_B (t) : |z.B.ν t| ≤ z.ε ^ 100 * vpow (-2) i := by
  rw [z.visc_B, speed, ← sub_add_cancel (ρ z.x.2) 1]
  bank [h.rail.min, h.rail.ceiling, h.wind.viscosity, h.wind.ticking t,
    h.dot.viscosity, h.dot.ticking t]

omit [Funded i] in
lemma visc_C (t) : |z.C.ν t| ≤ z.ε ^ 100 * vpow (-2) i := by
  rw [z.visc_C]
  bank [h.rail.min, h.rail.ceiling, h.dot.viscosity, h.dot.ticking t]

lemma near_path {s} (hs : |s| ≤ Landing.radius i) :
    Near (z.path s).ν (life i) (vpow (-2) i) z.ε := by
  have rg := (h.reg.add (h.reg₁.smul s (period i)) (period i)).add
    ((reg₂ (z := z)).smul (s^2) (period i)) (period i)
  refine ⟨rg.nu.cont, scalePower_pos .., h.rail.positive.le, by bank [h.rail.ceiling], ?_⟩
  intro t _
  change |z.A.ν t + s * z.B.ν t + s^2 * z.C.ν t - vpow (-2) i| ≤ _
  rw [add_sub_right_comm, add_sub_right_comm (z.A.ν t)]
  bank [h.visc_A t, h.visc_B t, h.visc_C t, hs, h.rail.ceiling, h.rail.positive]

lemma near : Near z.A.ν (life i) (vpow (-2) i) z.ε := by
  have hs := h.near_path Landing.center
  rwa [path, Load.path_zero] at hs

lemma speed_band (t) : z.A.σ t ∈ Icc (1/2) 2 := by
  have hs : |z.A.σ t - 1| ≤ 1/2 :=
    (h.speed_A t).trans (by bank [h.rail.ceiling, h.rail.positive])
  constructor <;> linarith only [abs_le.mp hs]

lemma visc_band (ht : t ∈ life i) : z.A.ν t ∈ Icc (vpow (-3) i) 1 :=
  ⟨le_trans (by bank []) (h.near.lower _ ht),
    (le_abs_self _).trans ((h.near.upper _ ht).trans (by bank []))⟩

lemma light_path {s} (hs : |s| ≤ Landing.radius i) {I} (hi : I ⊆ life i) :
    LightAir i (z.path s) I := by
  constructor
  · intro t ht
    exact (le_abs_self _).trans (((h.near_path hs).upper t (hi ht)).trans (by bank []))
  · intro t _
    change |z.A.σ t + s * z.B.σ t + s^2 * 0 - 1| ≤ _
    rw [mul_zero, add_zero, add_sub_right_comm]
    bank [h.speed_A t, h.speed_B t, hs, h.rail.ceiling, h.rail.positive]
  · exact fun _ ht => h.cool_path hs (hi ht)

lemma light {I} (hi : I ⊆ life i) : LightAir i z.A I := by
  have hs := h.light_path Landing.center hi
  rwa [path, Load.path_zero] at hs

end Forecast
end Trial

end StableCascade.Activation

/-!
## Launching a trial

The trial input includes a booking in the preparation chamber:
service for a design, and, for the actual memory, a literal
affine reading (even with slips) and a nearby pair of profiles
to use as echo. Given also a forecast, we can make the paired
scans with proper drift and actual load conditions. This
produces exhibits ready to land and hence rough chamber guests.
-/

namespace StableCascade.Activation.Trial

open Analysis.AsymptoticField PhysicalCascade LayerGeneration VortexLayer Main R Chamber Landing Set
open Cage
open scoped ContDiff FastVector FastVorticity

variable [Scale] [p : Params]
variable [LayerGeneration.Cache] [LayerGeneration.Premiere] [Screens] [Almanac] {i : ℕ}

/-- A voucher for the preparation service for this trial: includes
actual and requested profile pairs (unprimed and primed),
and the memory certifying the readings of the former. -/
structure Ticket (z : Trial i) (Λ : Carriers) (D : LayerGeneration.Design)
    (f g f' g' : Target) (M N : R3 → R3) : Prop where
  service : D.Supplies (budget i) (score i) Λ 500
  mem : SpatiallyPeriodic ∞ (score i).L M
  tangent : SpatiallyPeriodic ∞ (score i).L N
  initial : curl M = curl z.x.1 + z.e
  initial₁ : curl N = curl z.d.1 + z.j
  target {u : ℝ} : |u| ≤ 1 → LayerGeneration.TargetOK (budget i) (score i) Λ 500 (f + u • g)
  reference {u : ℝ} : |u| ≤ 1 → LayerGeneration.TargetOK (budget i) (score i) Λ 500 (f' + u • g')
  launch {u : ℝ} : |u| ≤ 1 → ∀ a, JetBoundOn 1 1 1
    (fun X => (profile Λ (f + u • g) - profile Λ (f' + u • g')) (put X a))
    univ (z.ε ^ 100)
  reads {u : ℝ} : |u| ≤ 1 → D.Reads (budget i) (score i).L (f + u • g) (M + u • N)
  price {u : ℝ} : |u| ≤ 1 →
    JetBoundOn (LayerGeneration.high 500) 1 1 (M + u • N) univ (budget i).crude
  tail {u : ℝ} : |u| ≤ 1 → Tail i 0.18 0.40 0.0144 (curl (M + u • N))

/-- Preparation booking, with specified echo targets. -/
def Booked (z : Trial i) (Λ : Carriers) (f' g' : Target) : Prop :=
  ∃ D f g M N, Ticket z Λ D f g f' g' M N

variable [Downbeat] [Cloud]

structure Launch where
  scan : LayerGeneration.Scan
  echo : LayerGeneration.Scan
  exhibit : LayerGeneration.Exhibit

/-- Solver entered and answered, ready for landing. -/
structure Valid (z : Trial i) (Λ : Carriers) (l : Launch) : Prop where
  echo : LayerGeneration.Echo (budget i) (score i) Λ 500 l.scan l.echo z.ε
  good : l.exhibit.Good (budget i) (score i) Λ 500 l.scan l.echo z.ε
  ready : Ready i l.scan z.A z.B z.C
  initial : curl l.scan.base.m = curl z.x.1 + z.e
  initial₁ : curl l.scan.tan.m = curl z.d.1 + z.j

/-- Condition for sharp comparison: we can ask for the clean Euler
tangent in the light case. -/
structure Tuned (z : Trial i) (f' g' : Target) (l : Launch) : Prop where
  base : l.echo.base.f = f'
  tangent : l.echo.tan.f = g'
  clear : l.echo.base.w = 0
  light : z.light → l.echo.tan.w = 0

open Classical

-- Feed both components of each weather allowance to preparation.
-- 'a', 'b' will isolate smooth smears from the mist variables.
private def actual (z : Trial i) (a b : Movie) (f g : Target)
    (M N : R3 → R3) : LayerGeneration.Scan where
  base := ⟨f, ρ z.x.2 - 1, M, offset i + z.clip + a, z.mist - a⟩
  tan := ⟨g, ρ z.d.2, N, z.clip₁ + b, z.dmist - b⟩

-- What the echo *also* carries: for a non-light call the dot wind;
-- otherwise nothing. Always omit both mist terms.
private def carry (z : Trial i) := if z.light then 0 else z.clip₁

private def reference (z : Trial i) (f' g' : Target) : LayerGeneration.Scan where
  base := ⟨f', 0, 0, 0, 0⟩
  tan := ⟨g', 0, 0, z.carry, 0⟩

variable [Separated p] [Funded i]

section

variable {z : Trial i} (h : z.Forecast) {a b : Movie}
    (ha : Split i z.mist (farRadius i) (page i) a)
    (hb : Split i z.dmist (farRadius i) (page i) b)
    {Λ : Carriers} {D : LayerGeneration.Design} {f g f' g' : Target} {M N : R3 → R3}
    (tk : Ticket z Λ D f g f' g' M N)

include h ha hb tk

private lemma valid_scan [Stamped i] :
    (z.actual a b f g M N).OK (budget i) (score i) Λ 500 D := by
  intro u hu
  have c := h.capital
  simp only [actual, Scan.pt]
  have aw : ClosedTwo (score i).L
      (offset i + z.clip + a + u • (z.clip₁ + b)) (score i).I := by
    rw [c.length, c.span]
    have l := period i
    exact ((h.day.air.add h.clip_air l).add ha.air l).add
      ((Forecast.clip_air₁.add hb.air l).smul u l) l
  have ae : ClosedTwo (score i).L
      (z.mist - a + u • (z.dmist - b)) (score i).I := by
    rw [c.length, c.span]
    exact ha.residual.add (hb.residual.smul _ (period i)) (period i)
  refine ⟨tk.target hu, ?_, (tk.mem.add (tk.tangent.smul u)).per, tk.price hu, tk.reads hu,
    aw.reg.of_le (by per_order), ae.reg.of_le (by per_order), aw.div, ae.div, ?_, ?_, ?_⟩ <;>
    dsimp only
  · rw [c.viscosity, smul_eq_mul]
    bank [h.wind.viscosity, h.dot.viscosity, hu]
  · rw [c.span, c.envelope, c.geom]
    intro t ht k
    exact ((((h.day.fine ht k).add (h.clip ht k)).add (ha.jet ht k)).add
      (((h.clip₁ ht k).add (hb.jet ht k)).const_smul u)).weaken
        (by bank [h.rail.positive, h.rail.ceiling, c.incident_min ht, hu])
  · rw [c.span, c.envelope, c.geom]
    intro t ht
    exact (((ha.crude ht).add ((hb.crude ht).const_smul u)).mono
      (by decide) (by norm_num) (by bank [])).weaken (by bank [c.incident_min ht, hu])
  · rw [c.span, c.viscosity]
    rw [show big 1000 i ^ (0.001:ℝ) = vpow 0.001 i by bank []]
    intro t ht x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    obtain ⟨zone, sm⟩ := c.core ht hx
    have deep := (by norm_num : (0.86:ℝ) ≤ 1).trans zone
    exact ((ha.interior ht x sm deep).add
      ((hb.interior ht x sm deep).const_smul u)).weaken (by bank [hu])

-- Meet the echo precision even with this choice. Besides profile
-- agreement we only need to pay on 'deep'.
private lemma echo :
    LayerGeneration.Echo (budget i) (score i) Λ 500
      (z.actual a b f g M N) (z.reference f' g') z.ε := by
  have c := h.capital
  refine ⟨?_, h.rail.floor_echo c, h.rail.ceil_echo c, fun _ hu => tk.launch hu, ?_⟩
  · intro u hu
    simp only [reference, Scan.pt, zero_add]
    have air : ClosedTwo (score i).L (u • z.carry) (score i).deep := by
      rw [c.length]
      refine ClosedTwo.smul (ClosedTwo.mono ?_ c.deep_sub) u (period i)
      unfold carry
      split
      · exact .zero
      · exact Forecast.clip_air₁
    refine ⟨tk.reference hu, air.reg.of_le (by per_order), air.div, ?_⟩
    intro t ht
    dsimp only
    rw [c.geom, c.envelope, ← c.incident_deep ht]
    intro k
    unfold carry
    split
    · rw [smul_zero]
      exact fun _ _ => JetBoundAt.zero.weaken (by bank [c.deep_min ht])
    · exact ((h.clip₁ (c.deep_sub ht) k).const_smul u).weaken (by bank [hu, c.deep_min ht])
  · intro u hu t ht
    have gap : JetBoundOn 1000010 2 (farRadius i) (z.clip₁ t - z.carry t) univ
        (z.ε ^ 2000 * incident i t) := by
      unfold carry
      split
      · rw [Pi.zero_apply, sub_zero]
        exact h.soft ‹_› ht _
      · rw [sub_self]
        exact fun _ _ => JetBoundAt.zero.weaken (by bank [c.deep_min ht, h.rail.positive])
    have hp := c.deep_sub ht
    simp only [actual, reference, Scan.pt, zero_add, Pi.smul_apply, Pi.add_apply]
    rw [← c.incident_deep ht, add_sub_assoc, ← smul_sub, add_sub_right_comm (z.clip₁ t)]
    have w := ((((h.day.offset_small c h.rail hp _).add (h.clip hp _)).add (ha.jet hp _)).add
      ((gap.add (hb.jet hp _)).const_smul u)).shrink short_le
    exact ((ordinary w).order
      (by decide)).weaken (by bank [hu, c.deep_min ht, h.rail.min, h.rail.ceiling])

-- Load agreement uses the rate being quiet on this leg.
-- At the stop the low ambient could be wrong: use chamber loads there
-- (and the upgrade only looks at agreement strictly before it).
omit ha hb in
private lemma ready :
    Ready i (z.actual a b f g M N) z.A z.B z.C := by
  have c := h.capital
  refine ⟨⟨tk.mem, tk.tangent, ?_, ?_, ?_, ?_, ?_⟩, fun _ hs =>
    h.light_path hs c.page_sub, fun _ hs =>
    tk.tail (hs.trans radius_le_one)⟩
  · rw [c.span, c.length]
    exact h.reg.mono c.page_sub
  · rw [c.span, c.length]
    exact h.reg₁.mono c.page_sub
  · rw [c.span, c.length]
    exact Forecast.reg₂.mono c.page_sub
  · rw [c.span]
    exact fun _ hs => (h.near_path hs).visc.mono c.page_sub
  · intro s _ t ht
    have early := ht.2.trans_eq c.handoff
    have quiet (v : Env i) : rate v t = 0 :=
      ite_eq_right fun q => (early.trans c.early_one).not_ge q.1
    refine ⟨?_, ?_, ?_⟩
    · change z.A.ν t + s * z.B.ν t + s^2 * z.C.ν t = (budget i).V ^ (-2:ℝ) *
        (1 + (ρ z.x.2 - 1 + s * ρ z.d.2))
      rw [z.visc_A, z.visc_B, z.visc_C, speed, quiet, quiet, c.viscosity,
        show big 1000 i ^ (-2:ℝ) = vpow (-2) i by bank []]
      ring
    · change z.A.σ t + s * z.B.σ t + s^2 * 0 = 1
      rw [z.speed_A, z.speed_B, speed, quiet, quiet, mul_zero, mul_zero]
      simp only [add_zero]
    · have exp := early.trans c.stop_lt
      have base : z.dry.H t = lo z.x.2 t := by
        rw [dry, load, Load.H_mk, ite_eq_left exp, R.read, ite_eq_left early]
      have tan : z.dry₁.H t = lo z.d.2 t := by
        rw [dry₁, dload, Load.H_mk, ite_eq_left exp, R.read, ite_eq_left early]
      change (z.path s).H t = _
      rw [z.ambient_path]
      simp only [actual, Scan.pt,
        Input.ambient, A, B, plus, Load.H_add, Load.H_mk,
        offset, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, base, tan, clip, clip₁,
        ite_eq_left early, smul_add, smul_sub]
      abel

end

theorem launch [Stamped i] [Disperses i]
    {z : Trial i} {Λ} {f' g'} (h : z.Forecast) (book : z.Booked Λ f' g') :
    ∃ l : Launch, z.Valid Λ l ∧ z.Tuned f' g' l := by
  obtain ⟨a, ha⟩ := Disperses.early_mist h.mist
  obtain ⟨b, hb⟩ := Disperses.early_mist h.mist₁
  obtain ⟨_, _, _, _, _, tk⟩ := book
  have e := echo h ha hb tk
  obtain ⟨x, good⟩ := tk.service.2 _ _ _ (valid_scan h ha hb tk) e
  exact ⟨⟨_, _, x⟩,
    ⟨e, good, ready h tk, tk.initial, tk.initial₁⟩, rfl, rfl, rfl, fun hl => ite_eq_left hl⟩

end StableCascade.Activation.Trial

/-!
## Through rough chamber entry: weather voucher

Life prices at a single voucher suffice to read launch
eligibility. Also settle sharp first-order requests with a
given compatible proxy.
-/

namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade LayerGeneration Main R Chamber Set PressureFeedback
open Cage ChamberPackets
open scoped ContDiff FastVector FastVorticity

variable [Scale] [p : Params] {i : ℕ}

lemma bills_a (q) : (bills i).a q = big q i := rfl
lemma bills_big (q) : (bills i).big q = PhysicalCascade.high q i := rfl
lemma bills_visc : (bills i).V = big 1000 i := rfl

variable [LayerGeneration.Premiere] [Almanac] [Scenery] [Cloud] [Downbeat]

/-- Late schedule, in Chamber clock conventions. -/
def afternoon (i : ℕ) : VX.Schedule :=
  { VX.daylight i with L := AmbientField.P i, a := Downbeat.stop i }

omit [Almanac] in
lemma Capital.afternoon_eq [LayerGeneration.Cache] (c : Capital i) : afternoon i = VX.daylight i := by
  unfold afternoon
  rw [← c.length, ← c.handoff]
  rfl

section

variable [Separated p] [Funded i] [Disperses i]

-- High-side payment: we can disperse mist into either weather phase
-- at the corresponding radius (here `shortRadius`).
private lemma space (cl : VX.Clearance (afternoon i) i) {n} (low : n ≤ 500)
    {f g : Movie} (hf : Air i f (rest i)) (hg : Mist i g)
    {fee cost : ℝ} (hn : 0 ≤ fee)
    (price : ∀ t ∈ rest i, ∀ m, JetBoundOn m 2 (shortRadius i) (f t) univ fee)
    (hc : fee + thin i ≤ cost) :
    VX.SpaceCost (afternoon i) (Scenery.c i) (Scenery.f i) n (f + g) cost := by
  obtain ⟨k, h⟩ := Disperses.late_mist hg
  have gap t : (f + g) t - (f + k) t = g t - k t := add_sub_add_left_eq_sub ..
  have cheap t (ht : t ∈ rest i) :
      JetBoundOn 500 1 1 ((f + g) t - (f + k) t) univ cost := by
    rw [gap]
    exact ((h.crude ht).order (by decide)).weaken ((le_add_of_nonneg_left hn).trans hc)
  refine ⟨f + k, (hf.add h.air (period i)).reg,
    fun t ht j => (((price t ht j).add (h.jet ht j)).weaken hc).shrink ?_,
    fun t ht => (cheap t ht).subset (subset_univ _),
    fun t ht => ((cheap t ht).order low).weaken (le_add_of_nonneg_right ?_), ?_⟩
  · change (big 700 i)⁻¹ ≤ _; bank []
  · change 0 ≤ big 700 i; bank []
  · intro t ht x hx
    obtain ⟨home, act⟩ := cl t ht x hx
    rw [← Pi.sub_apply, gap, Landing.log_charge]
    push_cast
    exact (h.interior ht x home act).norm_le.trans (by bank [])

end

namespace Trial

variable [Screens]

abbrev loadout (z : Trial i) : VX.Loadout := ⟨z.A, z.B, z.C⟩

namespace Forecast

variable [LayerGeneration.Cache] [Separated p] [Funded i]
    {z : Trial i} (h : z.Forecast)
include h

omit [Scenery] in
-- Bank tactic takes funding from context.
omit [Funded i] in
private lemma ticking : z.ε ^ 2000 ≤ VX.small z.W := by
  unfold VX.small
  bank [h.rail.max, h.rail.base, h.rail.min]

variable [Disperses i]

section
variable (cl : VX.Clearance (afternoon i) i)
include cl

private lemma climate :
    VX.Climate (afternoon i) (Scenery.c i) (Scenery.f i) z.W z.A := by
  refine ⟨⟨h.reg.mono h.capital.rest_sub, (h.air.mono h.capital.rest_sub).div⟩,
    ?_, fun t _ => (h.speed_A t).trans h.ticking, ?_⟩
  · change VX.SpaceCost _ _ _ _ (z.dry.H + z.mist - Cloud.sky i) _
    rw [add_sub_right_comm]
    refine space cl (by decide) ((h.air_dry.sub h.day.sky (period i)).mono h.capital.rest_sub)
      h.mist (pow_nonneg h.rail.positive.le _) (fun _ ht k => (h.dry (h.capital.rest_sub ht) k).1) ?_
    unfold VX.small
    bank [h.rail.max, h.rail.base, h.rail.min]
  · intro t _
    rw [bills_visc]
    conv_lhs => rw [show (1:ℝ) = vpow (-2) i * big 1000 i ^ 2 by bank [], ← sub_mul]
    unfold VX.small
    bank [h.visc_A t, h.rail.max, h.rail.base, h.rail.min]

private lemma sharp {n} (low : n ≤ 500) {cost} (hc : big 860 i ≤ cost) :
    VX.SpaceCost (afternoon i) (Scenery.c i) (Scenery.f i) n z.B.H cost :=
  space cl low ((air_dry₁ (z := z)).mono h.capital.rest_sub)
    h.mist₁ (scalePower_pos ..).le (fun _ ht k => (h.dry (h.capital.rest_sub ht) k).2)
    (le_trans (by bank []) hc)

private lemma first : VX.Rider (afternoon i) (Scenery.c i) (Scenery.f i) z.B := by
  refine ⟨⟨h.reg₁.mono h.capital.rest_sub, (h.air₁.mono h.capital.rest_sub).div⟩,
    h.sharp cl (by decide) (by rw [bills_big]; bank []), ?_, ?_⟩
  · exact fun t _ => (h.speed_B t).trans (by
      rw [bills_big]; bank [h.rail.ceiling, h.rail.min])
  · exact fun t _ => (h.visc_B t).trans (by
      rw [bills_big]; bank [h.rail.ceiling, h.rail.min])

private lemma second : VX.Rider (afternoon i) (Scenery.c i) (Scenery.f i) z.C := by
  have air : Air i z.C.H (rest i) := .zero
  refine ⟨⟨reg₂.mono h.capital.rest_sub, air.div⟩, ?_, ?_, ?_⟩
  · rw [← add_zero z.C.H]
    exact space cl (by decide) air (Mist.zero i) (le_refl _) (fun _ _ _ _ _ => JetBoundAt.zero)
      (by rw [bills_big]; bank [])
  · intro t _
    change |(0:ℝ)| ≤ _
    rw [abs_zero, bills_big]
    exact (scalePower_pos ..).le
  · exact fun t _ => (h.visc_C t).trans (by
      rw [bills_big]; bank [h.rail.ceiling, h.rail.min])

end

lemma eligible (cl : VX.Clearance (VX.daylight i) i) :
    VX.Eligible (VX.daylight i) (Scenery.c i) (Scenery.f i) z.W z.loadout := by
  rw [← h.capital.afternoon_eq] at cl ⊢
  refine ⟨⟨?_, ?_⟩, h.climate cl, h.first cl, h.second cl⟩
  · rw [bills_a]
    bank [h.rail.base]
  · rw [bills_visc]
    exact h.rail.voucher.trans (by bank [])

-- With dry tangent, an external draft against *just* the high
-- ambient suffices as a breeze request.
lemma with_draft {g : Grade} {proxy} (hw : z.W = g.reserve i) (dry : z.dmist = 0)
    (d : Draft g i z.d.2.1.2 proxy) (cl : VX.Clearance (VX.daylight i) i) :
    VX.Breeze (VX.daylight i) (Scenery.c i) (Scenery.f i) z.W z.B proxy := by
  rw [← h.capital.afternoon_eq] at cl ⊢
  refine ⟨h.sharp cl
    (by decide) le_rfl, fun t _ => (h.speed_B t).trans h.ticking, ?_, d.reg, d.price, ?_⟩
  · intro t _
    rw [bills_visc, bills_a]
    bank [h.visc_B t, h.rail.ceiling, h.rail.min]
  · intro t ht
    change t ∈ rest i at ht
    have same : (fun x => ∫ u in Downbeat.stop i..t, z.B.H u x - proxy u x) =
        (fun x => ∫ u in Downbeat.stop i..t, z.d.2.1.2 u x - proxy u x) := by
      funext x
      apply intervalIntegral.integral_congr_uIoo
      rw [uIoo_of_le ht.1]
      intro u hu
      change (z.dry₁.H + z.dmist) u x - _ = _
      rw [dry, add_zero, Trial.dry₁, dload, Load.H_mk,
        ite_eq_left (hu.2.trans_le ht.2), R.read, ite_eq_right (not_lt.mpr hu.1.le)]
    rw [hw]
    exact same.symm ▸ d.prim t ht

end Forecast
end Trial
end StableCascade.Activation

end

end OAI.MathematicalPhysics.NavierStokes
