module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight

/-!
# Time slices

Part of the background for the ADS cylinder calculus (chapters X,Y),
particularly wave/slice energy arguments.

The canonical paths obtained from spectral data are `timeFn` for series
with arbitrary spatial label and `atTime` for the cylinder array.
Conversely use `timeCoeff`, `byTime`. Also `ttoFn`, `tcoeff` for scalars.
These are defined in Base.Defs.
We give inversion, evaluation, differentiation, Parseval, weighted path
estimates, and compatibility with various operations, including
instantaneous ones.

Some vocabulary:
* `EachL2` (per-coordinate L² path), `TL2` (weighted).
* `Sliceable`: per-coordinate temporal ℓ².
* `spread w`: use spatial weight on cylinder.
* `instantOp`, `RowPath`, `LocalTime`: operators local in time
  (see section below).

Selected lemmas:
* `CRep.slice_ae`
* `tl2_atTime`, `pair_eq_atTime`, `pair_eq_atTime_one`
* `ball_atTime_one`, `deriv_atTime_one`, `deriv_wnorm_sq_atTime_one`
  (or omit suffix for weighted version)
* `atTime_scalarOp_time`
* `LocalTime.mul`, `LocalTime.exact_slice`, `LocalTime.mbd_one_iff`

Use via assumption `[TimeAPI]` (not the component classes);
separately `[BaseAPI]` for Base.API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro MeasureTheory Set Filter
open scoped ContDiff Real ComplexConjugate Topology
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

/-! ## Scalar time series -/

class Time.Scalar : Prop where
  memLp_timeVol [Period] {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hc : Continuous f)
    {p : ENNReal} : MemLp f p timeVol
  time_ae [Period] {P : ℝ → Prop} (hp : Function.Periodic P Period.len) (h : ∀ᵐ t ∂timeVol, P t) :
      ∀ᵐ t ∂volume, P t
  time_memLp [Period] {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hp : Function.Periodic f Period.len) {p : ENNReal} (hf : MemLp f p timeVol) (a b : ℝ) :
      MemLp f p (volume.restrict (Icc a b))
  time_integral [Period] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hp : Function.Periodic f Period.len) (hf : Integrable f timeVol) (s) :
      (∫ t in s..s + Period.len, f t) = ∫ t, f t ∂timeVol
  timeWrap_ae [Period] : timeWrap =ᵐ[timeVol] id
  tchar_deriv [Period] (k t) : HasDerivAt (tchar k) (-Complex.I * tau k * tchar k t) t
  tmode_deriv [Period] (k t) : HasDerivAt (tmode k) (-Complex.I * tau k * tmode k t) t
  contDiff_tchar [Period] (k) : ContDiff ℝ ∞ (tchar k)
  contDiff_tmode [Period] (k) : ContDiff ℝ ∞ (tmode k)

  tcoeff_tmode [Period] (k) : tcoeff (tmode k) = unit k
  ttoFn_unit [Period] (k) : ttoFn (unit k) = tmode k

  tcoeff_congr [Period] {f : Arr ℝ} {g} (h : f =ᵐ[timeVol] g) : tcoeff f = tcoeff g
  tcoeff_apply [Period] {f : Arr ℝ} (hf : Integrable f timeVol) (k) :
      tcoeff f k = ∫ t, conj (tmode k t) * f t ∂timeVol
  fits_tcoeff [Period] {f : Arr ℝ} (hf : MemLp f 2 timeVol) : Fits 1 (tcoeff f)
  wnorm_tcoeff_sq [Period] {f : Arr ℝ} (hf : MemLp f 2 timeVol) :
      wnorm 1 (tcoeff f) ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂timeVol
  pair_tcoeff [Period] {f : Arr ℝ} {g} (hf : MemLp f 2 timeVol) (hg : MemLp g 2 timeVol) :
      pair (tcoeff f) (tcoeff g) = ∫ t, conj (f t) * g t ∂timeVol

  tcoeff_deriv [Period] {f : Arr ℝ} (hp : Function.Periodic f Period.len) {f'}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hf' : Integrable f' timeVol) (k) :
      tcoeff f' k = -Complex.I * tau k * tcoeff f k
  tcoeff_star [Period] {f : Arr ℝ} (k) : tcoeff (star f) k = conj (tcoeff f (-k))
  tcoeff_shift [Period] {f : Arr ℝ}
    (hp : Function.Periodic f Period.len) (hf : Integrable f timeVol) (s k) :
      tcoeff (fun t => f (t+s)) k = tchar k s * tcoeff f k
  tcoeff_modulate [Period] {f : Arr ℝ} (l k) : tcoeff (tchar l * f) k = tcoeff f (k-l)

  ttoFn_tcoeff_ae [Period] {f : Arr ℝ} (hf : MemLp f 2 timeVol) : ttoFn (tcoeff f) =ᵐ[timeVol] f
  ttoFn_tcoeff_at [Period] {f : Arr ℝ}
    (hp : Function.Periodic f Period.len) (hf : MemLp f 2 timeVol)
    {t} (hc : ContinuousAt f t) :
      ttoFn (tcoeff f) t = f t
  ttoFn_tcoeff [Period] {f : Arr ℝ} (hp : Function.Periodic f Period.len) (hc : Continuous f) :
      ttoFn (tcoeff f) = f
  ttoFn_tcoeff_mul [Period] {f : Arr ℝ}
    (hf : MemLp f 2 timeVol) {a} (hp : Function.Periodic a Period.len)
    (ha : Differentiable ℝ a) (t) :
      ttoFn (tcoeff (a * f)) t = a t * ttoFn (tcoeff f) t

  tcoeff_ttoFn [Period] {u : Arr ℤ} (hu : Fits 1 u) : tcoeff (ttoFn u) = u
  memLp_ttoFn [Period] {u : Arr ℤ} (hu : Fits 1 u) : MemLp (ttoFn u) 2 timeVol
  ttoFn_star [Period] {u : Arr ℤ} (hu : Fits 1 u) :
      ttoFn (fun k => conj (u (-k))) = star (ttoFn u)
  continuous_ttoFn [Period] {u : Arr ℤ} (hu : Fits (tFreq 1) u) : Continuous (ttoFn u)
  hasSum_ttoFn [Period] {u : Arr ℤ} (hu : Fits (tFreq 1) u) (t) :
      HasSum (fun k => tmode k t * u k) (ttoFn u t)
  norm_ttoFn_le [Period] {u : Arr ℤ} (hu : Fits (tFreq 1) u) (t) :
      ‖ttoFn u t‖ ≤ 4 * wnorm (tFreq 1) u
  ttoFn_deriv [Period] {u : Arr ℤ} (hu : Fits (tFreq 2) u) (t) :
      HasDerivAt (ttoFn u) (ttoFn (fun k => -Complex.I * tau k * u k) t) t

export Time.Scalar (memLp_timeVol time_ae time_memLp time_integral timeWrap_ae tchar_deriv
  tmode_deriv contDiff_tchar contDiff_tmode tcoeff_tmode ttoFn_unit tcoeff_congr tcoeff_apply
  fits_tcoeff wnorm_tcoeff_sq pair_tcoeff tcoeff_deriv tcoeff_star tcoeff_shift tcoeff_modulate
  ttoFn_tcoeff_ae ttoFn_tcoeff_at ttoFn_tcoeff ttoFn_tcoeff_mul tcoeff_ttoFn memLp_ttoFn ttoFn_star
  continuous_ttoFn hasSum_ttoFn norm_ttoFn_le ttoFn_deriv)

/-! ## Paths in weighted array spaces -/

section
variable [Period] {I : Type}

/-- A path with each coordinate square-integrable on the cell. -/
def EachL2 (f : ℝ → Arr I) : Prop :=
  ∀ i, MemLp (fun t => f t i) 2 timeVol

/-- A path square-integrable with respect to a weight. -/
structure TL2 (w : Wt I) (f : ℝ → Arr I) : Prop where
  each : EachL2 f
  ae : ∀ᵐ t ∂timeVol, Fits w (f t)
  integrable : Integrable (fun t => wnorm w (f t) ^ 2) timeVol

end

class Time.EachTheory : Prop where
  cont [Period] {I : Type} {f : ℝ → Arr I} (hc : Continuous f) : EachL2 f
  congr [Period] {I : Type} {f : ℝ → Arr I} (hf : EachL2 f) {g} (h : f =ᵐ[timeVol] g) : EachL2 g
  add [Period] {I : Type} {f : ℝ → Arr I} (hf : EachL2 f) {g} (hg : EachL2 g) : EachL2 (f + g)
  neg [Period] {I : Type} {f : ℝ → Arr I} (hf : EachL2 f) : EachL2 (-f)
  sub [Period] {I : Type} {f : ℝ → Arr I} (hf : EachL2 f) {g} (hg : EachL2 g) : EachL2 (f - g)
  smul [Period] {I : Type} {f : ℝ → Arr I} (hf : EachL2 f) (c : ℂ) : EachL2 (c • f)

namespace EachL2
export Time.EachTheory (cont congr add neg sub smul)
end EachL2

class Time.TL2Theory : Prop where
  of_ball [Period] {I : Type} [Countable I] {w : Wt I} {f : ℝ → Arr I} {a : ℝ → ℝ} (hf : EachL2 f)
    (hb : ∀ᵐ t ∂timeVol, Ball w (f t) (a t)) (ha : Integrable (fun t => a t ^ 2) timeVol) :
      TL2 w f
  of_bound [Period] {I : Type} [Countable I] {w : Wt I} {f : ℝ → Arr I}
    (hc : Continuous f) {A} (h : ∀ t ∈ Ioc 0 Period.len, Ball w (f t) A) :
      TL2 w f
  of_finite [Period] {I : Type} [Countable I] {w : Wt I} {f : ℝ → Arr I}
    (hf : EachL2 f) (h : {i | ∃ t, f t i ≠ 0}.Finite) :
      TL2 w f
  integrable_pair [Period] {I : Type} [Countable I] {w : Wt I} {f} (hf : TL2 w f)
    {g} (hg : TL2 w⁻¹ g) :
      Integrable (fun t => pair (f t) (g t)) timeVol
  integrable_wpair [Period] {I : Type} [Countable I] {w : Wt I} {f} (hf : TL2 w f)
    {g} (hg : TL2 w g) :
      Integrable (fun t => wpair w (f t) (g t)) timeVol
  congr [Period] {I : Type} [Countable I] {w : Wt I} {f} (hf : TL2 w f)
    {g} (h : f =ᵐ[timeVol] g) : TL2 w g
  add [Period] {I : Type} [Countable I] {w : Wt I} {f} (hf : TL2 w f)
    {g} (hg : TL2 w g) : TL2 w (f + g)
  neg [Period] {I : Type} [Countable I] {w : Wt I} {f} (hf : TL2 w f) : TL2 w (-f)
  sub [Period] {I : Type} [Countable I] {w : Wt I} {f} (hf : TL2 w f)
    {g} (hg : TL2 w g) : TL2 w (f - g)
  smul [Period] {I : Type} [Countable I] {w : Wt I} {f} (hf : TL2 w f) (c : ℂ) : TL2 w (c • f)
  weaken [Period] {I : Type} [Countable I] {w : Wt I} {f} (hf : TL2 w f) {z} (h : z ≤ w) : TL2 z f

namespace TL2
export Time.TL2Theory (of_ball of_bound of_finite integrable_pair integrable_wpair congr add neg
  sub smul weaken)
end TL2

/-! ## Two indexings: `TField` (arbitrary spatial label), `CField` (cylinder) -/

abbrev TField (I : Type) := Arr (ℤ × I)

section
variable {I : Type}

def tSob [Period] : SobWt (ℤ × I) := tFreq.fiber

theorem tSob_apply [Period] (s) (p : ℤ × I) :
    tSob s p = tlam p.1 ^ s := rfl

def timeDeriv [Period] : MatOp (ℤ × I) (ℤ × I) :=
  MatOp.diag (fun p => -Complex.I * tau p.1)

theorem timeDeriv_eq [Period] :
    timeDeriv (I := I) = MatOp.diag (fun p => -Complex.I * tau p.1) := rfl

def ByCoeff (u : TField I) : Prop :=
  ∀ i, Fits 1 (pr i u)

/-- Each slice-path coefficient is ℓ² as a series indexed by time-frequency. -/
def Sliceable (u : CField I) : Prop :=
  ∀ p, Fits 1 (fun k => fiber k u p)

def tspread (w : Wt I) : Wt (ℤ × I) := w.pull Prod.snd

theorem tspread_apply (w : Wt I) (p) : tspread w p = w p.2 := rfl

/-- Use spatial weight on spacetime arrays. -/
def spread (w : Wt (S3.Freq × I)) : Wt (CIdx × I) := fiberWt (fun _ => w)

theorem spread_apply (w : Wt (S3.Freq × I)) (p) : spread w p = w (p.1.2, p.2) := rfl

@[simp] theorem spread_spat (s) : spread (spat (I := I) s) = cspat s := rfl
@[simp] theorem wfiber_spread (w : Wt (S3.Freq × I)) (k) : wfiber k (spread w) = w := rfl

@[simp] theorem tspread_one : tspread (I := I) 1 = 1 := rfl
theorem tspread_mul (w z : Wt I) :
    tspread (w * z) = tspread w * tspread z := rfl
theorem tspread_inv (w : Wt I) :
    tspread w⁻¹ = (tspread w)⁻¹ := rfl

@[simp] theorem spread_one : spread (I := I) 1 = 1 := rfl
theorem spread_mul (w z : Wt (S3.Freq × I)) :
    spread (w * z) = spread w * spread z := rfl
theorem spread_inv (w : Wt (S3.Freq × I)) :
    spread w⁻¹ = (spread w)⁻¹ := rfl

end

class Time.Reassoc : Prop where
  ball_asTime {I : Type} {u : CField I} (w) (A) :
      Ball w (asTime u) A ↔ Ball (w.pull (fun p => (p.1.1,p.1.2,p.2))) u A
  fits_asTime {I : Type} {u : CField I} (w) :
      Fits w (asTime u) ↔ Fits (w.pull (fun p => (p.1.1,p.1.2,p.2))) u
  pair_asTime {I : Type} {u : CField I} {w} (hu : Fits w u) {v} (hv : Fits w⁻¹ v) :
      pair (asTime u) (asTime v) = pair u v

export Time.Reassoc (ball_asTime fits_asTime pair_asTime)

/-! ## Componentwise inversion -/

class Time.TSlicing : Prop where
  byCoeff_of_fits {I : Type} {w : Wt I} {u} (hu : Fits (tspread w) u) :
      ByCoeff u
  byCoeff_of_one {I : Type} {u : TField I} (hu : Fits 1 u) :
      ByCoeff u
  add {I : Type} {u v : TField I} (hu : ByCoeff u) (hv : ByCoeff v) :
      ByCoeff (u + v)
  smul {I : Type} {u : TField I} (hu : ByCoeff u) (c : ℂ) : ByCoeff (c • u)

  each_timeFn {I : Type} [Period] {u : TField I} (hu : ByCoeff u) : EachL2 (timeFn u)
  timeCoeff_timeFn {I : Type} [Period] {u : TField I} (hu : ByCoeff u) : timeCoeff (timeFn u) = u

  timeCoeff_congr {I : Type} [Period] {f : ℝ → Arr I}
    {g} (h : f =ᵐ[timeVol] g) : timeCoeff f = timeCoeff g
  byCoeff_timeCoeff {I : Type} [Period] {f : ℝ → Arr I} (hf : EachL2 f) :
      ByCoeff (timeCoeff f)
  timeFn_timeCoeff_ae {I : Type} [Period] {f : ℝ → Arr I} [Countable I] (hf : EachL2 f) :
      timeFn (timeCoeff f) =ᵐ[timeVol] f
  timeFn_timeCoeff_ae_per {I : Type} [Period] {f : ℝ → Arr I}
    [Countable I] (hp : Function.Periodic f Period.len) (hf : EachL2 f) :
      timeFn (timeCoeff f) =ᵐ[volume] f
  timeFn_timeCoeff {I : Type} [Period] {f : ℝ → Arr I}
    (hp : Function.Periodic f Period.len) (hc : Continuous f) :
      timeFn (timeCoeff f) = f
  timeFn_timeCoeff_at {I : Type} [Period] {f : ℝ → Arr I}
    (hp : Function.Periodic f Period.len) (hf : EachL2 f)
    {t} (hc : ContinuousAt f t) :
      timeFn (timeCoeff f) t = f t

export Time.TSlicing (byCoeff_of_fits byCoeff_of_one each_timeFn timeCoeff_timeFn timeCoeff_congr
  byCoeff_timeCoeff timeFn_timeCoeff_ae timeFn_timeCoeff_ae_per timeFn_timeCoeff
  timeFn_timeCoeff_at)

namespace ByCoeff
export Time.TSlicing (add smul)
end ByCoeff

class Time.CSlicing : Prop where
  sliceable_of_fits {I : Type} {w : Wt (S3.Freq × I)} {u} (hu : Fits (spread w) u) :
      Sliceable u
  sliceable_of_one {I : Type} {u : CField I} (hu : Fits 1 u) :
      Sliceable u
  add {I : Type} {u v : CField I} (hu : Sliceable u) (hv : Sliceable v) :
      Sliceable (u + v)
  smul {I : Type} {u : CField I} (hu : Sliceable u) (c : ℂ) : Sliceable (c • u)

  each_atTime {I : Type} [Period] {u : CField I} (hu : Sliceable u) : EachL2 (atTime u)
  byTime_atTime {I : Type} [Period] {u : CField I} (hu : Sliceable u) : byTime (atTime u) = u

  byTime_congr {I : Type} [Period] {f : ℝ → SField I}
    {g} (h : f =ᵐ[timeVol] g) : byTime f = byTime g
  sliceable_byTime {I : Type} [Period] {f : ℝ → SField I} (hf : EachL2 f) :
      Sliceable (byTime f)
  atTime_byTime_ae {I : Type} [Period] {f : ℝ → SField I} [Countable I] (hf : EachL2 f) :
      atTime (byTime f) =ᵐ[timeVol] f
  atTime_byTime_ae_per {I : Type} [Period] {f : ℝ → SField I}
    [Countable I] (hp : Function.Periodic f Period.len) (hf : EachL2 f) :
      atTime (byTime f) =ᵐ[volume] f
  atTime_byTime {I : Type} [Period] {f : ℝ → SField I}
    (hp : Function.Periodic f Period.len) (hc : Continuous f) :
      atTime (byTime f) = f
  atTime_byTime_at {I : Type} [Period] {f : ℝ → SField I}
    (hp : Function.Periodic f Period.len) (hf : EachL2 f)
    {t} (hc : ContinuousAt f t) :
      atTime (byTime f) t = f t

export Time.CSlicing (sliceable_of_fits sliceable_of_one each_atTime byTime_atTime byTime_congr
  sliceable_byTime atTime_byTime_ae atTime_byTime_ae_per atTime_byTime atTime_byTime_at)

namespace Sliceable
export Time.CSlicing (add smul)
end Sliceable

/-! ## Parseval -/

class Time.TParseval : Prop where
  fits_timeCoeff {I : Type} [Period] [Countable I] {w : Wt I} {f} (hf : TL2 w f) :
      Fits (tspread w) (timeCoeff f)
  pair_timeCoeff {I : Type} [Period] [Countable I] {w : Wt I} {f} (hf : TL2 w f)
    {g} (hg : TL2 w⁻¹ g) :
      pair (timeCoeff f) (timeCoeff g) = ∫ t, pair (f t) (g t) ∂timeVol
  wpair_timeCoeff {I : Type} [Period] [Countable I] {w : Wt I} {f} (hf : TL2 w f)
    {g} (hg : TL2 w g) :
      wpair (tspread w) (timeCoeff f) (timeCoeff g) = ∫ t, wpair w (f t) (g t) ∂timeVol
  wnorm_timeCoeff_sq {I : Type} [Period] [Countable I] {w : Wt I} {f} (hf : TL2 w f) :
      wnorm (tspread w) (timeCoeff f) ^ 2 = ∫ t, wnorm w (f t) ^ 2 ∂timeVol

  fits_timeCoeff_iff {I : Type} [Period] [Countable I] {w : Wt I} {f : ℝ → Arr I} (hf : EachL2 f) :
      Fits (tspread w) (timeCoeff f) ↔ TL2 w f
  ball_timeCoeff {I : Type} [Period] [Countable I] {w : Wt I} {f : ℝ → Arr I}
    (hf : EachL2 f) {a : ℝ → ℝ}
    (hb : ∀ᵐ t ∂timeVol, Ball w (f t) (a t))
    (ha : Integrable (fun t => a t ^ 2) timeVol) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫ t, a t ^ 2 ∂timeVol) ≤ B ^ 2) :
      Ball (tspread w) (timeCoeff f) B

  tl2_timeFn {I : Type} [Period] [Countable I] {w : Wt I} {u} (hu : Fits (tspread w) u) :
      TL2 w (timeFn u)
  pair_eq_timeFn {I : Type} [Period] [Countable I] {w : Wt I} {u} (hu : Fits (tspread w) u)
    {v} (hv : Fits (tspread w⁻¹) v) :
      pair u v = ∫ t, pair (timeFn u t) (timeFn v t) ∂timeVol
  wpair_eq_timeFn {I : Type} [Period] [Countable I] {w : Wt I} {u} (hu : Fits (tspread w) u)
    {v} (hv : Fits (tspread w) v) :
      wpair (tspread w) u v = ∫ t, wpair w (timeFn u t) (timeFn v t) ∂timeVol
  wnorm_sq_eq_timeFn {I : Type} [Period] [Countable I] {w : Wt I} {u} (hu : Fits (tspread w) u) :
      wnorm (tspread w) u ^ 2 = ∫ t, wnorm w (timeFn u t) ^ 2 ∂timeVol

  tl2_timeFn_one {I : Type} [Period] [Countable I] {u : TField I} (hu : Fits 1 u) : TL2 1 (timeFn u)
  pair_eq_timeFn_one {I : Type} [Period] [Countable I] {u : TField I} (hu : Fits 1 u)
    {v} (hv : Fits 1 v) :
      pair u v = ∫ t, pair (timeFn u t) (timeFn v t) ∂timeVol
  wnorm_sq_eq_timeFn_one {I : Type} [Period] [Countable I] {u : TField I} (hu : Fits 1 u) :
      wnorm 1 u ^ 2 = ∫ t, wnorm 1 (timeFn u t) ^ 2 ∂timeVol

export Time.TParseval (fits_timeCoeff pair_timeCoeff wpair_timeCoeff wnorm_timeCoeff_sq
  fits_timeCoeff_iff ball_timeCoeff tl2_timeFn pair_eq_timeFn wpair_eq_timeFn wnorm_sq_eq_timeFn
  tl2_timeFn_one pair_eq_timeFn_one wnorm_sq_eq_timeFn_one)

class Time.CParseval : Prop where
  fits_byTime {I : Type} [Period] [Countable I] {w : Wt (S3.Freq × I)} {f} (hf : TL2 w f) :
      Fits (spread w) (byTime f)
  pair_byTime {I : Type} [Period] [Countable I] {w : Wt (S3.Freq × I)} {f} (hf : TL2 w f)
    {g} (hg : TL2 w⁻¹ g) :
      pair (byTime f) (byTime g) = ∫ t, pair (f t) (g t) ∂timeVol
  wpair_byTime {I : Type} [Period] [Countable I] {w : Wt (S3.Freq × I)} {f} (hf : TL2 w f)
    {g} (hg : TL2 w g) :
      wpair (spread w) (byTime f) (byTime g) = ∫ t, wpair w (f t) (g t) ∂timeVol
  wnorm_byTime_sq {I : Type} [Period] [Countable I] {w : Wt (S3.Freq × I)} {f} (hf : TL2 w f) :
      wnorm (spread w) (byTime f) ^ 2 = ∫ t, wnorm w (f t) ^ 2 ∂timeVol

  fits_byTime_iff {I : Type} [Period] [Countable I] {w : Wt (S3.Freq × I)} {f : ℝ → SField I}
    (hf : EachL2 f) :
      Fits (spread w) (byTime f) ↔ TL2 w f
  ball_byTime {I : Type} [Period] [Countable I] {w : Wt (S3.Freq × I)} {f : ℝ → SField I}
    (hf : EachL2 f) {a : ℝ → ℝ}
    (hb : ∀ᵐ t ∂timeVol, Ball w (f t) (a t))
    (ha : Integrable (fun t => a t ^ 2) timeVol) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫ t, a t ^ 2 ∂timeVol) ≤ B ^ 2) :
      Ball (spread w) (byTime f) B

  tl2_atTime {I : Type} [Period] [Countable I] {w : Wt (S3.Freq × I)} {u} (hu : Fits (spread w) u) :
      TL2 w (atTime u)
  pair_eq_atTime {I : Type} [Period] [Countable I] {w : Wt (S3.Freq × I)} {u}
    (hu : Fits (spread w) u)
    {v} (hv : Fits (spread w⁻¹) v) :
      pair u v = ∫ t, pair (atTime u t) (atTime v t) ∂timeVol
  wpair_eq_atTime {I : Type} [Period] [Countable I] {w : Wt (S3.Freq × I)} {u}
    (hu : Fits (spread w) u)
    {v} (hv : Fits (spread w) v) :
      wpair (spread w) u v = ∫ t, wpair w (atTime u t) (atTime v t) ∂timeVol
  wnorm_sq_eq_atTime {I : Type} [Period] [Countable I] {w : Wt (S3.Freq × I)} {u}
    (hu : Fits (spread w) u) :
      wnorm (spread w) u ^ 2 = ∫ t, wnorm w (atTime u t) ^ 2 ∂timeVol

  tl2_atTime_one {I : Type} [Period] [Countable I] {u : CField I} (hu : Fits 1 u) : TL2 1 (atTime u)
  pair_eq_atTime_one {I : Type} [Period] [Countable I] {u : CField I} (hu : Fits 1 u)
    {v} (hv : Fits 1 v) :
      pair u v = ∫ t, pair (atTime u t) (atTime v t) ∂timeVol
  wnorm_sq_eq_atTime_one {I : Type} [Period] [Countable I] {u : CField I} (hu : Fits 1 u) :
      wnorm 1 u ^ 2 = ∫ t, wnorm 1 (atTime u t) ^ 2 ∂timeVol

export Time.CParseval (fits_byTime pair_byTime wpair_byTime wnorm_byTime_sq fits_byTime_iff
  ball_byTime tl2_atTime pair_eq_atTime wpair_eq_atTime wnorm_sq_eq_atTime tl2_atTime_one
  pair_eq_atTime_one wnorm_sq_eq_atTime_one)

/-! ## Evaluation -/

class Time.TEval : Prop where
  ball_timeFn {I : Type} [Period] {w : Wt I} {u : TField I} {A : ℝ}
    (hu : Ball (tspread w * tSob 1) u A) (t) :
      Ball w (timeFn u t) (4 * A)
  ball_timeFn_scaled {I : Type} [Period] {w : Wt I} {u : TField I} {A : ℝ}
    {P : ℝ} (hp : 1 ≤ P) (hu : Ball (tspread w) u A)
    (hv : Ball (tspread w * tSob 1) u (P * A)) (t) :
      Ball w (timeFn u t) (4 * √P * A)
  ball_timeFn_sub {I : Type} [Period] {w : Wt I} {u : TField I} {A : ℝ}
    (hu : Ball (tspread w * tSob 1) u A) (s t) :
      Ball w (timeFn u s - timeFn u t) (8 * √|s - t| * A)
  ball_timeFn_one {I : Type} [Period] {u : TField I} {A : ℝ} (hu : Ball (tSob 1) u A) (t) :
      Ball 1 (timeFn u t) (4 * A)
  ball_timeFn_sub_one {I : Type} [Period] {u : TField I} {A : ℝ} (hu : Ball (tSob 1) u A) (s t) :
      Ball 1 (timeFn u s - timeFn u t) (8 * √|s - t| * A)

  fits_timeFn {I : Type} [Period] {w : Wt I} {u} (hu : Fits (tspread w * tSob 1) u)
    (t) : Fits w (timeFn u t)
  wtendsto_timeFn {I : Type} [Period] {w : Wt I} {u} (hu : Fits (tspread w * tSob 1) u)
    (t) : WTendsto w (timeFn u) (𝓝 t) (timeFn u t)
  continuous_timeFn {I : Type} [Period] {w : Wt I} {u} (hu : Fits (tspread w * tSob 1) u) :
      Continuous (timeFn u)
  continuous_wnorm_timeFn {I : Type} [Period] {w : Wt I} {u} (hu : Fits (tspread w * tSob 1) u) :
      Continuous (fun t => wnorm w (timeFn u t))
  hasSum_timeFn {I : Type} [Period] {w : Wt I} {u} (hu : Fits (tspread w * tSob 1) u) (t p) :
      HasSum (fun k => tmode k t * u (k,p)) (timeFn u t p)

  fits_timeFn_one {I : Type} [Period] {u : TField I} (hu : Fits (tSob 1) u)
    (t) : Fits 1 (timeFn u t)
  wtendsto_timeFn_one {I : Type} [Period] {u : TField I} (hu : Fits (tSob 1) u)
    (t) : WTendsto 1 (timeFn u) (𝓝 t) (timeFn u t)
  continuous_timeFn_one {I : Type} [Period] {u : TField I} (hu : Fits (tSob 1) u) :
      Continuous (timeFn u)
  continuous_wnorm_timeFn_one {I : Type} [Period] {u : TField I} (hu : Fits (tSob 1) u) :
      Continuous (fun t => wnorm 1 (timeFn u t))

  -- Continuity with respect to changes of the series itself
  bd_timeFn {I : Type} [Period] (w : Wt I) (t : ℝ) :
      Bd (tspread w * tSob 1) w (LinearMap.proj t ∘ₗ timeFn) 4

export Time.TEval (ball_timeFn ball_timeFn_scaled ball_timeFn_sub ball_timeFn_one
  ball_timeFn_sub_one fits_timeFn wtendsto_timeFn continuous_timeFn continuous_wnorm_timeFn
  hasSum_timeFn fits_timeFn_one wtendsto_timeFn_one continuous_timeFn_one
  continuous_wnorm_timeFn_one bd_timeFn)

class Time.CEval : Prop where
  ball_atTime {I : Type} [Period] {w : Wt (S3.Freq × I)} {u : CField I} {A : ℝ}
    (hu : Ball (spread w * temp 1) u A) (t) :
      Ball w (atTime u t) (4 * A)
  ball_atTime_scaled {I : Type} [Period] {w : Wt (S3.Freq × I)} {u : CField I} {A : ℝ}
    {P : ℝ} (hp : 1 ≤ P) (hu : Ball (spread w) u A)
    (hv : Ball (spread w * temp 1) u (P * A)) (t) :
      Ball w (atTime u t) (4 * √P * A)
  ball_atTime_sub {I : Type} [Period] {w : Wt (S3.Freq × I)} {u : CField I} {A : ℝ}
    (hu : Ball (spread w * temp 1) u A) (s t) :
      Ball w (atTime u s - atTime u t) (8 * √|s - t| * A)
  ball_atTime_one {I : Type} [Period] {u : CField I} {A : ℝ} (hu : Ball (temp 1) u A) (t) :
      Ball 1 (atTime u t) (4 * A)
  ball_atTime_sub_one {I : Type} [Period] {u : CField I} {A : ℝ} (hu : Ball (temp 1) u A) (s t) :
      Ball 1 (atTime u s - atTime u t) (8 * √|s - t| * A)

  fits_atTime {I : Type} [Period] {w : Wt (S3.Freq × I)} {u} (hu : Fits (spread w * temp 1) u)
    (t) : Fits w (atTime u t)
  wtendsto_atTime {I : Type} [Period] {w : Wt (S3.Freq × I)} {u} (hu : Fits (spread w * temp 1) u)
    (t) : WTendsto w (atTime u) (𝓝 t) (atTime u t)
  continuous_atTime {I : Type} [Period] {w : Wt (S3.Freq × I)} {u}
    (hu : Fits (spread w * temp 1) u) :
      Continuous (atTime u)
  continuous_wnorm_atTime {I : Type} [Period] {w : Wt (S3.Freq × I)} {u}
    (hu : Fits (spread w * temp 1) u) :
      Continuous (fun t => wnorm w (atTime u t))
  hasSum_atTime {I : Type} [Period] {w : Wt (S3.Freq × I)} {u} (hu : Fits (spread w * temp 1) u)
    (t p) :
      HasSum (fun k => tmode k t * fiber k u p) (atTime u t p)

  fits_atTime_one {I : Type} [Period] {u : CField I} (hu : Fits (temp 1) u)
    (t) : Fits 1 (atTime u t)
  wtendsto_atTime_one {I : Type} [Period] {u : CField I} (hu : Fits (temp 1) u)
    (t) : WTendsto 1 (atTime u) (𝓝 t) (atTime u t)
  continuous_atTime_one {I : Type} [Period] {u : CField I} (hu : Fits (temp 1) u) :
      Continuous (atTime u)
  continuous_wnorm_atTime_one {I : Type} [Period] {u : CField I} (hu : Fits (temp 1) u) :
      Continuous (fun t => wnorm 1 (atTime u t))

  -- Continuity with respect to changes of the series itself
  bd_atTime {I : Type} [Period] (w : Wt (S3.Freq × I)) (t : ℝ) :
      Bd (spread w * temp 1) w (LinearMap.proj t ∘ₗ atTime) 4

export Time.CEval (ball_atTime ball_atTime_scaled ball_atTime_sub ball_atTime_one
  ball_atTime_sub_one fits_atTime wtendsto_atTime continuous_atTime continuous_wnorm_atTime
  hasSum_atTime fits_atTime_one wtendsto_atTime_one continuous_atTime_one
  continuous_wnorm_atTime_one bd_atTime)

/-! ## Differentiation -/

class Time.TimeDeriv : Prop where
  timeDeriv_apply {I : Type} [Period] (u : TField I) (p) :
      timeDeriv u p = -Complex.I * tau p.1 * u p
  rowFin_timeDeriv {I : Type} [Period] : (timeDeriv (I := I)).RowFin
  colFin_timeDeriv {I : Type} [Period] : (timeDeriv (I := I)).ColFin
  dag_timeDeriv {I : Type} [Period] : (timeDeriv (I := I))† = -timeDeriv
  energy_timeDeriv {I : Type} [Period] (w : Wt (ℤ × I)) :
      Energy (w * tSob 1) w (fun _ : Unit => timeDeriv)
  mbd_timeDeriv {I : Type} [Period] (s) :
      MBd (tSob (s+1)) (tSob s) (timeDeriv (I := I)) 1

export Time.TimeDeriv (timeDeriv_apply rowFin_timeDeriv colFin_timeDeriv dag_timeDeriv
  energy_timeDeriv mbd_timeDeriv)

class Time.TDeriv : Prop where
  deriv_timeCoeff {I : Type} [Period] {f g : ℝ → Arr I}
    (hp : Function.Periodic f Period.len) (hg : EachL2 g)
    (hd : ∀ t i, HasDerivAt (fun s => f s i) (g t i) t) :
      timeDeriv (timeCoeff f) = timeCoeff g
  fits_deriv_timeCoeff {I : Type} [Period] {f g : ℝ → Arr I}
    [Countable I] (hp : Function.Periodic f Period.len)
    {w} (hf : TL2 w f) (hg : TL2 w g)
    (hd : ∀ t i, HasDerivAt (fun s => f s i) (g t i) t) :
      Fits (tspread w * tSob 1) (timeCoeff f)

  deriv_timeFn {I : Type} [Period] {w : Wt I} {u} (hu : Fits (tspread w * tSob 2) u) (t i) :
      HasDerivAt (fun s => timeFn u s i) (timeFn (timeDeriv u) t i) t
  deriv_pair_timeFn {I : Type} [Period] {w : Wt I} {u} (hu : Fits (tspread w * tSob 2) u)
    {v} (hv : Fits (tspread w⁻¹ * tSob 2) v) (t) :
      HasDerivAt (fun s => pair (timeFn u s) (timeFn v s))
        (pair (timeFn (timeDeriv u) t) (timeFn v t) +
          pair (timeFn u t) (timeFn (timeDeriv v) t)) t
  deriv_wnorm_sq_timeFn {I : Type} [Period] {w : Wt I} {u} (hu : Fits (tspread w * tSob 2) u) (t) :
      HasDerivAt (fun s => wnorm w (timeFn u s) ^ 2)
        (2 * (wpair w (timeFn u t) (timeFn (timeDeriv u) t)).re) t

  deriv_timeFn_one {I : Type} [Period] {u : TField I} (hu : Fits (tSob 2) u) (t i) :
      HasDerivAt (fun s => timeFn u s i) (timeFn (timeDeriv u) t i) t
  deriv_pair_timeFn_one {I : Type} [Period] {u : TField I} (hu : Fits (tSob 2) u)
    {v} (hv : Fits (tSob 2) v) (t) :
      HasDerivAt (fun s => pair (timeFn u s) (timeFn v s))
        (pair (timeFn (timeDeriv u) t) (timeFn v t) +
          pair (timeFn u t) (timeFn (timeDeriv v) t)) t
  deriv_wnorm_sq_timeFn_one {I : Type} [Period] {u : TField I} (hu : Fits (tSob 2) u) (t) :
      HasDerivAt (fun s => wnorm 1 (timeFn u s) ^ 2)
        (2 * (pair (timeFn u t) (timeFn (timeDeriv u) t)).re) t

export Time.TDeriv (deriv_timeCoeff fits_deriv_timeCoeff deriv_timeFn deriv_pair_timeFn
  deriv_wnorm_sq_timeFn deriv_timeFn_one deriv_pair_timeFn_one deriv_wnorm_sq_timeFn_one)

class Time.CDeriv : Prop where
  deriv_byTime {I : Type} [Period] {f g : ℝ → SField I}
    (hp : Function.Periodic f Period.len) (hg : EachL2 g)
    (hd : ∀ t i, HasDerivAt (fun s => f s i) (g t i) t) :
      frameOp 0 (byTime f) = byTime g
  fits_deriv_byTime {I : Type} [Period] {f g : ℝ → SField I}
    [Countable I] (hp : Function.Periodic f Period.len)
    {w} (hf : TL2 w f) (hg : TL2 w g)
    (hd : ∀ t i, HasDerivAt (fun s => f s i) (g t i) t) :
      Fits (spread w * temp 1) (byTime f)

  deriv_atTime {I : Type} [Period] {w : Wt (S3.Freq × I)} {u} (hu : Fits (spread w * temp 2) u)
    (t i) :
      HasDerivAt (fun s => atTime u s i) (atTime (frameOp 0 u) t i) t
  deriv_pair_atTime {I : Type} [Period] {w : Wt (S3.Freq × I)} {u} (hu : Fits (spread w * temp 2) u)
    {v} (hv : Fits (spread w⁻¹ * temp 2) v) (t) :
      HasDerivAt (fun s => pair (atTime u s) (atTime v s))
        (pair (atTime (frameOp 0 u) t) (atTime v t) +
          pair (atTime u t) (atTime (frameOp 0 v) t)) t
  deriv_wnorm_sq_atTime {I : Type} [Period] {w : Wt (S3.Freq × I)} {u}
    (hu : Fits (spread w * temp 2) u)
    (t) :
      HasDerivAt (fun s => wnorm w (atTime u s) ^ 2)
        (2 * (wpair w (atTime u t) (atTime (frameOp 0 u) t)).re) t

  deriv_atTime_one {I : Type} [Period] {u : CField I} (hu : Fits (temp 2) u) (t i) :
      HasDerivAt (fun s => atTime u s i) (atTime (frameOp 0 u) t i) t
  deriv_pair_atTime_one {I : Type} [Period] {u : CField I} (hu : Fits (temp 2) u)
    {v} (hv : Fits (temp 2) v) (t) :
      HasDerivAt (fun s => pair (atTime u s) (atTime v s))
        (pair (atTime (frameOp 0 u) t) (atTime v t) +
          pair (atTime u t) (atTime (frameOp 0 v) t)) t
  deriv_wnorm_sq_atTime_one {I : Type} [Period] {u : CField I} (hu : Fits (temp 2) u) (t) :
      HasDerivAt (fun s => wnorm 1 (atTime u s) ^ 2)
        (2 * (pair (atTime u t) (atTime (frameOp 0 u) t)).re) t

export Time.CDeriv (deriv_byTime fits_deriv_byTime deriv_atTime deriv_pair_atTime
  deriv_wnorm_sq_atTime deriv_atTime_one deriv_pair_atTime_one deriv_wnorm_sq_atTime_one)

class Time.Joint : Prop where
  fits_full_iff {I : Type} [Period] {u : CField I} {s} (hs : 0 ≤ s) :
      Fits (full s) u ↔ Fits (cspat s) u ∧ Fits (temp s) u
  ball_full {I : Type} [Period] {u : CField I} {s} (hs : 0 ≤ s) {A B}
    (hu : Ball (cspat s) u A) (hv : Ball (temp s) u B) :
      Ball (full s) u (2 ^ s * (A+B))
  cspat_mul_temp_le_full {I : Type} [Period] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      cspat (I := I) a * temp b ≤ full (a+b)

  ball_atTime_spat {I : Type} [Period] {u : CField I} {s} (hs : 0 ≤ s)
    {A} (hu : Ball (full (s+1)) u A) (t) :
      Ball (spat s) (atTime u t) (4 * A)
  fits_atTime_spat {I : Type} [Period] {u : CField I} {s} (hs : 0 ≤ s)
    (hu : Fits (full (s+1)) u) (t) :
      Fits (spat s) (atTime u t)

  fits_full_byTime {I : Type} [Period] [Countable I] {f : ℝ → SField I}
    {g} (hp : Function.Periodic f Period.len)
    (hf : TL2 (spat 1) f) (hg : TL2 1 g)
    (hd : ∀ t p, HasDerivAt (fun s => f s p) (g t p) t) :
      Fits (full 1) (byTime f)
  fits_full_byTime_finite {I : Type} [Period] [Countable I] {f : ℝ → SField I}
    (hp : Function.Periodic f Period.len)
    (hs : {p | ∃ t, f t p ≠ 0}.Finite)
    (hc : ∀ p, ContDiff ℝ 1 (fun t => f t p)) :
      Fits (full 1) (byTime f)

export Time.Joint (fits_full_iff ball_full cspat_mul_temp_le_full ball_atTime_spat fits_atTime_spat
  fits_full_byTime fits_full_byTime_finite)

/-! ## Physical slices -/

class Time.Physical : Prop where
  byTime_scoeff {I : Type} [Period] [Fintype I] {f : ESU → Arr I} (hf : Integrable f cylVol) :
      byTime (fun t => scoeff (fun q => f (t,q))) = coeff f
  tl2_scoeff {I : Type} [Period] [Fintype I] {f : ESU → Arr I} (hf : MemLp f 2 cylVol) :
      TL2 1 (fun t => scoeff (fun q => f (t,q)))
  atTime_coeff_ae {I : Type} [Period] [Fintype I] {f : ESU → Arr I} (hf : MemLp f 2 cylVol) :
      ∀ᵐ t ∂timeVol, atTime (coeff f) t = scoeff (fun q => f (t,q))
  atTime_coeff {I : Type} [Period] [Fintype I] {f : ESU → Arr I}
    (hp : Per f) (hc : Continuous f) (t) :
      atTime (coeff f) t = scoeff (fun q => f (t,q))

  slice_ae {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) :
      ∀ᵐ t ∂volume, SRep (atTime u t) (fun q => f (t,q))
  slice {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) (hc : Continuous f) (t) :
      SRep (atTime u t) (fun q => f (t,q))

  of_slice {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits 1 u)
    {f : ESU → Arr I} (hp : Per f) (hf : MemLp f 2 cylVol)
    (h : ∀ᵐ t ∂timeVol, SRep (atTime u t) (fun q => f (t,q))) :
      CRep u f
  stoFn_atTime {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits (full 3) u) (t q) :
      stoFn (atTime u t) q = toFn u (t,q)

  atTime_matrixOp_ae {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits 1 u)
    {J : Type} [Fintype J] {F : ESU → Matrix J I ℂ}
    (hF : MemLp F ⊤ cylVol) :
      ∀ᵐ t ∂timeVol,
        atTime (matrixOp F u) t = smatrixOp (fun q => F (t,q)) (atTime u t)
  atTime_scalarOp_ae {I : Type} [Period] [Fintype I] {u : CField I} (hu : Fits 1 u)
    {f : ESU → ℂ} (hf : MemLp f ⊤ cylVol) :
      ∀ᵐ t ∂timeVol,
        atTime (scalarOp f u) t = sscalarOp (fun q => f (t,q)) (atTime u t)

export Time.Physical (byTime_scoeff tl2_scoeff atTime_coeff_ae atTime_coeff stoFn_atTime
  atTime_matrixOp_ae atTime_scalarOp_ae)

namespace CRep
export Time.Physical (slice_ae slice of_slice)
end CRep

class Time.Band : Prop where
  fiber_coeff {I : Type} [Period] [Fintype I] {f : ESU → Arr I} (hf : Integrable f cylVol) (k) :
      fiber k (coeff f) = scoeff (fun q i => tcoeff (fun t => f (t,q) i) k)
  fiber_rep {I : Type} [Period] [Fintype I] {u : CField I} {f} (hf : CRep u f) (k) :
      SRep (fiber k u) (fun q i => tcoeff (fun t => f (t,q) i) k)

  matrixOp_vanish {I J : Type} [Period] [Fintype I] [Fintype J]
    {F : ESU → Matrix J I ℂ} (hF : MemLp F 2 cylVol)
    (k l) (h : ∀ i, fiber (k-l) (coeff (fun x j => F x j i)) = 0) :
      fiberBlock k l (matrixOp F) = 0
  matrixOp_vanish' {I J : Type} [Period] [Fintype I] [Fintype J]
    {F : ESU → Matrix J I ℂ} (hF : MemLp F 2 cylVol)
    (k l) (h : fiber (k-l) (coeff (fun x (p : J × I) => F x p.1 p.2)) = 0) :
      fiberBlock k l (matrixOp F) = 0

  scalarOp_vanish {I : Type} [Period] [Fintype I] {f : ESU → ℂ} (hf : MemLp f 2 cylVol)
    (k l) (h : fiber (k-l) (coeff (fun x (_ : Unit) => f x)) = 0) :
      fiberBlock k l (scalarOp (I := I) f) = 0

export Time.Band (fiber_coeff matrixOp_vanish matrixOp_vanish' scalarOp_vanish)

namespace CRep
export Time.Band (fiber_rep)
end CRep

/-! ## Elementary operations -/

class Time.Elementary : Prop where
  byTime_inject {I : Type} [Period] (k) (v : SField I) :
      byTime (fun t => tmode k t • v) = inject k v
  atTime_inject {I : Type} [Period] (k) (v : SField I) (t) :
      atTime (inject k v) t = tmode k t • v
  atTime_unit {I : Type} [Period] (p : CIdx × I) (t) :
      atTime (unit p) t = tmode p.1.1 t • unit (p.1.2, p.2)
  byTime_sbarOp {I : Type} [Period] (f : ℝ → SField I) :
      byTime (fun t => sbarOp (f t)) = barOp (byTime f)
  bar {I : Type} [Period] {u : CField I} (hu : Sliceable u) :
      Sliceable (barOp u)
  atTime_barOp {I : Type} [Period] {u : CField I} (hu : Sliceable u) (t) :
      atTime (barOp u) t = sbarOp (atTime u t)

  byTime_shift {I : Type} [Period] {f : ℝ → SField I} (hp : Function.Periodic f Period.len)
    (hf : EachL2 f) (s) :
      byTime (fun t => f (t+s)) = shiftOp s (byTime f)
  atTime_shiftOp {I : Type} [Period] {w} {u : CField I} (hu : Fits (spread w * temp 1) u) (s t) :
      atTime (shiftOp s u) t = atTime u (t+s)
  atTime_shiftOp_one {I : Type} [Period] {u : CField I} (hu : Fits (temp 1) u) (s t) :
      atTime (shiftOp s u) t = atTime u (t+s)

  atTime_mirrorOp {I : Type} [Period] (u : CField I) (t) :
      atTime (mirrorOp u) t = smirrorOp (atTime u t)
  atTime_oppositeOp {I : Type} [Period] (u : CField I) (t) :
      atTime (oppositeOp u) t = soppositeOp (atTime u t)
  atTime_frameOp_succ {I : Type} [Period] (i : Fin 3) (u : CField I) (t) :
      atTime (frameOp i.succ u) t = sframeOp i (atTime u t)

  byTime_rowFin {I J : Type} [Period] {T : SOp I J} (hT : T.RowFin) (f : ℝ → SField I) :
      byTime (fun t => T (f t)) = fiberOp (fun _ => T) (byTime f)
  atTime_rowFin {I J : Type} [Period] {T : SOp I J} (hT : T.RowFin) (u : CField I) (t) :
      atTime (fiberOp (fun _ => T) u) t = T (atTime u t)

export Time.Elementary (byTime_inject atTime_inject atTime_unit byTime_sbarOp atTime_barOp
  byTime_shift atTime_shiftOp atTime_shiftOp_one atTime_mirrorOp atTime_oppositeOp
  atTime_frameOp_succ byTime_rowFin atTime_rowFin)

namespace Sliceable
export Time.Elementary (bar)
end Sliceable

/-! ## Instantaneous operators

`instantOp S` forms a spacetime operator from a path of spatial operators.
Think multiplication by the time-dependent matrix S. Each full frequency
entry is a temporal Fourier coefficient (Toeplitz). Like `matrixOp`, this
uses linearly extended integration. As usual the action on arrays via
matrix application should be used with domain care.

`RowPath S` assumes S periodic, entrywise continuous and spatial rows
finite (uniformly over the timeline). Then the instantaneous action is
valid on all `Sliceable` inputs, with exact slicing at every t under the
additional hypothesis of differentiability.

`LocalTime X S` assumes X instantaneous from S, and *also* row and
column finite in the full frequency indices. This is a particularly
tractable class of local-in-time operators. The S entries are trigonometric
polynomials.
-/

section
variable {I J : Type}

def pathDiff (S : ℝ → SOp I J) (t : ℝ) : SOp I J :=
  ⟨fun q p => deriv (fun s => (S s).get q p) t⟩

variable [Period]

/-- Assemble a time-dependent family of spatial operators. -/
def instantOp : (ℝ → SOp I J) →ₗ[ℂ] COp I J where
  toFun S := ⟨fun q p =>
    (√Period.len : ℂ)⁻¹ *
    tcoeff (fun t => (S t).get (q.1.2, q.2) (p.1.2, p.2)) (q.1.1 - p.1.1)⟩
  map_add' S T := MatOp.ext fun q p => by
    let f (X : ℝ → SOp I J) := fun t => (X t).get (q.1.2, q.2) (p.1.2, p.2)
    change _ * tcoeff (f S + f T) _ = _
    rw [map_add, Pi.add_apply, mul_add]
    rfl
  map_smul' c S := MatOp.ext fun q p => by
    let f := fun t => (S t).get (q.1.2, q.2) (p.1.2, p.2)
    change _ * tcoeff (c • f) _ = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rfl

theorem instantOp_get (S : ℝ → SOp I J) (q p) :
    (instantOp S).get q p = (√Period.len : ℂ)⁻¹ *
      tcoeff (fun t => (S t).get (q.1.2, q.2) (p.1.2, p.2)) (q.1.1 - p.1.1) := rfl

attribute [irreducible] instantOp

theorem fiberBlock_instantOp (S : ℝ → SOp I J) (k l) :
    fiberBlock k l (instantOp S) = fiberBlock (k-l) 0 (instantOp S) := by
  ext
  simp only [fiberBlock_get, instantOp_get, sub_zero]

structure RowPath (S : ℝ → SOp I J) : Prop where
  periodic : Function.Periodic S Period.len
  cont (j i) : Continuous (fun t => (S t).get j i)
  finite (j) : {i | ∃ t, (S t).get j i ≠ 0}.Finite

structure LocalTime (X : COp I J) (S : ℝ → SOp I J) : Prop where
  periodic : Function.Periodic S Period.len
  cont (j i) : Continuous (fun t => (S t).get j i)
  eq : X = instantOp S
  rowFin : X.RowFin
  colFin : X.ColFin

end

class Time.Instant : Prop where
  instantOp_const {I J : Type} [Period] (T : SOp I J) :
      instantOp (fun _ => T) = fiberOp (fun _ => T)
  dag_instantOp {I J : Type} [Period] (S : ℝ → SOp I J) :
      (instantOp S)† = instantOp (fun t => (S t)†)
  barMat_instantOp {I J : Type} [Period] (S : ℝ → SOp I J) :
      barMat (instantOp S) = instantOp (fun t => sbarMat (S t))
  instantOp_col {I J : Type} [Period] (S : ℝ → SOp I J) (p) :
      (instantOp S).col p =
        byTime (fun t => tmode p.1.1 t • (S t).col (p.1.2, p.2))
  instantOp_congr {I J : Type} [Period] {S T : ℝ → SOp I J} (h : S =ᵐ[timeVol] T) :
      instantOp S = instantOp T
  matrixOp_instant {I J : Type} [Period] [Fintype I] [Fintype J] {F : ESU → Matrix J I ℂ}
    (hF : Integrable F cylVol) :
      matrixOp F = instantOp (fun t => smatrixOp (fun q => F (t,q)))

  comm_frameOp_zero_instantOp {I J : Type} [Period] {S : ℝ → SOp I J}
    (hp : Function.Periodic S Period.len)
    (hd : ∀ j i, ContDiff ℝ 1 (fun t => (S t).get j i)) :
      frameOp 0 ⊚ instantOp S - instantOp S ⊚ frameOp 0 = instantOp (pathDiff S)
  scalarOp_tchar_instantOp {I J : Type} [Period] (k : ℤ) (S : ℝ → SOp I J) :
      scalarOp (fun x => tchar k x.1) ⊚ instantOp S =
        instantOp S ⊚ scalarOp (fun x => tchar k x.1)
  shiftOp_instantOp {I J : Type} [Period] {S : ℝ → SOp I J}
    (hp : Function.Periodic S Period.len)
    (hc : ∀ j i, Continuous (fun t => (S t).get j i)) (s) :
      shiftOp s ⊚ instantOp S = instantOp (fun t => S (t+s)) ⊚ shiftOp s

  scalarOp_instant {I : Type} [Period] [Fintype I] {f : ESU → ℂ} (hf : Integrable f cylVol) :
      scalarOp (I := I) f = instantOp (fun t => sscalarOp (fun q => f (t,q)))
  scalarOp_time {I : Type} [Period] {f : ℝ → ℂ} (hf : Integrable f timeVol) :
      scalarOp (I := I) (fun x => f x.1) = instantOp (fun t => f t • 1)

export Time.Instant (instantOp_const dag_instantOp barMat_instantOp instantOp_col instantOp_congr
  matrixOp_instant comm_frameOp_zero_instantOp scalarOp_tchar_instantOp shiftOp_instantOp
  scalarOp_instant scalarOp_time)

class Time.Row : Prop where
  const {I J : Type} [Period] {T : SOp I J} (hT : T.RowFin) :
      RowPath (fun _ => T)

  rowFin {I J : Type} [Period] {S : ℝ → SOp I J} (h : RowPath S) (t) : (S t).RowFin
  each {I J : Type} [Period] {S : ℝ → SOp I J} (h : RowPath S) {f} (hf : EachL2 f) :
      EachL2 (fun t => S t (f t))
  appOK {I J : Type} [Period] {S : ℝ → SOp I J} (h : RowPath S) {u} (hu : Sliceable u) :
      (instantOp S).AppOK u
  ap_byTime {I J : Type} [Period] {S : ℝ → SOp I J} (h : RowPath S) {f} (hf : EachL2 f) :
      instantOp S (byTime f) = byTime (fun t => S t (f t))
  ap {I J : Type} [Period] {S : ℝ → SOp I J} (h : RowPath S) {u} (hu : Sliceable u) :
      Sliceable (instantOp S u)
  exact_slice {I J : Type} [Period] {S : ℝ → SOp I J} (h : RowPath S)
    (hd : ∀ j i, Differentiable ℝ (fun t => (S t).get j i))
    {u} (hu : Sliceable u) (t) :
      atTime (instantOp S u) t = S t (atTime u t)
  slice_ae {I J : Type} [Period] {S : ℝ → SOp I J} (h : RowPath S)
    [Countable J] {u} (hu : Sliceable u) :
      ∀ᵐ t ∂volume, atTime (instantOp S u) t = S t (atTime u t)

  mbd_iff {I J : Type} [Period] {S : ℝ → SOp I J} (h : RowPath S)
    [Countable I] [Countable J] (w z A) :
      MBd (spread w) (spread z) (instantOp S) A ↔ ∀ t, MBd w z (S t) A
  mbd_one_iff {I J : Type} [Period] {S : ℝ → SOp I J} (h : RowPath S)
    [Countable I] [Countable J] (A) :
      MBd 1 1 (instantOp S) A ↔ ∀ t, MBd 1 1 (S t) A

  smul {I J : Type} [Period] {S : ℝ → SOp I J} (h : RowPath S)
    {f : ℝ → ℂ} (hp : Function.Periodic f Period.len) (hc : Continuous f) :
      RowPath (fun t => f t • S t)

  mul {I J K : Type} [Period] {T : ℝ → SOp J K} {S : ℝ → SOp I J}
    (hT : RowPath T) (hS : RowPath S) :
      RowPath (fun t => T t ⊚ S t)
  compOK {I J K : Type} [Period] {T : ℝ → SOp J K} {S : ℝ → SOp I J} (hT : RowPath T)
    (hS : ∀ j i, MemLp (fun t => (S t).get j i) 2 timeVol) :
      (instantOp T).CompOK (instantOp S)
  mul_left {I J K : Type} [Period] {T : ℝ → SOp J K} {S : ℝ → SOp I J} (hT : RowPath T)
    (hS : ∀ j i, MemLp (fun t => (S t).get j i) 2 timeVol) :
      instantOp T ⊚ instantOp S = instantOp (fun t => T t ⊚ S t)
  mul_eq {I J K : Type} [Period] {T : ℝ → SOp J K} {S : ℝ → SOp I J}
    (hT : RowPath T) (hS : RowPath S) :
      instantOp T ⊚ instantOp S = instantOp (fun t => T t ⊚ S t)

namespace RowPath
export Time.Row (const rowFin each appOK ap_byTime ap exact_slice slice_ae mbd_iff mbd_one_iff smul
  mul compOK mul_left mul_eq)
end RowPath

class Time.Cutoff : Prop where
  scalarOp_time_byTime {I : Type} [Period] {a : ℝ → ℂ} (hp : Function.Periodic a Period.len)
    (hc : Continuous a) {f : ℝ → SField I} (hf : EachL2 f) :
      scalarOp (fun x => a x.1) (byTime f) = byTime (fun t => a t • f t)
  atTime_scalarOp_time {I : Type} [Period] {a : ℝ → ℂ} (hp : Function.Periodic a Period.len)
    (hd : Differentiable ℝ a)
    {u : CField I} (hu : Sliceable u) (t) :
      atTime (scalarOp (fun x => a x.1) u) t = a t • atTime u t
  sliceable_scalarOp_time {I : Type} [Period] {a : ℝ → ℂ} (hp : Function.Periodic a Period.len)
    (hc : Continuous a)
    {u : CField I} (hu : Sliceable u) :
      Sliceable (scalarOp (fun x => a x.1) u)

  scalarOp_time_instantOp {I J : Type} [Period] {a : ℝ → ℂ}
    (hp : Function.Periodic a Period.len) (hc : Continuous a)
    {S : ℝ → SOp I J}
    (hS : ∀ j i, MemLp (fun t => (S t).get j i) 2 timeVol) :
      scalarOp (fun x => a x.1) ⊚ instantOp S = instantOp (fun t => a t • S t)
  instantOp_scalarOp_time {I J : Type} [Period] {a : ℝ → ℂ}
    (hp : Function.Periodic a Period.len) (hc : Continuous a)
    {S : ℝ → SOp I J}
    (hS : ∀ j i, MemLp (fun t => (S t).get j i) 2 timeVol) :
      instantOp S ⊚ scalarOp (fun x => a x.1) = instantOp (fun t => a t • S t)

export Time.Cutoff (scalarOp_time_byTime atTime_scalarOp_time sliceable_scalarOp_time
  scalarOp_time_instantOp instantOp_scalarOp_time)

section
variable {I J : Type}

/-- Constant along simultaneous shifts of output and input time-frequencies. -/
def TimeToeplitz (X : COp I J) : Prop :=
  ∀ k l, fiberBlock k l X = fiberBlock (k-l) 0 X

variable [Period]

/-- Read slices, by the (formally) finite expansion from input time-frequency 0. -/
def readSlice (X : COp I J) (t : ℝ) : SOp I J :=
  ⟨fun q p => hsum (fun k => tchar k t * (fiberBlock k 0 X).get q p)⟩

theorem LocalTime.toeplitz {X : COp I J} {S} (h : LocalTime X S) :
    TimeToeplitz X := by
  rw [h.eq]
  exact fiberBlock_instantOp S

end

class Time.LocalTheory : Prop where
  row {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) : RowPath S
  finite_col {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) (i) :
      {j | ∃ t, (S t).get j i ≠ 0}.Finite
  slice_colFin {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) (t) : (S t).ColFin
  slice_rowFin {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) (t) : (S t).RowFin
  contDiff {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S)
    (j i) : ContDiff ℝ ∞ (fun t => (S t).get j i)

  ap {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) {u} (hu : Sliceable u) :
      Sliceable (X u)
  exact_slice {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S)
    {u} (hu : Sliceable u) (t) :
      atTime (X u) t = S t (atTime u t)
  ap_byTime {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) {f} (hf : EachL2 f) :
      X (byTime f) = byTime (fun t => S t (f t))

  dag {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) : LocalTime X† (fun t => (S t)†)
  bar {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) :
      LocalTime (barMat X) (fun t => sbarMat (S t))
  mul {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S)
    {K : Type} {Y : COp K I} {T} (g : LocalTime Y T) :
      LocalTime (X ⊚ Y) (fun t => S t ⊚ T t)
  smul {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) (c : ℂ) :
      LocalTime (c • X) (fun t => c • S t)
  neg {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) :
      LocalTime (-X) (fun t => -S t)
  add {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) {Y T} (g : LocalTime Y T) :
      LocalTime (X + Y) (fun t => S t + T t)
  sub {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) {Y T} (g : LocalTime Y T) :
      LocalTime (X - Y) (fun t => S t - T t)
  diff {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) :
      LocalTime (frameOp 0 ⊚ X - X ⊚ frameOp 0) (pathDiff S)
  shift {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) (a) :
      LocalTime (shiftOp a ⊚ X ⊚ shiftOp (-a)) (fun t => S (t+a))

  comm_scalar {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S)
    {a : ℝ → ℂ} (hp : Function.Periodic a Period.len)
    (hc : Continuous a) :
      X ⊚ scalarOp (fun x => a x.1) = scalarOp (fun x => a x.1) ⊚ X

  read {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) : readSlice X = S
  iff_eq {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) {Y T} (g : LocalTime Y T) :
      X = Y ↔ ∀ t, S t = T t
  support {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) (j i) :
      (∃ t, (S t).get j i ≠ 0) ↔ ∃ k, (fiberBlock k 0 X).get j i ≠ 0
  hasSum {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S) (t j i) :
      HasSum (fun k => tchar k t * (fiberBlock k 0 X).get j i) ((S t).get j i)
  eq_sum {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S)
    (t j i) (B : Finset ℤ) (hb : ∀ k, (fiberBlock k 0 X).get j i ≠ 0 → k ∈ B) :
      (S t).get j i = ∑ k ∈ B, tchar k t * (fiberBlock k 0 X).get j i

  mbd_iff {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S)
    [Countable I] [Countable J] (w z A) :
      MBd (spread w) (spread z) X A ↔ ∀ t, MBd w z (S t) A
  mbd_one_iff {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S)
    [Countable I] [Countable J] (A) :
      MBd 1 1 X A ↔ ∀ t, MBd 1 1 (S t) A
  mbd_spat_iff {I J : Type} [Period] {X : COp I J} {S} (h : LocalTime X S)
    [Countable I] [Countable J] (r s A) :
      MBd (cspat r) (cspat s) X A ↔ ∀ t, MBd (spat r) (spat s) (S t) A

  localTime {I J : Type} [Period]
    {X : COp I J} (h : TimeToeplitz X) (hr : X.RowFin) (hc : X.ColFin) :
      LocalTime X (readSlice X)
  timeToeplitz_iff {I J : Type} [Period] (X : COp I J) :
      TimeToeplitz X ↔
      ∀ k, scalarOp (fun x => tchar k x.1) ⊚ X = X ⊚ scalarOp (fun x => tchar k x.1)
  const {I J : Type} [Period] {T : SOp I J} (hr : T.RowFin) (hc : T.ColFin) :
      LocalTime (fiberOp (fun _ => T)) (fun _ => T)
  zero {I J : Type} [Period] :
      LocalTime (0 : COp I J) (fun _ => 0)
  sum {I J : Type} [Period] {K : Type} (s : Finset K) {X : K → COp I J} {S : K → ℝ → SOp I J}
    (h : ∀ k ∈ s, LocalTime (X k) (S k)) :
      LocalTime (∑ k ∈ s, X k) (fun t => ∑ k ∈ s, S k t)

  one {I : Type} [Period] : LocalTime (1 : COp I I) (fun _ => 1)
  localTime_frameOp_succ {I : Type} [Period] (i : Fin 3) :
      LocalTime (frameOp (I := I) i.succ) (fun _ => sframeOp i)
  localTime_mirrorOp {I : Type} [Period] :
      LocalTime (mirrorOp (I := I)) (fun _ => smirrorOp)
  localTime_oppositeOp {I : Type} [Period] :
      LocalTime (oppositeOp (I := I)) (fun _ => soppositeOp)
  localTime_tchar {I : Type} [Period] (k) :
      LocalTime (scalarOp (I := I) (fun x => tchar k x.1)) (fun t => tchar k t • 1)

namespace LocalTime
export Time.LocalTheory (row finite_col slice_colFin slice_rowFin contDiff ap exact_slice ap_byTime
  dag bar mul smul neg add sub diff shift comm_scalar read iff_eq support hasSum eq_sum mbd_iff
  mbd_one_iff mbd_spat_iff const zero sum one)
end LocalTime

namespace TimeToeplitz
export Time.LocalTheory (localTime)
end TimeToeplitz

export Time.LocalTheory (timeToeplitz_iff localTime_frameOp_succ localTime_mirrorOp
  localTime_oppositeOp localTime_tchar)

/-! ## Contract -/

class TimeAPI : Prop where
  scalar : Time.Scalar
  eachTheory : Time.EachTheory
  tL2Theory : Time.TL2Theory
  reassoc : Time.Reassoc
  tSlicing : Time.TSlicing
  cSlicing : Time.CSlicing
  tParseval : Time.TParseval
  cParseval : Time.CParseval
  tEval : Time.TEval
  cEval : Time.CEval
  timeDeriv : Time.TimeDeriv
  tDeriv : Time.TDeriv
  cDeriv : Time.CDeriv
  joint : Time.Joint
  physical : Time.Physical
  band : Time.Band
  elementary : Time.Elementary
  instant : Time.Instant
  row : Time.Row
  cutoff : Time.Cutoff
  localTheory : Time.LocalTheory

attribute [instance] TimeAPI.scalar TimeAPI.eachTheory TimeAPI.tL2Theory TimeAPI.reassoc
  TimeAPI.tSlicing TimeAPI.cSlicing TimeAPI.tParseval TimeAPI.cParseval TimeAPI.tEval TimeAPI.cEval
  TimeAPI.timeDeriv TimeAPI.tDeriv TimeAPI.cDeriv TimeAPI.joint TimeAPI.physical TimeAPI.band
  TimeAPI.elementary TimeAPI.instant TimeAPI.row TimeAPI.cutoff TimeAPI.localTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
