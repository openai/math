module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Menu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveAngle

/-!
# Circular logarithms

Reflecting proof (ADS). In the classical part of
the delay, the geometry can introduce *simple* separation roots, or the root can
be persistent. At the simple roots (and in the through delay and the diagonal
term) one has to integrate against the circular logarithm.

We give tools to work directly with the delays defined by `clog`, where liftability
across the singularity is restored with a change of variables; and to approximate
them at specified prices by clipped kernels. This lets us handle the singular
kernels separately from the other operations on profiles, e.g., Fourier analysis.

* `CLogTheory`: contract.
* `Bowl.root`: natural period **4π** in the trigonometry. The lemmas include varying
  the root continuously (mod 4π) on arcs.
* Fourier formulas use the negative sign for the coefficient integral, and
  always probability measure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

section
variable [Zoom]

/-- Pulled-back kernel used by `clog`. -/
def clogWeight (v : K) : K :=
  (1 - K.cos v) * K.log |2 * K.sin ((v - K.sin v)/2)|

/-- Circular log multiplier at a root `a`. At zero frequency this is zero. -/
def coefClog (a k : K) : KC :=
  (-(2*|k|)⁻¹ : K) • KC.phase (-(k*a))

/-- With the hit factor `1−cos t`. -/
def coefHitLog (a k : K) : KC :=
  coefClog a k - (coefClog a (k-1) + coefClog a (k+1))/2

/-- Symmetric regularization of log-absolute-value. -/
def clipL (ε x : K) : K :=
  K.log (ε^2 + x^2) / 2

/-- Regularized circular logarithm, root at zero. -/
def roundSin (ε t : K) : K :=
  clipL ε (2 * K.sin (t/2))

open Classical in
/-- Kernel approximating `flatDelay`. -/
def flatReg (ε ℓ : K) (a b : Bowl) (t : K) : K :=
  (1 - K.cos t) *
    (roundSin ε t - 1 -
      if a.Opp b then K.log ℓ else clipL ε (a.sep b t))

/-- Kernel approximating `thruDelay`. -/
def thruReg (ε t : K) : K :=
  (1 - K.cos t) * (roundSin ε t - roundSin ε (t-K.pi) - 1/2)

open Classical in
/-- Flat delay multiplier at zero frequency. -/
def flatMean (ℓ : K) (a b : Bowl) : K :=
  if a.Opp b then -1/2 - K.log ℓ
  else -K.log (a.span b) + ((a.τ-b.τ)/a.span b)^2 + (K.log 2 - 1)

end

local macro "∀shape " A:ident R:ident ", " b:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $b)

class CLogTheory : Prop where
  /- Geometry. -/
  span_nonneg [Zoom] (a b : Bowl) : 0 ≤ a.span b
  span_eq_zero [Zoom] (a b : Bowl) : a.span b = 0 ↔ a.Opp b
  root_spec [Zoom] (a b : Bowl) :
    |a.root b| ≤ 2*K.pi ∧
    K.cos (a.root b/2) * a.span b = a.β + b.β ∧
    K.sin (a.root b/2) * a.span b = a.τ - b.τ
  sep_eq [Zoom] (a b : Bowl) (t : K) :
    a.sep b t = a.span b * K.sin ((t-a.root b)/2)
  root_arc [Zoom] {a b : K → Bowl} {s p : ℝ}
      (ht : Arc (fun u => (a u).τ - (b u).τ))
      (hb : Arc (fun u => (a u).β + (b u).β))
      (hs : Low s ((a 0).span (b 0))) (hp : 0 ≤ p)
      (hdt : ∀ u ∈ delta, High (s+p) (((a u).τ - (b u).τ) - ((a 0).τ - (b 0).τ)))
      (hdb : ∀ u ∈ delta, High (s+p) (((a u).β + (b u).β) - ((a 0).β + (b 0).β))) :
    Arc (fun u => (a u).span (b u)) ∧
      ∃ r : K → K, Arc r ∧ r 0 = (a 0).root (b 0) ∧
        ∀ u ∈ delta, High p (r u - r 0) ∧
          KC.phase (r u / 2) = KC.phase ((a u).root (b u)/2)
  root_lifts_post [Zoom] {X R A S : Type} [Reps X R] [Reps A S]
      {a b : X → Bowl} {U : Set X}
      (ht : LiftsOn (fun x => (a x).τ - (b x).τ) U)
      (hb : LiftsOn (fun x => (a x).β + (b x).β) U)
      (hs : ∀ x ∈ U, ¬ (a x).Opp (b x))
      {f : X → K → A} (hf : LiftsOn (Function.uncurry f) (Prod.fst ⁻¹' U))
      (hp : ∀ x ∈ U, PeriodicAngle (f x)) :
    LiftsOn (fun x => f x ((a x).root (b x))) U

  /- Clipped logs. -/
  price_clipL [Zoom] (ε x : K) : Price 0 (clipL ε x)
  arc_clipL [Zoom] {ε : K} (he : 0 < ε) {x : K → K} (hx : Arc x)
      (hi : ∀ u ∈ delta, High 0 ((x u - x 0)/(ε+|x 0|))) :
    Arc (fun u => clipL ε (x u))
  /-- Difference estimate with arbitrary regularization.
  In particular, if x is large compared with d and x−y, this
  gains the full price of relative precision. -/
  price_clipL_sub [Zoom] {p : ℝ} {ε d x y : K} (he : 0 < ε)
      (hd : Price p d) (hxy : Price p (x-y)) :
    Price p ((|d| + |x|) * (clipL ε x - clipL ε y))
  lifts_clipL [Zoom] {ε : K} (he : 0 < ε) : Lifts (clipL ε)
  periodic_roundSin [Zoom] (ε : K) : PeriodicAngle (roundSin ε)
  periodic_flatReg [Zoom] (ε ℓ : K) (a b : Bowl) : PeriodicAngle (flatReg ε ℓ a b)
  periodic_thruReg [Zoom] (ε : K) : PeriodicAngle (thruReg ε)

  /- Liftability and regularization. -/
  lifts_clogWeight [Zoom] : Lifts clogWeight
  lifts_clog : ∀ [Zoom], ∀shape A S, ∀ {X R : Type} [Reps X R] {U : Set X}
      {m : X → K → A} {a : X → K},
    LiftsOn (Function.uncurry m) (Prod.fst ⁻¹' U) → LiftsOn a U →
    LiftsOn (fun x => clog (a x) (m x)) U
  lifts_hitLog : ∀ [Zoom], ∀shape A S, ∀ {X R : Type} [Reps X R] {U : Set X}
      {m : X → K → A} {a ψ : X → K},
    LiftsOn (Function.uncurry m) (Prod.fst ⁻¹' U) → LiftsOn a U → LiftsOn ψ U →
    LiftsOn (fun x => hitLog (a x) (m x) (ψ x)) U
  price_clog : ∀ [Zoom], ∀shape A S, ∀ {m : K → A} {p : ℝ},
    Lifts m → Price p m → ∀ a, Price p (clog a m)
  clog_approx : ∀ [Zoom], ∀shape A S, ∀ {m : K → A} {p q : ℝ} {ε : K},
    PeriodicAngle m → Lifts m → Price q m → 0 < ε → Price p ε →
    ∀ a, Price (p+q) (clog a m - ∫ᶻ t, roundSin ε (t-a) • m t ∂circleZ)
  flatDelay_approx : ∀ [Zoom], ∀shape A S, ∀ {m : K → A} {p q s : ℝ} {ε : K} {a b : Bowl},
    PeriodicAngle m → Lifts m → Price q m → 0 < ε → Price p ε →
    0 ≤ s → (a.Opp b ∨ Low s (a.span b)) →
    ∀ ℓ ψ, Price (p-s+q)
      (flatDelay ℓ a b m ψ - ∫ᶻ t, flatReg ε ℓ a b t • m (ψ-t) ∂circleZ)
  thruDelay_approx : ∀ [Zoom], ∀shape A S, ∀ {m : K → A} {p q : ℝ} {ε : K},
    PeriodicAngle m → Lifts m → Price q m → 0 < ε → Price p ε →
    ∀ ψ, Price (p+q)
      (thruDelay m ψ - ∫ᶻ t, thruReg ε t • m (ψ-t) ∂circleZ)
  hitLog_congr [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      {a b : K} (h : KC.phase a = KC.phase b) {m : K → A} (hp : PeriodicAngle m) :
    hitLog a m = hitLog b m

  /- Fourier formulas. -/
  clog_mode [Zoom] {k : K} (hk : IntK k) (a : K) :
    clog a (fun t => KC.phase (-(k*t))) = coefClog a k
  hitLog_mode [Zoom] {k : K} (hk : IntK k) (a ψ : K) :
    hitLog a (fun t => KC.phase (k*t)) ψ = coefHitLog a k * KC.phase (k*ψ)
  modeZ_hitLog [Zoom] {k : K} (hk : IntK k)
      {m : K → KC} (hp : PeriodicAngle m) (hm : Lifts m) (a : K) :
    modeZ (hitLog a m) k = coefHitLog a k * modeZ m k
  hit_const [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      (x : A) (ψ : K) :
    hit (fun _ => x) ψ = x
  hitLog_const [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      (a : K) (x : A) (ψ : K) :
    hitLog a (fun _ => x) ψ = (K.cos a / 2) • x
  coefHitLog_zero [Zoom] {k : K} (hk : 2 ≤ |k|) :
    coefHitLog 0 k = KC.ofK (1/(2 * |k| * (k^2-1)))
  flatDelay_const [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      (ℓ : K) (a b : Bowl) (x : A) (ψ : K) :
    flatDelay ℓ a b (fun _ => x) ψ = flatMean ℓ a b • x
  thruDelay_const [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      (x : A) (ψ : K) :
    thruDelay (fun _ => x) ψ = (1/2:K) • x
  abs_hitLog_le [Zoom] {m : K → K} {B : K}
      (hm : Lifts m) (h : ∀ x, |m x| ≤ B) (a ψ : K) :
    |hitLog a m ψ| ≤ 8*B
  norm_hitLog_le [Zoom] {m : K → KC} {B : K}
      (hm : Lifts m) (h : ∀ x, (m x).abs ≤ B) (a ψ : K) :
    (hitLog a m ψ).abs ≤ 8*B

namespace Bowl
export CLogTheory (span_nonneg span_eq_zero root_spec sep_eq root_arc root_lifts_post)
end Bowl

export CLogTheory (price_clipL arc_clipL price_clipL_sub lifts_clipL periodic_roundSin
  periodic_flatReg periodic_thruReg lifts_clogWeight lifts_clog lifts_hitLog price_clog
  clog_approx flatDelay_approx thruDelay_approx hitLog_congr clog_mode hitLog_mode modeZ_hitLog
  hit_const hitLog_const coefHitLog_zero flatDelay_const thruDelay_const abs_hitLog_le
  norm_hitLog_le)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
