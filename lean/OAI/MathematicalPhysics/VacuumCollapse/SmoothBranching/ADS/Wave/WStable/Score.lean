module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuarticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block

/-!
# Secular splice in oscillator variables

For use along an almost fixed pump in the reflecting construction
(ADS hstable; see also `Splice`). The certificate here works in the
full wave space, and includes control on observation by the optical
delay. Pinning the growth rate Reynolds-style by quadratic forms allows
us to cross the splice to a finite frequency cutoff despite leakage
at that cutoff.

Time points into the past and measures ordinary cylinder time.
We keep positive-frequency amplitudes (future convention); thus
these formulas go with *negative* reversal frequency. We work
real-linearly: a pair of a mode and its conjugate is always excited
together.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped Matrix

section

variable [Zoom]

/-- Background inputs. `α` denotes the pump amplitude (glow),
`d0` and `ω` are *unscaled*, `wave` gives the instantaneous wave
after dividing by `α`, and `σ` sets the target rate. -/
structure Staff where
  α : K
  d0 : K
  «ω» : Fin 3 → K
  wave : K → WallOsc
  σ : K

namespace Staff
variable [OptNorm] (f : Staff)

def rate : K :=
  f.α ^ 2 * (2 * K.real qOpt) / K.pi

def rhs [SecNorm] (t : K) (x : WallOsc) : WallOsc :=
  let y := f.wave t
  (-KC.I) • f.rate •
    ((2 : K) • G3 x y y + G3 y y x - f.d0 • wEnergy x - wAng f.ω x)

/-- Broad ray of unit frequency through the center at zero,
propagating in direction `-n`. (`n` is a past heading.) -/
def probe (n : KS2) : Zond :=
  twBroad 0 ((2 : K) • momUnit (-n))

def ping (t : K) (n : KS2) (x : WallOsc) : K :=
  4 * K.real qOpt * f.α / K.sqrt f.σ * (optic (f.wave t) x (probe n)).re

end Staff

structure Score (n : ℕ) where
  gamma : K
  G : K → WallOsc → WallOsc
  row : K → Fin n → WallOsc
  seed : Fin n → WallOsc
  A : Matrix (Fin n) (Fin n) K

def ipR (x y : WallOsc) : K := (kip2 x y).re

namespace Score

variable {n : ℕ} (s : Score n)

def energy (t : K) (x : WallOsc) : K := ipR x (s.G t x)

def l (t : K) (x : WallOsc) (i : Fin n) : K := ipR (s.row t i) x

def hit [OptNorm] (f : Staff) (t : K) (v : KS2) (i : Fin n) : K :=
  f.ping t v (-KC.I • s.row t i)

end Score
end

variable [Request] [Design] [Block]

namespace Score
variable {n : ℕ}

def discFee : ℝ := -0.996 * s 600

/-- Symmetric correction of low frequencies only; acts uniformly on
arbitrary-band waves. The joint lift allows application to families
of input modes. -/
structure Backbone (s : Score n) : Prop where
  pos_G (t) {x} : Pos x → Pos (s.G t x)
  self_G (t) {x y} : Pos x → Pos y → ipR x (s.G t y) = ipR (s.G t x) y
  inv_G (t) {x} : Pos x → winvert (s.G t x) = s.G t (winvert x)
  band_G (t) {x} : Pos x → Band (c 170) (s.G t x - x)
  norm_G (t) {x} : Pos x → knorm2 (s.G t x) ≤ mon (-(c 60 : ℝ)) * knorm2 x
  hol_G (t) {x y} : Pos x → Pos y →
    Hol (fun r => ipR x (s.G r y)) (disc discFee t)
  lifts_G {α R : Type} [Reps α R] {p : ℝ} {x : α → WallOsc} :
    Lifts (Function.uncurry x) → (∀ i, Pos (x i)) → (∀ i, Band p (x i)) →
      Lifts (fun a : K × α × Sp => s.G a.1 (x a.2.1) a.2.2)
  psd (t) {x} : Pos x → 0 ≤ s.energy t x

structure Note (x : WallOsc) : Prop where
  pos : Pos x
  inv : winvert x = -x
  band : Band (c 170) x
  norm : knorm2 x ≤ mon (-(c 60 : ℝ))

structure Register (s : Score n) : Prop where
  row_note (t i) : Note (s.row t i)
  lifts_row (i) : Lifts (Function.uncurry (fun t => s.row t i))
  hol_l (t i) {x} : Pos x → Hol (fun r => s.l r x i) (disc discFee t)
  seed_note (i) : Note (s.seed i)
  right_inv (i j) : s.l 0 (s.seed i) j = if i = j then 1 else 0
  norm_A (i j) : |s.A i j| ≤ mon (-(c 60 : ℝ))
  gamma_range : 0.900 ≤ s.gamma ∧ s.gamma ≤ 0.949
  expansion {u : Fin n → K} : u ≠ 0 → s.gamma * (u ⬝ᵥ u) < u ⬝ᵥ (s.A *ᵥ u)

end Score

variable [OptNorm]

def Staff.Hilbert (f : Staff) : Prop :=
  ∀ (t v) {x}, Pos x → |f.ping t v x| ≤ mon (-(c 60 : ℝ)) * knorm2 x

namespace Score

variable [SecNorm] {n : ℕ}

/-- Secular splice certificate. Correction plus unstable coordinates
control the norm. At rate `gamma`, both the energy growth inequality
and the expansion law hold, the latter as an equation in fixed coordinates.
We allow a very small leak in each. -/
structure Good (s : Score n) (f : Staff) : Prop extends s.Backbone, s.Register where
  lower (t) {x} : Pos x →
    mon (c 60) * knorm2 x ^ 2 ≤ s.energy t x + s.l t x ⬝ᵥ s.l t x
  growth_G (t) {x} : Pos x →
    difZ (fun r => s.energy r x) t 1 + 2 * ipR (s.G t x) (f.rhs t x) ≤
      2 * s.gamma * f.σ * s.energy t x + f.σ * mon (c 72) * knorm2 x ^ 2
  growth_l (t i) {x} : Pos x →
    |difZ (fun r => s.l r x i) t 1 + s.l t (f.rhs t x) i -
      f.σ * (s.A *ᵥ s.l t x) i| ≤ f.σ * mon (c 72) * knorm2 x

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
