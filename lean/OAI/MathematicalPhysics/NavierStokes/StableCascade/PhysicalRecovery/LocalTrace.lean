module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.Envelope
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameStatement

/-!
# The measurements used by one cascade step

At scale one in epoch coordinates, every spatial jet read by the controller
lies in the ball of radius R. The global equations and incompressibility
remain unchanged. This interface lets periodic copies outside the observation
ball have arbitrarily large velocity.
-/

open OAI.Analysis.VectorCalculus OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery

open Set
open scoped FastVector ContDiff

namespace Param

variable (p : Param)

structure LocalTrace (ε : ℝ) (v : ℝ → R3 → R3) (e : Epoch) (T : ℝ) : Prop where
  ε_nonneg : 0 ≤ ε
  nonneg : 0 ≤ e.t
  len : e.f.l ≤ 1
  curl_time (x : R3) : ContinuousOn (fun t => curl (v t) x) (Icc 0 (e.timeLab T))
  spatial {t} (ht : t ∈ Icc 0 T) {x} (hx : d x ≤ p.R) :
    JetBoundAt p.k 1 (p.core x) (e.rescale v t) x (p.J / p.core x)
  increment {s t} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) {x} (hx : d x ≤ p.R) :
    JetBoundAt (p.k - 2) 1 (p.core x) (e.rescale v t - e.rescale v s) x
      (p.J * |t - s| / p.core x ^ 3)
  lab_smooth {t} : t ∈ Icc 0 T → ContDiff ℝ ∞ (v (e.timeLab t))
  sol {t} : t ∈ Icc 0 T → ∀ x, coordDivergence (e.rescale v t) x = 0
  vort : ∀ t ∈ Ioc e.t (e.timeLab T), ∀ x, ∃ y,
    HasDerivWithinAt (fun s => curl (v s) x) y (Iic t) t ∧
    ‖y - curlRhs p.ν (v t) x‖ * e.f.l ^ 4 ≤ ε / (p.P * p.R) ^ 4

namespace LocalTrace

variable {p} {ε : ℝ} {v : ℝ → R3 → R3} {e : Epoch} {T : ℝ}
  (h : p.LocalTrace ε v e T) {t : ℝ}
include h

theorem smooth (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (e.rescale v t) :=
  e.f.smooth_pull (h.lab_smooth ht)

theorem mem (ht : t ∈ Icc 0 T) : e.timeLab t ∈ Icc 0 (e.timeLab T) :=
  Icc_subset_Icc h.nonneg le_rfl (e.timeLab_mem ht)

theorem jet (ht : t ∈ Icc 0 T) {x r} (hx : d x ≤ p.R) (hr : 0 < r) (le : r ≤ p.core x) :
    JetBoundAt p.k 1 r (e.rescale v t) x (p.J / r) :=
  ((h.spatial ht hx).shrink le).weaken
    (div_le_div_of_nonneg_left (zero_le_one.trans p.one_le_J) hr le)

end LocalTrace

instance {ε v e T} : Coe (p.Trace ε v e T) (p.LocalTrace ε v e T) where
  coe h := {
    ε_nonneg := h.ε_nonneg
    nonneg := h.nonneg
    len := h.len
    curl_time := h.envelope.curl_continuousOn p.k_lb
    spatial {_t} ht {x} _ := h.jet ht (p.core.pos x) le_rfl
    increment {_s _t} hs ht {x} _ := h.time hs ht (p.core.pos x) le_rfl
    lab_smooth := h.lab_smooth
    sol := h.sol
    vort := h.vort }

end Param

/-- The march invariant with quantitative bounds restricted to the observation ball. -/
structure LocalInvariant (p : Param) (ε : ℝ) (life : EReal) (v : ℝ → R3 → R3)
    (I : Epoch → ℝ → Prop) : Prop where
  base : I .initial 0
  trace : ∀ {e T}, I e T → p.LocalTrace ε v e T
  reached : ∀ {e T}, I e T → (e.timeLab T : EReal) < life
  restore : ∀ {e T}, I e T → ∀ {w}, p.Model w → p.CurlClose (e.rescale v T) w →
    p.Close (e.rescale v T) w
  step : ∀ {e T}, I e T → ∀ {T'}, T ≤ T' → T' ≤ 2 → T' - T ≤ 1 / p.J →
    (T < T' → p.Footprint (e.rescale v T)) → I e T'
  shift : ∀ {e T}, I e T → ∀ {e' : Epoch}, e'.t = e.timeLab T → e'.f.l ≤ e.f.l / 2 →
    dist e'.f.c e.f.c ≤ p.B ^ 3 * e.f.l → I e' 0

theorem Invariant.localize {p ε life v I} (h : Invariant p ε life v I) :
    LocalInvariant p ε life v I where
  base := h.base
  trace hi := ↑(h.trace hi)
  reached := h.reached
  restore := h.restore
  step := h.step
  shift := h.shift

end OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery
