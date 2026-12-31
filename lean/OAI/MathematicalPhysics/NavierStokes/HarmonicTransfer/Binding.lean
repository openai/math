module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pulse
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symb
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.LowDegreeModelOfPressureMismatch

/-!
# Binding on the selected lines

`push` is the (cut-off) dispersion multiplier, `back` its inverse. They
are used coefficient by coefficient, and `undo` applies the latter on
a packet. The selected lines have very expensive inverse multiplier
at their centers.

Our tuning gives an approximate rank-one property on narrow
sources near z=0. The input involves a controller pulse θ. Instead
of evaluating back exactly, one can test with ν and return a multiple
of the impulse response g. See Law.rank (pointwise in time). The
pulse depends on which end of an edge we're at; reversing takes the
conjugate.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Binding

open Analysis.AsymptoticField Label
open scoped FastPack

variable [Scale] [Capacity]

/-- Operators and waves as described in module documentation. -/
class Data where
  back : Label → TrigonometricField slab →L[𝓒] TrigonometricField slab
  push : Label → TrigonometricField slab →L[𝓒] TrigonometricField slab
  undo : Skt →L[𝓒] Skt
  θ : trios.Idx → TrigonometricField slab
  g : trios.Idx → TrigonometricField slab
  ν : trios.Idx → TrigonometricField slab →L[𝓒] TrigonometricField timeTile

export Data (back push undo θ g ν)

variable [Data]

structure Moves (F : Label → TrigonometricField slab →L[𝓒] TrigonometricField slab) : Prop where
  same {l l'} : tl l = tl l' → |m l| = |m l'| → F l = F l'
  time_mul (l) (a : TrigonometricField timeTile) (u) :
    F l (TrigonometricField.fst a * u) = TrigonometricField.fst a * F l u
  star (l) (u) : F (-l) (star u) = star (F l u)
  localizes (l) {u : TrigonometricField slab} {t z} (ht : t ∈ timeTile.dom) :
    (∀ y, ‖y - z‖ ≤ ‖X‖ → u (t, y) = 0) → F l u (t, z) = 0
  zrate (l) {i r u} :
    TrigonometricField.Rate Frame.ez (fun _ => r) (TrigonometricField.zenv .narrow i u) →
    TrigonometricField.Rate Frame.ez (fun _ => r) (TrigonometricField.zenv .narrow i (F l u))
  pulse (l) {w i u} : Pulse w (demod i u) → Pulse w (demod i (F l u))

/-- Multiplier costs at fixed time, on inputs bounded by `M` at that time.
There is no cost in the forward direction on narrow bands (`saturated`). -/
structure Bounds (u : TrigonometricField slab) (t z : 𝓡) (M : ℝ) : Prop where
  back (l) : ‖back l u (t, z)‖ ≤ ‖delta‖⁻¹ * M
  push (l) : ‖push l u (t, z)‖ ≤ Real.exp (2*Ex.b) * M
  regular {l} : ¬trios.Critical l → ‖Binding.back l u (t, z)‖ ≤ Real.exp (2*Ex.b) * M
  unselected {l} : ¬trios.Selected l →
    ‖Binding.back l u (t, z)‖ ≤ (‖K‖^2 * Real.exp (2*Ex.b)) * M
  cheap {l} : ¬trios.Resonant l → Pulse .narrow (demod l u) →
    ‖Binding.back l u (t, z)‖ ≤ Real.exp (2*Ex.b) * M
  saturated (l) {i w} : Pulse w (demod i u) →
    TrigonometricField.Rate Frame.ez (fun _ => ‖rho‖) (TrigonometricField.zenv .narrow i u) →
    ‖Binding.push l u (t, z)‖ ≤ M

/-- Back at a primary line on envelopes. -/
def bindOp (i : trios.Idx) : TrigonometricField slab →L[𝓒] TrigonometricField slab :=
  let l := trios.primary i
  (demod l).comp ((back l).comp (demod (-l)))

/-- Short pulse `θ`, bound wave `g`, normalized test `ν`: properties at each
spinning index, including that the test and wave pair to 1. -/
structure Wave (i : trios.Idx) : Prop where
  pulse_θ : Pulse .narrow (θ i)
  pulse_g : Pulse .narrow (g i)
  bound_θ : ‖θ i‖ ≤ 1
  bound_g : ‖g i‖ ≤ 1
  g_near {t z} : t ∈ timeTile.dom → ‖z‖ ≤ ‖C‖ →
    ‖g i (t, z) - 1‖ ≤ ‖C‖ / ‖X‖
  g_lip {t} (ht : t ∈ timeTile.dom) (z z') :
    ‖g i (t, z) - g i (t, z')‖ ≤ ‖z - z'‖ / ‖X‖
  θ_short {t z} : t ∈ timeTile.dom → ‖C‖ < ‖z‖ → θ i (t, z) = 0
  g_short {t z} : t ∈ timeTile.dom → ‖X‖ < ‖z‖ → g i (t, z) = 0
  push_g : push (trios.primary i) (demod (-trios.primary i) (g i)) =
    trios.diag i • (delta*X/C) • demod (-trios.primary i) (θ i)
  bound_ν {u : TrigonometricField slab} {t M} (ht : t ∈ timeTile.dom)
    (hu : ∀ z, ‖u (t, z)‖ ≤ M) : ‖ν i u t‖ ≤ M
  ν_g : ν i (g i) = 1
  dt_ν (u) : TrigonometricField.pd 1 (ν i u) = ν i (TrigonometricField.dt u)
  ν_time_mul (a : TrigonometricField timeTile) (u) : ν i (TrigonometricField.fst a * u) = a * ν i u
  ν_shift {l u} (h : tl l = trios.line i) (hl : l ≠ trios.primary i)
    (hu : Pulse .narrow (demod l u)) : ν i (demod (trios.primary i) u) = 0

/-- Binding operators and waves. See also `Inverse` (connection to frozen mismatch). -/
class Law : Prop where
  undo_apply (p) (l) : undo p l = back l (p l)
  moves_back : Moves back
  moves_push : Moves push
  bounds {u : TrigonometricField slab} {t M} (ht : t ∈ timeTile.dom) (hu : ∀ z, ‖u (t, z)‖ ≤ M)
    (z) : Bounds u t z M
  back_push {l} (hk : isK l) {w u} (hu : Pulse w (demod l u)) : back l (push l u) = u
  push_back {l} (hk : isK l) {w u} (hu : Pulse w (demod l u)) : push l (back l u) = u
  macro_undo {w p} (hp : Packet.Macro w p) : Packet.Macro w (undo p)
  good_undo {w p} (hp : Packet.Good w p) : Packet.Good w (undo p)
  kp_undo (p) : Packet.kp (undo p) = undo p
  wave {i} : trios.Spin i → Wave i
  star_θ {i j} : trios.Adj i j → star (θ i) = θ j
  rank {i j} (h : trios.Adj i j) {u : TrigonometricField slab} {t M} (ht : t ∈ timeTile.dom)
    (hu : ∀ y, ‖u (t, y)‖ ≤ M) (z) :
    ‖((delta*X/C) • bindOp i (θ i * u) -
      (trios.diag i)⁻¹ • (TrigonometricField.fst (ν j u) * g i) :
        TrigonometricField slab) (t, z)‖ ≤ (‖C‖/‖X‖) * M

/-- Fourier-side properties (produced alongside the binding law). -/
class Frequency [Dispersion.Data] : Prop where
  cft_push {l} (hl : isK l) {u w} (hu : Pulse w (demod l u))
    {t} (ht : t ∈ timeTile.dom) (ξ) :
    cft (fun z => push l u (t, z)) ξ =
      Dispersion.symb l ξ * cft (fun z => u (t, z)) ξ
  cft_θ {i} (hi : trios.Spin i) {t} (ht : t ∈ timeTile.dom) (q) :
    cft (fun z => θ i (t, z)) q = C * Dispersion.hat i q

open Packet in
/-- Inversion for the linear model mismatch on K packets (once matched with frozen data). -/
class Inverse [Frozen.Data] : Prop where
  disp {w p} (hp : Macro w p) (hk : kp p = p) (l) : Frozen.disp p l = push l (p l)
  disp_undo {w p} (hp : Macro w p) (hk : kp p = p) : Frozen.disp (undo p) = p
  undo_disp {w p} (hp : Macro w p) (hk : kp p = p) : undo (Frozen.disp p) = p

end HarmonicTransfer.Binding

end

end OAI.MathematicalPhysics.NavierStokes
