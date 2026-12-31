module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.Normalizer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Frozen

open Analysis.AsymptoticField Packet
open scoped FastCol FastPack

variable [Scale]

/-- Notation limiting instance diamonds in the nested CLM type. -/
abbrev Bilin (E F G : Type) [NormedAddCommGroup E] [NormedSpace 𝓒 E]
    [NormedAddCommGroup F] [NormedSpace 𝓒 F]
    [NormedAddCommGroup G] [NormedSpace 𝓒 G] :=
  E →L[𝓒] F →L[𝓒] G

/-- Operators in the low-degree model. -/
class Data where
  /-- Moment response to level pressure, in pressure units. -/
  moment : Bank → Ypk →L[𝓒] Ypk
  /-- Inverse for the moment with padding feedback. -/
  screen : Ypk →L[𝓒] Ypk
  /-- Linear moment on the spin bank. -/
  outer : Skt →L[𝓒] Ypk
  /-- Linear pressure on the spin bank. -/
  level : Skt →L[𝓒] Ypk
  /-- The unforced linear part of the mismatch model.
  Its Fourier symbol is the dispersion function. -/
  disp : Skt →L[𝓒] Skt
  /-- Quadratic moment response. -/
  cross : Bank → Bilin (Ypk × Skt) Ypk Ypk
  /-- Spinning levels' quadratic contribution, including padding. -/
  outBil : Bilin Skt Skt Ypk
  /-- Mismatch's quadratic part `quad`, in unsymmetrized form. -/
  bil : Bilin (Skt × Skt) Skt Skt
  /-- Quadratic axial kinetic energy on the spinning levels. -/
  energy : Bilin Skt Skt Qpkt
  /-- Quadratic angular momentum on the spinning levels. -/
  spinKick : Bilin Skt Skt Qpkt

export Data (moment screen outer level disp cross outBil bil energy spinKick)

/-- Quadratic part of the pressure mismatch model. -/
def quad [Data] (p b : Skt) : Skt := bil (p, b) p

/-- Recipe for linear and quadratic contributions in terms of
impedance, moment response on each bank, and elastic feedback.

See Paper II, A8.6. The padding pressure acts on the spin bank only,
the free gratings are on the core bank only, and each K speed population
is constant in depth on its own bank. Thus at the linear level the two
responses decouple. At the spin levels, `screen` describes weak feedback
through bending of padding.
-/
class Model [Data] : Prop where
  screen_eq (m : Ypk) :
    screen m = m + moment .spin (Elastic.pad (screen m))
  screen_inv (m : Ypk) :
    screen (m - moment .spin (Elastic.pad m)) = m
  outer_eq (p : Skt) :
    outer p = moment .spin (level p)
  level_eq (p : Skt) :
    level p = liftY p + Elastic.pad (outer p)
  disp_eq (p : Skt) :
    disp p = impOp p + intY .core (moment .core (liftY p)) + intY .spin (outer p)

  outBil_eq (p p' : Skt) :
    outBil p p' = screen (kp (cross .spin (level p, 0) (level p')))
  bil_eq (p b p' : Skt) :
    bil (p, b) p' =
      intY .core (kp (cross .core (liftY p, b) (liftY p'))) + intY .spin (outBil p p')

/-- Linear response for dispersion.

For the dispersion function calculation, we use the retarded
Green formula for the linear response to pressure. See Paper II
"Linear dispersion" in A8.6. We give the formula throughout the
core; off the core the moment vanishes.
-/
class Responds [KPop] [Data] : Prop where
  formula (s) {p : Ypk} {w} (hp : Macro w p) (hk : kp p = p)
    (l : Label) (t : 𝓡) (ht : t ∈ timeTile.dom) (y : 𝓡) (hy : y ∈ yBand.dom)
    (z : 𝓡) (hz : ‖z‖ ≤ Real.exp Ex.b) :
    moment s p l ((t, z), y) =
      K • intervalIntegral (1 / 2) 4 (fun q => (popK s q / q ^ 2) •
        intervalIntegral (-cpowN (1.5 * Ex.b)) z (fun x =>
          (z - x) • (wave (Label.ω l / q * (z - x)) *
            (dz (dz p) + da (da p)) l ((t, x), y))))

/-! ## Properties and estimates -/

abbrev SAt (p : Skt) (t : 𝓡) (i : Label) (M : ℝ) : Prop :=
  ∀ z, ‖p i (t, z)‖ ≤ M

abbrev YAt (p : Ypk) (t : 𝓡) (i : Label) (M : ℝ) : Prop :=
  ∀ z y, y ∈ yBand.dom → ‖p i ((t, z), y)‖ ≤ M

abbrev QAt (p : Qpkt) (t : 𝓡) (i : Label) (M : ℝ) : Prop :=
  ∀ z y, y ∈ yBand.dom → ∀ q, q ∈ qBand.dom → ‖p i (((t, z), y), q)‖ ≤ M

abbrev PairAt (p p' : Skt) (t : 𝓡) (i : Label) (M : ℝ) : Prop :=
  ∀ j k, j + k = i → ∀ z z', ‖p j (t, z)‖ * ‖p' k (t, z')‖ ≤ M

variable [Data]

/-- Preservation of macro packets etc. -/
class Moves : Prop where
  moment_macro (s) {w p} : Macro w p → Macro w (moment s p)
  moment_kp (s) {p} : kp p = p → kp (moment s p) = moment s p
  screen_macro {w p} : Macro w p → Macro w (screen p)
  screen_kp {p} : kp p = p → kp (screen p) = screen p
  outer_macro {w p} : Macro w p → Macro w (outer p)
  outer_kp {p} : kp p = p → kp (outer p) = outer p
  level_macro {w p} : Macro w p → Macro w (level p)
  level_kp {p} : kp p = p → kp (level p) = level p
  disp_macro {w p} : Macro w p → Macro w (disp p)
  disp_silent {p} : Silent p → Silent (disp p)
  disp_kp {p} : kp p = p → kp (disp p) = disp p
  disp_star (p) : disp (star p) = star (disp p)

  cross_macro (s) {w p b p'} : Macro w p → Macro w b → kp b = b →
    Macro w p' → Macro w (cross s (p, b) p')
  outBil_macro {w p p'} : Macro w p → Macro w p' → Macro w (outBil p p')
  outBil_kp (p p') : kp (outBil p p') = outBil p p'
  bil_macro {w p b p'} : Macro w p → Macro w b → kp b = b →
    Macro w p' → Macro w (bil (p, b) p')

/-- Bounds at a fixed time and output label. -/
class Sizes : Prop where
  moment_at (s) {p i t M} (ht : t ∈ timeTile.dom) :
    YAt p t i M → YAt (moment s p) t i (Real.exp (10 * Ex.b) * M)

  screen_at {p i t M} (ht : t ∈ timeTile.dom) :
    YAt p t i M → YAt (screen p) t i M

  screen_sub {p i t M} (ht : t ∈ timeTile.dom) :
    YAt p t i M → YAt (screen p - p) t i (Real.exp (10 * Ex.b - Ex.e) * M)

  outer_at {p i t M} (ht : t ∈ timeTile.dom) :
    SAt p t i M → YAt (outer p) t i (Real.exp (10 * Ex.b) * M)

  level_at {p i t M} (ht : t ∈ timeTile.dom) :
    SAt p t i M → YAt (level p) t i M

  level_sub {p i t M} (ht : t ∈ timeTile.dom) :
    SAt p t i M → YAt (level p - liftY p) t i (Real.exp (10 * Ex.b - Ex.e) * M)

  disp_at {p i t M} (ht : t ∈ timeTile.dom) :
    SAt p t i M → SAt (disp p) t i (Real.exp (10 * Ex.b) * M)

  cross_at (s) {p p' : Ypk} {w b} (hb : Macro w b) (hk : kp b = b)
      {i t M} (ht : t ∈ timeTile.dom)
      (h : ∀ j k : Label, j + k = i → ∀ z z' y, y ∈ yBand.dom →
        max ‖p j ((t, z), y)‖ (‖K‖ * ‖b j (t, z)‖) * ‖p' k ((t, z'), y)‖ ≤ M) :
    YAt (cross s (p, b) p') t i (‖D‖ ^ 20 * ‖K‖ ^ 2 * M)

  outBil_at {p p' i t M} (ht : t ∈ timeTile.dom) (h : PairAt p p' t i M) :
    YAt (outBil p p') t i (‖D‖ ^ 20 * ‖K‖ ^ 2 * M)

  bil_at {p p' : Skt} {w b} (hb : Macro w b) (hk : kp b = b)
      {i t M} (ht : t ∈ timeTile.dom)
      (h : ∀ j k : Label, j + k = i → ∀ z z',
        max ‖p j (t, z)‖ (‖K‖ * ‖b j (t, z)‖) * ‖p' k (t, z')‖ ≤ M) :
    SAt (bil (p, b) p') t i (‖D‖ ^ 20 * ‖K‖ ^ 2 * M)

  energy_at {p p' i t M} (ht : t ∈ timeTile.dom) (h : PairAt p p' t i M) :
    QAt (energy p p') t i (Real.exp (10 * Ex.b) * ‖K‖ ^ 2 * M)

  spinKick_at {p p' i t M} (ht : t ∈ timeTile.dom) (h : PairAt p p' t i M) :
    QAt (spinKick p p') t i (Real.exp (10 * Ex.b) * ‖K‖ ^ 2 * M)

/-!
## Differentiating through the model

For estimating the second harmonic. With both inputs localized to
the fundamental label there is no grating input, so axial derivatives
of the quadratic responses obey a Leibniz rule in the core. At the
edge of the core the K momentum and energy responses satisfy the
outgoing transport system as well.
-/

structure EdgePair (p p' : Skt) : Prop where
  bil_dz : dz (bil (p, 0) p') = bil (dz p, 0) p' + bil (p, 0) (dz p')
  energy_dz (i) {x} (hx : x ∈ qSlab.dom) (hz : ‖Frame.z x‖ ≤ Real.exp Ex.b) :
    dz (energy p p') i x = energy (dz p) p' i x + energy p (dz p') i x
  spinKick_dz (i) {x} (hx : x ∈ qSlab.dom) (hz : ‖Frame.z x‖ ≤ Real.exp Ex.b) :
    dz (spinKick p p') i x = spinKick (dz p) p' i x + spinKick p (dz p') i x
  energy_out (i) {x} (hx : x ∈ qSlab.dom) (hz : ‖Frame.z x‖ ≤ Real.exp Ex.b)
      (hs : ‖B‖ / ‖K‖ < ‖Frame.z x‖) :
    x.2 * dz (energy p p') i x - cI * Label.ω i * energy p p' i x = 0
  spinKick_out (i) {x} (hx : x ∈ qSlab.dom) (hz : ‖Frame.z x‖ ≤ Real.exp Ex.b)
      (hs : ‖B‖ / ‖K‖ < ‖Frame.z x‖) :
    x.2 * dz (spinKick p p') i x - cI * Label.ω i * spinKick p p' i x =
      -(Label.im i * energy p p' i x)

class Tail : Prop where
  edge {w p p'} : Macro w p → kp p = p → Macro w p' → kp p' = p' → EdgePair p p'

end HarmonicTransfer.Frozen

end

end OAI.MathematicalPhysics.NavierStokes
