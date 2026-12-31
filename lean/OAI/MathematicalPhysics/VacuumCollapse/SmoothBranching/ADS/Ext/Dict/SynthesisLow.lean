module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs

/-!
# Synthesis API

See the AdS manuscript, “Controlling the Einstein equation and the null
cone on a pencil of rays” (`bchirp`). Separate here:

* scalar synthesis transform, expressed in slope
  rather than dual variable. The waveform can be made by **finite
  differential recipe** uniformly in profiles.
* slot averaging identity. Exact in the zoom field; works with a shift,
  e.g. sampling a waveform at grid points.
* polarization synthesis, using the planar-generator tests
  (physical & optical dictionaries).
  A rotated test vector in place of taking the adjoint of the full row.

Contract `ADS.Ext.Dict.SynthTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

namespace Synth

variable [Zoom]

/-! ## Scalar synthesis -/

/-- Phase with derivative in `v` equal to `g v - g r`. Critical point
`v=r`, critical value 0, Hessian `s r`. Here `L` is the Legendre transform,
`g` its derivative, `s` the derivative of `g`, as certified in `Air`. -/
def phase (L g : K → K) (r v : K) : K :=
  L v - L r + (r - v) * g r

def transform (B : K) (L g : K → K) (f : K → KC) (r : K) : KC :=
  ∫ᶻ v, KC.phase (B * phase L g r v) * f v

/-- Warping hypotheses, allowing power-width distortion. -/
structure Air (δ : ℝ) (L g s : K → K) : Prop where
  lift_L : Lifts L
  lift_g : Lifts g
  lift_s : Lifts s

  hol_L (x) : Hol L (disc δ x)
  hol_g (x) : Hol g (disc δ x)
  hol_s (x) : Hol s (disc δ x)
  dif_L (x) : difZ L x 1 = g x
  dif_g (x) : difZ g x 1 = s x
  pos_s (x) : 0 < s x
  price_s (x) : Price (-δ) (s x)
  price_s_inv (x) : Price (-δ) ((s x)⁻¹)

/-- A finite differential recipe. -/
inductive Recipe
  | input
  | add (a b : Recipe)
  | scale (c : KC) (a : Recipe)
  | slope (a : Recipe)
  | root (a : Recipe)
  | dif (a : Recipe)

/-- Action of a recipe given Hessian field `s`, on the desired waveform `f`. -/
@[simp] def Recipe.run (s : K → K) (f : K → KC) : Recipe → K → KC
  | .input => f
  | .add a b => fun x => a.run s f x + b.run s f x
  | .scale c a => fun x => c * a.run s f x
  | .slope a => fun x => (s x : KC) * a.run s f x
  | .root a => fun x => (((s x).sqrt⁻¹ : K) : KC) * a.run s f x
  | .dif a => fun x => difZ (a.run s f) x 1

/-- A successful scalar payment. Same width and support bound; germ
locality can moreover be seen directly on the recipe. -/
structure Paid (B : K) (L g : K → K) (f : K → KC)
    (b δ S w p q : ℝ) (h : K → KC) : Prop where
  band : PhaseBand S w h
  price (x) : Price (p - b / 2 - δ / 2) (h x)
  price_error (x) : Price (p + q) (transform B L g h x - f x)

/-- What it means for a recipe to pay uniformly. -/
def Inverts (b : ℝ) (B : K) (q : ℝ) (a : Recipe) : Prop :=
  ∀ {δ S w p : ℝ} {L g s} {f : K → KC},
    0 ≤ δ → δ ≤ b / 64 → 3 * δ ≤ w → w ≤ b / 3 →
    Air δ L g s → PhaseBand S w f → (∀ x, Price p (f x)) →
    Paid B L g f b δ S w p q (a.run s f)

/-! ## Polarization synthesis

A polarizer lane is indexed by a word selecting basis polarizations.
Pure transaction consumption thus encounters an action row (physical),
or a product of optical half responses times a transverse factor. Here
we build right inverses to high accuracy using a *planar* calibration.

Legacy geometry may be rotated; thus we accept a general translation
`a` and direction `d` of the planar line, not necessarily axis-aligned.
We also supply the Lipschitz estimate when the lifted data have additional
tiny changes beyond the departures (`yaw`) from that calibration.
-/

open Gen
variable {σ : Type}

def opticPay [Fintype σ] [DecidableEq σ]
    (I : Finset σ) (Γ G E : M2 K) (t : σ → V2 K) (w : σ → K) (b : V2 K)
    (k : Word σ) : K :=
  stretch G b / 2 * opticRow Γ G E t w I k * opticRow Γ G E t w Iᶜ k

/-- Product polarizer coefficient, picking out a planar test via rotation. -/
def spin [Fintype σ] (G E : M2 K) (d : V2 K) (k : Word σ) : K :=
  ∏ i, turn G E d (k i) 0

/-- Right-inverse coefficients in the physical dictionary. -/
def physical [Fintype σ] (u w : σ → ℝ) (G E : M2 K) (d : V2 K) (k : Word σ) : K :=
  K.real ((row 1 1 1 (line u) w Finset.univ 0)⁻¹) * (stretch G d)⁻¹ * spin G E d k

/-- Right-inverse coefficients in the optical dictionary. -/
def optical [Fintype σ] [DecidableEq σ] (I : Finset σ) (u w : σ → ℝ) (r : ℝ)
    (G E : M2 K) (d : V2 K) (k : Word σ) : K :=
  K.real ((r ^ 2 / 2 * opticRow 1 1 1 (line u) w I 0 *
      opticRow 1 1 1 (line u) w Iᶜ 0)⁻¹) * stretch G d * spin G E d k

structure Lens (g yaw : ℝ) (Γ G E : M2 K) (a d : V2 K) : Prop extends Affine Γ G E d where
  nonneg : 0 ≤ g
  gap : 10 ^ 12 * g < yaw
  gamma : Price (-g) Γ
  upper : Price (-g) G
  basis : Price (-g) E
  base : Price (-g) a
  dir : Price (-g) d
  inv_stretch : Price (-g) ((stretch G d)⁻¹)

/-- Within yaw price of the planar data. -/
structure Near (yaw : ℝ) (u w : σ → ℝ) (a d : V2 K) (t : σ → V2 K)
    (w' : σ → K) : Prop where
  velocity (i) : Price yaw (t i - (a + K.real (u i) • d))
  weight (i) : Price yaw (w' i - K.real (w i))

/-- A row billed at a fee together with a calibrated column. -/
structure Dual [Fintype σ] [DecidableEq σ] (fee yaw : ℝ)
    (column row : Word σ → K) : Prop where
  price_column (k) : Price (-fee) (column k)
  price_row (k) : Price (-fee) (row k)
  price_error : Price (yaw - fee) ((∑ k, row k * column k) - 1)

structure Action [Fintype σ] [DecidableEq σ]
    (fee yaw : ℝ) (u w : σ → ℝ) (Γ G E : M2 K) (a d : V2 K) : Prop where
  dual {t w'} (h : Near yaw u w a d t w') :
    Dual fee yaw (physical u w G E d) (row Γ G E t w' Finset.univ)
  price_diff {t w' t' w''} (h : Near yaw u w a d t w') {p} (hp : yaw ≤ p)
      (ht : ∀ i, Price p (t i - t' i)) (hw : ∀ i, Price p (w' i - w'' i)) (k) :
    Price (p - fee)
      (row Γ G E t w' Finset.univ k - row Γ G E t' w'' Finset.univ k)

structure Optic [Fintype σ] [DecidableEq σ]
    (fee yaw : ℝ) (I : Finset σ) (u w : σ → ℝ) (r : ℝ) (Γ G E : M2 K) (a d : V2 K) : Prop where
  dual {t w' b} (h : Near yaw u w a d t w') (hb : Price yaw (b - K.real r • d)) :
    Dual fee yaw (optical I u w r G E d) (opticPay I Γ G E t w' b)
  price_diff {t w' b t' w'' b'} (h : Near yaw u w a d t w') (hb : Price yaw (b - K.real r • d))
      {p} (hp : yaw ≤ p) (ht : ∀ i, Price p (t i - t' i))
      (hw : ∀ i, Price p (w' i - w'' i)) (hb' : Price p (b - b')) (k) :
    Price (p - fee)
      (opticPay I Γ G E t w' b k - opticPay I Γ G E t' w'' b' k)

end Synth

/-! ## Contract -/

open Synth

class SynthTheory : Prop where
  /-- Uniform right inverse for `transform`, to requested precision. -/
  invert [Zoom] {b : ℝ} {B : K} (hb : 0 < b) (hB : 0 < B) (he : ExactPrice (-b) B)
      (q : ℝ) : ∃ a, Inverts b B q a
  /-- Exact averaging at a slot grid. -/
  tile [Zoom] {s w : ℝ} {N : K} (hn : ¬ Price (-w) N)
      {b : K → KC} {φ : K → K} (lb : Lifts b) (pb : PeriodicZ b)
      (lφ : Lifts φ) (pφ : PeriodicZ φ) {h : K → KC} (hh : PhaseBand s w h) :
    (∫ᶻ x, b (N * x) * h (x + φ (N * x))) = (∫ᶻ t, b t ∂unitZ) * (∫ᶻ x, h x)

  action [Zoom] {σ : Type} [Fintype σ] [DecidableEq σ] (hcard : Fintype.card σ ≤ 256)
      {u w : σ → ℝ} {S} (h : Gen.Physical u w S)
      {g yaw Γ G E a d} (hl : Lens g yaw Γ G E a d) :
    Action (10 ^ 9 * g) yaw u w Γ G E a d
  optic [Zoom] {σ : Type} [Fintype σ] [DecidableEq σ] (hcard : Fintype.card σ ≤ 256)
      {I : Finset σ} (hI : 2 ≤ I.card) (hIc : 2 ≤ Iᶜ.card)
      {u w : σ → ℝ} {S} (h : Gen.Optical I u w S) {r : ℝ} (hr : r ≠ 0)
      {g yaw Γ G E a d} (hl : Lens g yaw Γ G E a d) :
    Optic (10 ^ 9 * g) yaw I u w r Γ G E a d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict
