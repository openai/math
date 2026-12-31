module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic

/-!
# Poincaré algebra and Weyl spinors

Finite algebra for translating AP connection variables and curvature
spinors into tractor matrices in our radial gauges. See Connection for
the curvature test, including reconstruction of Weyl tensors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open scoped CR VacuumCollapse.Extensions.Matrix SmoothBranching.VRing
open scoped Matrix Matrix.Norms.Elementwise ContDiff ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-!
## Poincaré and tractor conventions

We use tractor slots (Cartan: X,Y₀ null with pairing +1; middle −+++).
Choose middle null vectors E,R of pairing −1. The Poincaré algebra is
the algebra of skew matrices killing E. `pn` identifies it linearly with
the spin algebra plus translations.

For comparison with conformal geometry a second operation is important:
`G = 1 + w B`, with B the nilpotent radial tractor generator mapping
X to R and E to Y₀. This is orthogonal but (for nonzero w) not a gauge
preserving the X line. It takes our scale tractor wY₀−E to −E, motivating
the Poincaré description. We record also the conformal coframe readout.
-/

section Poincare

open SmoothBranching.Cartan (middle ofMiddle Y₀)

def six {α : Type*} (a b c d e f : α) (i : Fin 6) :=
  if i.val == 0 then a else if i.val == 1 then b else if i.val == 2 then c
  else if i.val == 3 then d else if i.val == 4 then e else f

/-- Hermitian matrix, entries y,z,x. -/
abbrev Herm := ℝ × ℂ × ℝ

/-- Middle tractor components. -/
def pack (h : Herm) : V 4 :=
  quad (h.1 + h.2.2 / 2) (h.1 - h.2.2 / 2)
    (h.2.1.re + h.2.1.im) (h.2.1.re - h.2.1.im)

def unpack (v : V 4) : Herm :=
  ((v 0 + v 1) / 2, ⟨(v 2 + v 3) / 2, (v 2 - v 3) / 2⟩, v 0 - v 1)

def hip (h k : Herm) : ℝ :=
  -(h.1 * k.2.2 + h.2.2 * k.1) + 2 * (h.2.1 * conj k.2.1).re

lemma pack_unpack (v : V 4) : pack (unpack v) = v := by vring
lemma unpack_pack (h : Herm) : unpack (pack h) = h := by apring

lemma bil_pack (h k : Herm) : bil (eta 4) (pack h) (pack k) = hip h k := by
  vring

lemma hip_unpack (v u : V 4) : hip (unpack v) (unpack u) = bil (eta 4) v u := by
  rw [← bil_pack, pack_unpack, pack_unpack]

def packL : Herm →L[ℝ] V 4 :=
  fdCLM pack (fun _ _ => by vring) (fun _ _ => by vring)

lemma unpack_linear : IsLinearMap ℝ unpack := by
  constructor <;> intros <;> apring

def E : V 6 := ofMiddle (pack (1, 0, 0))
def R : V 6 := ofMiddle (pack (0, 0, 1))

/-- Infinitesimal Lorentz action of a traceless complex matrix M:
h ↦ Mh + hM*. -/
def lor (a b c : ℂ) (h : Herm) : Herm :=
  (2 * (a.re * h.1 + (b * conj h.2.1).re),
   (a - conj a) * h.2.1 + b * h.2.2 + conj c * h.1,
   2 * ((c * h.2.1).re - a.re * h.2.2))

/-- Poincaré Lie algebra: traceless complex matrix [[a,b],[c,−a]]
and a translation. -/
abbrev Gen := ℂ × ℂ × ℂ × Herm

def bracket (d f : Gen) : Gen :=
  (d.2.1 * f.2.2.1 - f.2.1 * d.2.2.1,
   2 * (d.1 * f.2.1 - f.1 * d.2.1),
   2 * (f.1 * d.2.2.1 - d.1 * f.2.2.1),
   lor d.1 d.2.1 d.2.2.1 f.2.2.2 - lor f.1 f.2.1 f.2.2.1 d.2.2.2)

/-- Skew matrix representation. Invariant description: identify (E,R)⊥
with Herm by yY₀ − xX plus middle (0,z,0). For Poincaré datum (L,t):

* E ↦ 0;
* R ↦ t;
* Herm vector S ↦ L S + ⟨t,S⟩ E. -/
def pn (d : Gen) : Mat 6 6 :=
  let a := d.1
  let b := d.2.1
  let c := d.2.2.1
  let y := d.2.2.2.1
  let t := d.2.2.2.2.1
  let q := d.2.2.2.2.2
  let b₁ := b.re + b.im
  let b₂ := b.re - b.im
  let c₁ := c.re - c.im
  let c₂ := c.re + c.im
  let t₁ := t.re + t.im
  let t₂ := t.re - t.im
  Matrix.of (six
    (six (2 * a.re) 0 y (-y) b₁ b₂)
    (six 0 (-2 * a.re) (-q) q (-c₁) (-c₂))
    (six (-q) y 0 0 t₁ t₂)
    (six (-q) y 0 0 t₁ t₂)
    (six c₁ (-b₁) t₁ (-t₁) 0 (2 * a.im))
    (six c₂ (-b₂) t₂ (-t₂) (-2 * a.im) 0))

/-- Inverse readout. Use the antisymmetric angular part to recover the
imaginary component of a; see `readPn_spin`. -/
def readPn (m : Mat 6 6) : Gen :=
  (⟨m 0 0 / 2, (m 4 5 - m 5 4) / 4⟩,
   ⟨(m 0 4 + m 0 5) / 2, (m 0 4 - m 0 5) / 2⟩,
   ⟨(m 4 0 + m 5 0) / 2, (m 5 0 - m 4 0) / 2⟩,
   m 0 2, ⟨(m 2 4 + m 2 5) / 2, (m 2 4 - m 2 5) / 2⟩, -m 1 2)

lemma pn_add (d f : Gen) : pn (d + f) = pn d + pn f := by vring
lemma pn_smul (r : ℝ) (d : Gen) : pn (r • d) = r • pn d := by vring

def pnL : Gen →L[ℝ] Mat 6 6 := fdCLM pn pn_add pn_smul

def readPnL : Mat 6 6 →L[ℝ] Gen :=
  fdCLM readPn (fun _ _ => by apring) (fun _ _ => by apring)

open Matrix

-- Use explicit lowering of the first index for smaller vring problems.

private lemma tau_mul (m : Mat 6 6) :
    Cartan.tau * m = Matrix.of (six (m 1) (m 0) (-m 2) (m 3) (m 4) (m 5)) := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, Cartan.tau_mulVec]
  vring

private lemma transpose_mul_tau (m : Mat 6 6) :
    mᵀ * Cartan.tau = (Cartan.tau * m)ᵀ := by
  rw [transpose_mul, Cartan.transpose_tau]

lemma pn_skew (d : Gen) : Cartan.skew (pn d) := by
  rw [Cartan.skew, transpose_mul_tau, tau_mul]
  vring

lemma pn_E (d : Gen) : pn d *ᵥ E = 0 := by
  vring

lemma readPn_pn (d : Gen) : readPn (pn d) = d := by apring

lemma pn_readPn {m : Mat 6 6} (hs : Cartan.skew m) (he : m *ᵥ E = 0) :
    pn (readPn m) = m := by
  rw [Cartan.skew, transpose_mul_tau, tau_mul] at hs
  vring_mod [hs, he]

lemma pn_injective : Function.Injective pn :=
  Function.LeftInverse.injective readPn_pn

lemma pn_bracket (d f : Gen) :
    pn (bracket d f) = pn d * pn f - pn f * pn d := by
  apply ext_of_mulVec_single
  intro
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  vring

/-! ### Radial gauge -/

def nilB : Mat 6 6 := Cartan.wedge R Y₀

def G (w : ℝ) : Mat 6 6 := 1 + w • nilB

/-- Tractor corresponding to defining function w (in radial gauge). -/
def scale (w : ℝ) : V 6 := w • Y₀ - E

lemma pair_R (v : V 6) :
    Cartan.pair R v = -(v 2 + v 3) / 2 := by
  rw [R, Cartan.pair_ofMiddle_left, ← hip_unpack]
  vring

lemma skew_nilB : Cartan.skew nilB := Cartan.skew_wedge ..

lemma nilB_vec (v : V 6) :
    nilB *ᵥ v = v 1 • R + ((v 2 + v 3) / 2) • Y₀ := by
  rw [nilB, Cartan.wedge_mulVec, pair_R, Cartan.pair_Y₀_left, neg_div, neg_smul,
    sub_neg_eq_add]

lemma nilB_X : nilB *ᵥ Cartan.X = R := by rw [nilB_vec]; vring
lemma nilB_E : nilB *ᵥ E = Y₀ := by rw [nilB_vec]; vring

lemma nilB_sq : nilB * nilB = 0 := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, nilB_vec, nilB_vec, zero_mulVec]
  vring

lemma nilB_G (w : ℝ) : nilB * G w = nilB := by
  rw [G, mul_add, mul_one, mul_smul_comm, nilB_sq, smul_zero, add_zero]

lemma G_nilB (w : ℝ) : G w * nilB = nilB := by
  rw [G, add_mul, one_mul, smul_mul_assoc, nilB_sq, smul_zero, add_zero]

lemma G_zero : G 0 = 1 := by rw [G, zero_smul, add_zero]

lemma G_add (u v : ℝ) : G (u + v) = G u * G v := by
  rw [show G v = 1 + v • nilB from rfl, mul_add, mul_one, mul_smul_comm, G_nilB,
    G, G, add_smul, add_assoc]

lemma G_neg_mul (w : ℝ) : G (-w) * G w = 1 := by
  rw [← G_add, neg_add_cancel, G_zero]

lemma G_mul_neg (w : ℝ) : G w * G (-w) = 1 := by
  rw [← G_add, add_neg_cancel, G_zero]

lemma G_inv (w : ℝ) : (G w)⁻¹ = G (-w) :=
  inv_eq_left_inv (G_neg_mul w)

lemma G_ortho (w : ℝ) : Cartan.IsOrtho (G w) := by
  have h : Cartan.adj (G w) = G (-w) := by
    rw [G, G, Cartan.adj_add, Cartan.adj_one, Cartan.adj_smul, skew_nilB.adj_eq,
      neg_smul, smul_neg]
  rw [Cartan.isOrtho_iff_adj, h, G_neg_mul]

lemma G_vec (w : ℝ) (v : V 6) :
    G w *ᵥ v = v + w • (v 1 • R + ((v 2 + v 3) / 2) • Y₀) := by
  rw [G, add_mulVec, one_mulVec, smul_mulVec, nilB_vec]

lemma G_scale (w : ℝ) : G w *ᵥ scale w = -E := by rw [G_vec]; vring

lemma G_X (w : ℝ) : G w *ᵥ Cartan.X = Cartan.X + w • R := by
  rw [G, add_mulVec, one_mulVec, smul_mulVec, nilB_X]

lemma scale_top (w : ℝ) : scale w 0 = w := by vring

lemma scale_null (w : ℝ) : Cartan.pair (scale w) (scale w) = 0 := by
  rw [Cartan.pair_slots, ← hip_unpack]
  vring

/-- Poincaré element in radial gauge. Ad(G⁻¹). -/
def enc (w : ℝ) (d : Gen) : Mat 6 6 :=
  G (-w) * pn d * G w

lemma enc_skew (w : ℝ) (d : Gen) : Cartan.skew (enc w d) := by
  have h := (G_ortho (-w)).skew_conj (pn_skew d)
  rwa [G_inv, neg_neg] at h

lemma enc_scale (w : ℝ) (d : Gen) : enc w d *ᵥ scale w = 0 := by
  rw [enc, ← mulVec_mulVec, G_scale, ← mulVec_mulVec, mulVec_neg, pn_E,
    neg_zero, mulVec_zero]

lemma enc_injective (w : ℝ) : Function.Injective (enc w) := by
  have h (d) : G w * enc w d * G (-w) = pn d := by
    rw [enc, ← mul_assoc, ← mul_assoc, G_mul_neg, one_mul, mul_assoc, G_mul_neg, mul_one]
  intro d f e
  apply pn_injective
  rw [← h, ← h, e]

def kval (w : ℝ) (d : Gen) : ℝ :=
  2 * d.1.re + w * d.2.2.2.2.2

/-- Read off conformal coframe; second argument is the radial coordinate
differential. -/
def solder (w t : ℝ) (d : Gen) : Herm :=
  (d.2.2.2.1, -d.2.1 + w * d.2.2.2.2.1, t + w * kval w d)

lemma enc_solder (w t : ℝ) (d : Gen) :
    (t • nilB + enc w d) *ᵥ Cartan.X =
      ofMiddle (pack (solder w t d)) - kval w d • Cartan.X := by
  rw [add_mulVec, smul_mulVec, nilB_X, enc, ← mulVec_mulVec, G_X, ← mulVec_mulVec, G_vec]
  vring

section
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

lemma cd_G {k : ℕ∞ω} {f : U → ℝ} {z : U}
    (h : ContDiffAt ℝ k f z) :
    ContDiffAt ℝ k (fun y => G (f y)) z :=
  contDiffAt_const.add (h.smul contDiffAt_const)

lemma cd_scale {k : ℕ∞ω} {f : U → ℝ} {z : U}
    (h : ContDiffAt ℝ k f z) :
    ContDiffAt ℝ k (fun y => scale (f y)) z :=
  (h.smul contDiffAt_const).sub contDiffAt_const

end

end Poincare

/-!
## Spin rotations

For unit complex ρ these are orthogonal rotations; they multiply the
Hermitian z-slot by ρ. We record in particular the covariance of
`readPn` *on all matrices*, useful for constructing equivariant maps
without assuming the field equations throughout.
-/

section Rotation

def spin4 (ρ : ℂ) : Mat 4 4 :=
  Matrix.of (quad (quad 1 0 0 0) (quad 0 1 0 0)
    (quad 0 0 ρ.re ρ.im) (quad 0 0 (-ρ.im) ρ.re))

def spin6 (ρ : ℂ) : Mat 6 6 :=
  Matrix.of (six (six 1 0 0 0 0 0) (six 0 1 0 0 0 0)
    (six 0 0 1 0 0 0) (six 0 0 0 1 0 0)
    (six 0 0 0 0 ρ.re ρ.im) (six 0 0 0 0 (-ρ.im) ρ.re))

def spinGen (ρ : ℂ) (d : Gen) : Gen :=
  (d.1, ρ * d.2.1, conj ρ * d.2.2.1,
    d.2.2.2.1, ρ * d.2.2.2.2.1, d.2.2.2.2.2)

variable (ρ : ℂ)
open SmoothBranching.Cartan (middle tau)
open Matrix

def rotate4 (v : V 4) : V 4 :=
  quad (v 0) (v 1) (ρ.re * v 2 + ρ.im * v 3) (-ρ.im * v 2 + ρ.re * v 3)

def rotate6 (v : V 6) : V 6 :=
  six (v 0) (v 1) (v 2) (v 3) (ρ.re * v 4 + ρ.im * v 5) (-ρ.im * v 4 + ρ.re * v 5)

lemma spin4_vec (v : V 4) : spin4 ρ *ᵥ v = rotate4 ρ v := by vring
lemma spin6_vec (v : V 6) : spin6 ρ *ᵥ v = rotate6 ρ v := by vring

lemma spin4_pack (y : ℝ) (z : ℂ) (x : ℝ) :
    spin4 ρ *ᵥ pack (y, z, x) = pack (y, ρ * z, x) := by rw [spin4_vec]; vring

lemma spin6_tx (a b : ℝ) (v : V 4) :
    spin6 ρ *ᵥ tx a (tx b v) = tx a (tx b (spin4 ρ *ᵥ v)) := by
  rw [spin4_vec, spin6_vec]
  vring

lemma spin6_G (w : ℝ) : spin6 ρ * G w = G w * spin6 ρ := by
  apply ext_of_mulVec_single
  intro
  rw [← mulVec_mulVec, ← mulVec_mulVec, G_vec, G_vec, spin6_vec, spin6_vec]
  vring

lemma spin4_transpose : (spin4 ρ)ᵀ = spin4 (conj ρ) := by vring
lemma spin6_transpose : (spin6 ρ)ᵀ = spin6 (conj ρ) := by vring

lemma spin6_tau : spin6 ρ * tau = tau * spin6 ρ := by
  rw [← transpose_transpose (spin6 ρ), transpose_mul_tau, tau_mul, tau_mul]
  vring

variable {ρ}

lemma readPn_spin (hρ : ρ * conj ρ = 1) (m : Mat 6 6) :
    readPn (spin6 ρ * m * spin6 (conj ρ)) = spinGen ρ (readPn m) := by
  apring [hρ]

lemma spin6_one : spin6 1 = 1 := by vring

/-- Infinitesimal spin rotation in a vertical direction; written as
minus the connection matrix contributed by omega on that vertical. -/
lemma spin6_hasDerivAt {f : ℝ → ℂ} {t : ℝ} {z : ℂ} (hf : HasDerivAt f (z - conj z) t) :
    HasDerivAt (fun t => spin6 (f t)) (-pn (-Complex.I * z.im, 0, 0, 0)) t := by
  let l := fdCLM (fun z => spin6 z - spin6 0) (fun _ _ => by vring) (fun _ _ => by vring)
  have h := (l.hasFDerivAt.comp_hasDerivAt t hf).add_const (spin6 0)
  have e : l (z - conj z) = -pn (-Complex.I * z.im, 0, 0, 0) := by apring
  rw [← e]
  rw [show (fun t => spin6 (f t)) = (fun t => l (f t) + spin6 0) from
    funext fun x => (sub_add_cancel (spin6 (f x)) (spin6 0)).symm]
  exact h

end Rotation

/-!
## Spinor model of horizontal curvature

A five-component spinor defines a complex symmetric form on self-dual
bivectors. This gives a four-tensor in middle tractor slots (`model`).
The associated full tractor curvature in AP gauge is `enc` applied to
`cap`. We verify its horizontal part is w times the model tensor.
-/

section WeylModel
open SmoothBranching.Extensions

abbrev Spinor := Fin 5 → ℂ
abbrev Biv := ℂ × ℂ × ℂ

/-- Self-dual bivector slots. -/
def biv (u v : Herm) : Biv :=
  (u.1 * v.2.1 - v.1 * u.2.1,
   ((u.1 : ℂ) * v.2.2 - v.1 * u.2.2) -
    (u.2.1 * conj v.2.1 - v.2.1 * conj u.2.1),
   conj u.2.1 * v.2.2 - conj v.2.1 * u.2.2)

/-- Hankel matrix acting on bivector components. -/
def hank (ψ : Spinor) (z : Biv) : Biv :=
  (ψ 0 * z.1 + ψ 1 * z.2.1 + ψ 2 * z.2.2,
   ψ 1 * z.1 + ψ 2 * z.2.1 + ψ 3 * z.2.2,
   ψ 2 * z.1 + ψ 3 * z.2.1 + ψ 4 * z.2.2)

/-- Minus twice the real part of the complex bilinear dot product. -/
def lower (z χ : Biv) : ℝ :=
  -2 * ((z.1.re * χ.1.re - z.1.im * χ.1.im) +
        (z.2.1.re * χ.2.1.re - z.2.1.im * χ.2.1.im) +
        (z.2.2.re * χ.2.2.re - z.2.2.im * χ.2.2.im))

def four (ψ : Spinor) (u v a b : V 4) : ℝ :=
  lower (biv (unpack u) (unpack v)) (hank ψ (biv (unpack a) (unpack b)))

def model (ψ : Spinor) : T4 4 :=
  fun i j k l => four ψ (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)

/-- Poincaré version of curvature, as a function of bivector slots χ. -/
def cap (w : ℝ) (χ : Biv) : Gen :=
  (-(w : ℂ) * χ.2.1, -((w : ℂ) ^ 2) * χ.2.2, χ.1,
   0, -(w : ℂ) * χ.2.2, 2 * χ.2.1.re)

lemma biv_left (v) : IsLinearMap ℝ (fun u => biv u v) := by
  constructor <;> intros <;> apring

lemma biv_right (u) : IsLinearMap ℝ (biv u) := by
  constructor <;> intros <;> apring

lemma hank_linear (ψ) : IsLinearMap ℝ (hank ψ) := by
  constructor <;> intros <;> apring

lemma lower_left (χ) : IsLinearMap ℝ (fun z => lower z χ) := by
  constructor <;> intros <;> vring

lemma lower_right (z) : IsLinearMap ℝ (lower z) := by
  constructor <;> intros <;> vring

lemma eval4_model (ψ : Spinor) (u v a b : V 4) :
    eval4 (model ψ) u v a b = four ψ u v a b := by
  unfold four
  revert u
  apply eval4_linear1.ext_single ((lower_left _).comp ((biv_left _).comp unpack_linear))
  intro i
  revert v
  apply eval4_linear2.ext_single ((lower_left _).comp ((biv_right _).comp unpack_linear))
  intro j
  have h (z) := (lower_right z).comp (hank_linear ψ)
  revert a
  apply eval4_linear3.ext_single ((h _).comp ((biv_left _).comp unpack_linear))
  intro k
  revert b
  apply eval4_linear4.ext_single ((h _).comp ((biv_right _).comp unpack_linear))
  intro l
  exact eval4_single ..

open SmoothBranching.Cartan (middle ofMiddle)

lemma hip_lor (u v : Herm) (χ : Biv) :
    hip u (lor (-χ.2.1) (-χ.2.2) χ.1 v) = lower (biv u v) χ := by vring

lemma enc_cap_X (w : ℝ) (χ : Biv) :
    enc w (cap w χ) *ᵥ Cartan.X = 0 := by
  have h := enc_solder w 0 (cap w χ)
  rw [zero_smul, zero_add] at h
  refine h.trans ?_
  vring

lemma middle_enc_cap (w : ℝ) (χ : Biv) {v : V 6} (hv : v 0 = 0) :
    middle (enc w (cap w χ) *ᵥ v) =
      w • pack (lor (-χ.2.1) (-χ.2.2) χ.1 (unpack (middle v))) := by
  rw [enc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, G_vec, G_vec]
  vring_mod [hv]

lemma pair_enc_cap (w : ℝ) (χ : Biv) {u v : V 6} (hu : u 0 = 0) (hv : v 0 = 0) :
    Cartan.pair u (enc w (cap w χ) *ᵥ v) =
      w * lower (biv (unpack (middle u)) (unpack (middle v))) χ := by
  rw [Cartan.pair_slots, hu, zero_mul, ← Cartan.pair_X_left (enc w _ *ᵥ _),
    (enc_skew ..).pair_right, enc_cap_X, Cartan.pair_zero_left,
    neg_zero, mul_zero, zero_add, zero_add,
    middle_enc_cap w χ hv, bil_smul_right, ← hip_unpack, unpack_pack, hip_lor]

/-- Full horizontal entry. -/
lemma entry_enc (ψ : Spinor) (w : ℝ) {u v : V 6} (hu : u 0 = 0) (hv : v 0 = 0)
    (a b : V 4) :
    Cartan.pair u (enc w (cap w (hank ψ (biv (unpack a) (unpack b)))) *ᵥ v) =
      w * eval4 (model ψ) (middle u) (middle v) a b := by
  rw [eval4_model]
  exact pair_enc_cap w _ hu hv

end WeylModel

/-!
## Projecting curvature to a Weyl spinor

Test each indexed pair via complexified vectors:
* On the first pair use (e₀, 2 Z), (e₀, −e₁), (e₀, −Z̄) to read
  the three complex slots of `biv`. Here eᵢ are axis vectors;
  Z is dual to the z coordinate.
* On the second pair use (E, Z) and (−R, Z̄) to read the first
  and third slots respectively — now killing conjugate bivectors.

Thus on the model we read minus the corresponding entries of the Hankel
matrix.

The projection has good spin weights even for arbitrary tensors. In
particular these formulas are suitable outside the vacuum region too.
-/

section Project

def project (d : T4 4) (a : Fin 5) : ℂ :=
  let z (f : Fin 4 → ℂ) := ⟨1 / 2, -1 / 2⟩ * f 2 + ⟨1 / 2, 1 / 2⟩ * f 3
  let zb (f : Fin 4 → ℂ) := ⟨1 / 2, 1 / 2⟩ * f 2 + ⟨1 / 2, -1 / 2⟩ * f 3
  let A j := z (fun k => (d 0 j 0 k + d 0 j 1 k : ℝ))
  let C j := zb (fun k => ((d 0 j 1 k - d 0 j 0 k) / 2 : ℝ))
  if a.val == 0 then -2 * z A
  else if a.val == 1 then A 1
  else if a.val == 2 then -2 * z C
  else if a.val == 3 then C 1
  else zb C

lemma project_model (ψ : Spinor) : project (model ψ) = ψ := by apring

def projectL : T4 4 →L[ℝ] Spinor :=
  fdCLM project (fun _ _ => by apring) (fun _ _ => by apring)

private lemma pull4_spin4 (d : T4 4) (ρ : ℂ) :
    pull4 d (spin4 (conj ρ)) = fun a b c f =>
      rotate4 ρ (fun i => rotate4 ρ (fun j => rotate4 ρ (fun k =>
        rotate4 ρ (d i j k) f) c) b) a := by
  rw [← spin4_transpose]
  funext a b c f
  simp only [pull4, eval4, Matrix.col_apply, Matrix.transpose_apply,
    ← spin4_vec, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma project_spin {ρ : ℂ} (hρ : ρ * conj ρ = 1) (d : T4 4) (j : Fin 5) :
    project (pull4 d (spin4 (conj ρ))) j = ρ ^ ((j.val : ℤ) - 2) * project d j := by
  let p (i : Fin 5) := if i.val == 0 then conj ρ * conj ρ else if i.val == 1 then conj ρ
    else if i.val == 2 then 1 else if i.val == 3 then ρ else ρ * ρ
  have h : project (pull4 d (spin4 (conj ρ))) = fun i => p i * project d i := by
    rw [pull4_spin4]
    apring [hρ]
  rw [h]
  have he : ρ⁻¹ = conj ρ := inv_eq_of_mul_eq_one_right hρ
  have hp : ρ ^ ((j.val : ℤ) - 2) = p j := by
    fin_cases j <;> norm_num [p, zpow_neg, pow_two, he]
  rw [hp]

end Project

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy
