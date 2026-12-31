module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Back


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

namespace SheetCirculation

open Motion

variable [Scale]

def Closed (v : Arrow) : Prop :=
  ∀ i j, pde i (v j) = pde j (v i)

/-! ## Lie identity -/

def skew (v : Arrow) (i j) := pde i (v j) - pde j (v i)

def curl (v : Arrow) : Arrow := fun k => skew v (k + 1) (k + 1 + 1)

def pair (l : Motion) (i) (v : Arrow) := ∑ j, pde i (l.vel j) * v j

/-- Temporal plus Lie derivative of a covector. -/
def lie (l : Motion) (v : Arrow) : Arrow := fun i => l.D (v i) + pair l i v

section

variable {l : Motion} {v : Arrow}

private theorem D_skew (h : Closed (lie l v)) (i j) :
    l.D (skew v i j) =
      ∑ k, (pde i (l.vel k) * skew v j k - pde j (l.vel k) * skew v i k) := by
  have c := h i j
  simp only [lie, map_add] at c
  have e : pde i (l.D (v j)) - pde j (l.D (v i)) =
      pde j (pair l i v) - pde i (pair l j v) :=
    sub_eq_sub_iff_add_eq_add.mpr (c.trans (add_comm ..))
  rw [skew, D_sub, D_pde, D_pde, sub_sub_sub_comm, e]
  simp only [pair, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pde_mul, pde_mul, pde_comm j i, add_sub_add_left_eq_sub, sub_sub_sub_comm,
    ← mul_sub, ← mul_sub]
  rfl

private theorem around (k) (f : Fin 3 → PhysQ) :
    ∑ i, f i = f k + f (k + 1) + f (k + 1 + 1) := by
  rw [← Equiv.sum_comp (Equiv.addLeft k), Fin.sum_univ_three, add_assoc k]
  simp only [Equiv.coe_addLeft, add_zero]; rfl

private theorem skew_self (i) : skew v i i = 0 := sub_self _

private theorem skew_flip (i j) : skew v i j = -skew v j i := (neg_sub ..).symm

/-- Kelvin transport in three variables:
if a covector is carried modulo gradients (closed errors suffice),
its curl is carried as a vector-density. -/
theorem bracket_curl (h : Closed (lie l v)) (k) :
    l.bracket (curl v) k = -(l.div * curl v k) := by
  have div : l.div = ∑ i, pde i (l.vel i) := by rw [Fin.sum_univ_three]; rfl
  have cycle i : i + 1 + 1 + 1 = (i : Fin 3) := by fin_cases i <;> rfl
  rw [div, Motion.bracket, along_sum]
  unfold curl
  rw [D_skew h, around k, around k, around k]
  simp only [skew_self, mul_zero, cycle]
  rw [skew_flip (k + 1) k, skew_flip (k + 1 + 1) (k + 1)]
  ring

end

/-! ## The sheet -/

/-- A strip motion (coordinates axial, angle, speed), with
graph height `Y` (area coordinate: half the squared radius)
and moving part `Z`. -/
structure Sheet where
  l : Motion
  Y : PhysQ
  Z : PhysQ

namespace Sheet

variable (s : Sheet)

def area := 2 * s.Y

def inv := Ring.inverse s.area

def H := s.l.D s.Z

/-- Radial velocity over radius (omitting static taper). -/
def h := s.inv * s.H

/-- Normal-equation term, radially directed.

Think `(D² r - r v²) / r`, the radial acceleration over radius,
where `Y = r²/2`. In the equations with static taper,
use `D Z` rather than `D Y` for this calculation. -/
def rr := s.inv * s.l.D s.H - s.h ^ 2 - s.l.v ^ 2

/-- Angular momentum. -/
def ang := s.area * s.l.v

def base : Arrow := ![s.l.u, s.ang, 0]

/-- Canonical momentum. -/
def form : Arrow := fun i => s.base i + s.h * pde i s.Z

def vort := curl s.form

/-- Target: negative gradient of pressure. -/
def force : Arrow := fun i => s.l.D (s.base i) + s.rr * pde i s.Z

/-- Hypotheses for the identities. In particular the last
three disallow overlap with taper derivatives. -/
structure Clear : Prop where
  unit : IsUnit s.area
  force : Closed s.force
  qY : pde 2 s.Y = 0
  qZ : pde 2 s.Z = 0
  radial : s.l.D s.Y * s.H = s.H * s.H
  flat_H (i) : pde i s.Y * s.H = pde i s.Z * s.H
  flat_v (i) : pde i s.Y * s.l.v = pde i s.Z * s.l.v

namespace Clear

variable {s}

private theorem pair_base (i) :
    pair s.l i s.base = pde i s.l.u * s.l.u + pde i s.l.v * s.ang := by
  rw [pair, Fin.sum_univ_three]
  rw [show s.base 2 = 0 from rfl, mul_zero, add_zero]
  rfl

private theorem pair_form (i) :
    pair s.l i s.form =
      pair s.l i s.base + s.h * ∑ j, pde i (s.l.vel j) * pde j s.Z := by
  rw [pair, pair, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form, mul_add, mul_left_comm (pde i (s.l.vel j)) s.h]

private theorem split (i) :
    lie s.l s.form i = s.l.D (s.base i) + s.l.D s.h * pde i s.Z +
      s.h * pde i s.H + pair s.l i s.base := by
  rw [lie, pair_form, form, D_add, D_mul, D_pde, ← H, mul_sub]
  abel

private theorem kinetic (i) (x : PhysQ) (e : pde i s.Y * x = pde i s.Z * x) :
    pde i (s.Y * x ^ 2) = x ^ 2 * pde i s.Z + pde i x * (s.area * x) := by
  rw [pde_mul, sq, pde_mul, ← mul_assoc, e, mul_assoc]
  unfold area
  ring

private theorem flat {a b} (e : a * s.H = b * s.H) : a * s.h = b * s.h := by
  rw [h, mul_left_comm, e, mul_left_comm]

variable (c : s.Clear)
include c

theorem area_inv : s.area * s.inv = 1 := Ring.mul_inverse_cancel _ c.unit

theorem area_h : s.area * s.h = s.H := by
  rw [h, ← mul_assoc, c.area_inv, one_mul]

theorem H_partial (i) :
    pde i s.H = 2 * pde i s.Z * s.h + s.area * pde i s.h := by
  calc pde i s.H
    _ = pde i (s.area * s.h) := by rw [c.area_h]
    _ = _ := by
      rw [pde_mul, area, two_mul, map_add, two_mul, add_mul, flat (c.flat_H i), ← add_mul]

private theorem acc : s.l.D s.h = s.rr + (s.l.v ^ 2 - s.h ^ 2) := by
  have radial : s.rr = s.l.D s.h + s.h ^ 2 - s.l.v ^ 2 :=
    Leibniz.radial_left s.l.D_mul s.Y s.H s.l.v (s.l.D_add ..) c.unit c.radial
  rw [radial]
  abel

-- force plus gradient of kinetic energy
private theorem identity (i) :
    lie s.l s.form i =
      s.force i + pde i s.l.u * s.l.u + pde i (s.Y * s.l.v ^ 2 + s.Y * s.h ^ 2) := by
  rw [split, pair_base, c.acc, c.H_partial, Sheet.force, map_add,
    kinetic _ _ (c.flat_v i), kinetic _ _ (flat (c.flat_H i))]
  unfold ang
  ring

theorem lie_closed : Closed (lie s.l s.form) := by
  intro i j
  rw [c.identity, c.identity, map_add, map_add, pde_mul]
  conv_rhs => rw [map_add, map_add, pde_mul]
  rw [c.force i j, pde_comm i j, mul_comm (pde j s.l.u) (pde i s.l.u), pde_comm i j]

theorem bracket (i) :
    s.l.bracket s.vort i = -(s.l.div * s.vort i) :=
  bracket_curl c.lie_closed _

end Clear

/-! ## Corrected derivatives -/

/-- Derivative with speed shear. -/
def Q (i) (d : PhysQ) (f : PhysQ) :=
  pde i f + d * pde 2 f

theorem Q_sub (i) (d f g : PhysQ) : Q i d (f - g) = Q i d f - Q i d g := by
  simp only [Q, map_sub, mul_sub]; exact sub_add_sub_comm ..

/-- Curl on the shear-corrected horizontal directions.
Its bare formula would use Q derivatives of `form`;
we expand, cancelling the second derivatives of Z. -/
def skewQ (d e : PhysQ) :=
  (Q 0 d s.ang + Q 0 d s.h * pde 1 s.Z) -
    (Q 1 e s.l.u + Q 1 e s.h * pde 0 s.Z)

private theorem skew_form (i j) :
    skew s.form i j =
      (pde i (s.base j) + pde i s.h * pde j s.Z) -
        (pde j (s.base i) + pde j s.h * pde i s.Z) := by
  simp only [skew, form, map_add, pde_mul, ← add_assoc]
  rw [pde_comm i j, add_sub_add_right_eq_sub]

namespace Clear

variable {s} (c : s.Clear)
include c

private theorem area_q : pde 2 s.area = 0 := by
  rw [area, two_mul, map_add, c.qY, add_zero]

theorem ang_q : pde 2 s.ang = s.area * pde 2 s.l.v := by
  rw [ang, pde_mul, c.area_q, zero_mul, zero_add]

private theorem H_q :
    pde 2 s.H = pde 2 s.l.u * pde 0 s.Z + pde 2 s.l.v * pde 1 s.Z := by
  have e := D_pde s.l 2 s.Z
  rw [c.qZ, D_zero, Fin.sum_univ_three, c.qZ, mul_zero, add_zero] at e
  exact sub_eq_zero.mp e.symm

theorem shear :
    pde 2 s.h = s.inv * (pde 2 s.l.u * pde 0 s.Z + pde 2 s.l.v * pde 1 s.Z) := by
  rw [← c.H_q, c.H_partial, c.qZ, mul_zero, zero_mul, zero_add,
    ← mul_assoc, mul_comm s.inv, c.area_inv, one_mul]

theorem axial :
    s.vort 0 = -(pde 2 s.ang + pde 2 s.h * pde 1 s.Z) := by
  change skew s.form 1 2 = _
  rw [s.skew_form, c.qZ, mul_zero, add_zero, show s.base 2 = 0 from rfl, map_zero, zero_sub]
  rfl

theorem side :
    s.vort 1 = pde 2 s.l.u + pde 2 s.h * pde 0 s.Z := by
  change skew s.form 2 0 = _
  rw [s.skew_form, c.qZ, mul_zero, add_zero, show s.base 2 = 0 from rfl, map_zero, sub_zero]
  rfl

theorem speed (d e) :
    s.vort 2 = s.skewQ d e + d * s.vort 0 + e * s.vort 1 := by
  rw [c.axial, c.side]
  change skew s.form 0 1 = _
  rw [s.skew_form, show s.base 0 = s.l.u from rfl, show s.base 1 = s.ang from rfl]
  unfold skewQ Q
  ring

theorem Q_h (i d) :
    Q i d s.h = s.inv * (Q i d s.H - 2 * pde i s.Z * s.h) := by
  rw [Q, Q, c.H_partial, c.H_partial, c.qZ, mul_zero, zero_mul, zero_add, add_assoc,
    add_sub_cancel_left, mul_left_comm d, ← mul_add, ← mul_assoc, mul_comm s.inv,
    c.area_inv, one_mul]

/-- Velocity of a component of `vort`, with a main term
`m` times the axial component subtracted off.

This rewrite prepares to drop the expensive vertical shear:
the bare speed derivative is coupled only to transverse curl.
We will bound shear itself by horizontal vorticity (via
`shear`, `axial`, `side`), closing a horizontal system. -/
theorem shifted (i d e m) :
    s.l.D (s.vort i) - m * s.vort 0 =
      (Q 0 d (s.l.vel i) - m) * s.vort 0 + Q 1 e (s.l.vel i) * s.vort 1 +
        s.skewQ d e * pde 2 (s.l.vel i) - s.l.div * s.vort i := by
  have h := c.bracket i
  rw [Motion.bracket, along_sum, Fin.sum_univ_three] at h
  rw [sub_eq_iff_eq_add.mp h, c.speed d e]
  unfold Q
  ring

end Clear
end Sheet

end SheetCirculation
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
