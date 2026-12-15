module

public import Mathlib.Algebra.Ring.GrindInstances

/-!
# Binary cubic forms

Polynomial identities in a normalization useful for Mordell's correspondence.
In addition to the cubic `F`, we use the Hessian quadratic form `H` and the
associated cubic `G`. Our main tool is a two-vector identity `bracket` expressing
the determinant of the values of `F,G` on a pair in terms of the Hessian and the
determinant of the pair.
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.Beal.Mordell

structure Cubic (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  B : R

variable {R : Type*} [CommRing R]

def det (p q : R × R) : R := p.1 * q.2 - p.2 * q.1

def combo (p q t : R × R) : R × R :=
  (p.1 * t.1 + q.1 * t.2, p.2 * t.1 + q.2 * t.2)

namespace Cubic

variable (f : Cubic R)

def Valid := 2 * f.B = f.b * f.c - f.a * f.d

variable (hf : f.Valid) (p q t : R × R)

def F (p : R × R) : R :=
  f.a * p.1 ^ 3 + 3 * f.b * p.1 ^ 2 * p.2 + 3 * f.c * p.1 * p.2 ^ 2 + f.d * p.2 ^ 3

def A := f.b ^ 2 - f.a * f.c
def C := f.c ^ 2 - f.b * f.d

/-- `-108` times this is the ordinary discriminant when valid. -/
def disc := f.B ^ 2 - f.A * f.C

def h (p q : R × R) :=
  f.A * p.1 * q.1 + f.B * (p.1 * q.2 + p.2 * q.1) + f.C * p.2 * q.2

def H (p : R × R) := f.h p p

def adj (p : R × R) : R × R :=
  (f.b * p.1 ^ 2 + 2 * f.c * p.1 * p.2 + f.d * p.2 ^ 2,
    -(f.a * p.1 ^ 2 + 2 * f.b * p.1 * p.2 + f.c * p.2 ^ 2))

def G (p : R × R) := f.h (f.adj p) p

theorem polar :
    f.H t * f.h p q = f.h p t * f.h q t - f.disc * det p t * det q t := by
  unfold H h disc det
  grobner

theorem dot_sq :
    f.h p q ^ 2 = f.H p * f.H q + f.disc * det p q ^ 2 := by
  have := f.polar p p q
  unfold H at *
  grobner

namespace Valid
variable {f}
include hf

theorem bracket :
    f.F q * f.G p - f.F p * f.G q =
      det p q * (3 * f.H p * f.H q + 4 * f.disc * det p q ^ 2) := by
  unfold F G H h adj disc A C det
  unfold Valid at hf
  grobner

theorem syzygy :
    f.G p ^ 2 = f.H p ^ 3 + f.disc * f.F p ^ 2 := by
  unfold F G H h adj disc A C
  unfold Valid at hf
  grobner

end Valid

def g := f.b * f.A - f.a * f.B

theorem F_one : f.F (1, 0) = f.a := by unfold F; grobner
theorem H_one : f.H (1, 0) = f.A := by simp [H, h]
theorem G_one : f.G (1, 0) = f.g := by unfold G g h adj; grobner

/-- Change of variables with columns `p,q`. -/
def trans (p q : R × R) : Cubic R where
  a := f.F p
  b := det (f.adj p) q
  c := det (f.adj q) p
  d := f.F q
  B := det p q ^ 2 * f.h p q

theorem trans_a : (f.trans p q).a = f.F p := rfl
theorem trans_B : (f.trans p q).B = det p q ^ 2 * f.h p q := rfl

theorem trans_F : (f.trans p q).F t = f.F (combo p q t) := by
  unfold trans combo F det adj
  grobner

namespace Valid
variable {f}
include hf

theorem trans_valid : (f.trans p q).Valid := by
  unfold Valid at *
  unfold trans det adj F h A C
  grobner

theorem trans_A : (f.trans p q).A = det p q ^ 2 * f.H p := by
  unfold Valid at hf
  unfold A trans det adj F H h A C
  grobner

theorem trans_C : (f.trans p q).C = det p q ^ 2 * f.H q := by
  unfold Valid at hf
  unfold C trans det adj F H h A C
  grobner

theorem trans_H : (f.trans p q).H t = det p q ^ 2 * f.H (combo p q t) := by
  rw [H, h, hf.trans_A, trans_B, hf.trans_C]
  unfold H h combo
  grobner

theorem trans_disc : (f.trans p q).disc = (det p q ^ 2) ^ 3 * f.disc := by
  rw [disc, hf.trans_A, trans_B, hf.trans_C]
  have := f.dot_sq p q
  grobner

theorem trans_g : (f.trans p q).g = det p q ^ 3 * f.G p := by
  rw [g, hf.trans_A, trans_B, trans_a]
  have hh : f.F p = det (f.adj p) p := by unfold F det adj; grobner
  rw [hh]
  unfold G trans H h det
  grobner

end Valid

theorem trans_shear_b (k : R) :
    (f.trans p (combo p q (k, 1))).b = (f.trans p q).b + k * (f.trans p q).a := by
  unfold trans det adj F combo
  grobner

theorem trans_shear_c (k : R) :
    (f.trans p (combo p q (k, 1))).c =
      (f.trans p q).c + k * (2 * (f.trans p q).b) + k ^ 2 * (f.trans p q).a := by
  unfold trans det adj F combo
  grobner

end Cubic

end OAI.NumberTheory.Beal.Mordell
