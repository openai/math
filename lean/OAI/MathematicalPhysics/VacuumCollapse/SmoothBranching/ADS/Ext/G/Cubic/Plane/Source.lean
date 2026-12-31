module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.PlaneThread
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Plane kernel: explicit source coefficients

Here we write down **formulas** for the response kernel in
`gfast` (black-hole manuscript; plane calculation). We will reproduce the flat four-wave rank
by direct expansion in this normalization, and track also the
lower order and memory terms exactly. We give an overview here;
other files handle proof that this kernel agrees with the Einstein
calculation, and proof of the right inverse, respectively.

* `Score`, first part: purely polynomial quantities used after
  normalizing at a point on the ray. Assumptions just arithmetic
  operations, so we can also use an efficient evaluator when
  verifying identities by reflection.
* `Score`, second part: explicit `response` in the coordinates of
  `Plane.Thread`. Real coefficients for synthesizing all the
  offset frequencies at once (`Kernel.tone`, `Kernel.say`).
* We include some basic identities for the normalized frame
  and scales.

Throughout the normalized calculation, write a dot for
`(chi * sin / D) ∂z` (`chi z = π/2 - z`). Frequencies in the
screen will carry a common factor `t` (not the name of the
thread): normalized derivatives there have symbols `(t,0)`,
`(-t,0)`, `(0,0)` on the three waves. We use `Scale` for the
slow parameters of the ray. Fourier parameter occurs in the
final formula only via the width phase and linearly (width derivative).

Here is the mechanism in the amplitude equations with individual
wave phases stripped.

* `Vec` = plus and cross polarizations. A leaf has normalized YY
  value `hat u`; a pair YY value is `pedestal + hat q`, where
  `pedestal` is bilinear in the two leaf polarizations.
* Subtracting the pedestal incorporates in advance the integration by
  parts (determination of the local `f'` coefficient).
  For instance in the flat case, in plane normalization with zero
  slow parameters, the algebra has a particular solution with q zero
  and the cubic answer `Ink.force` is purely local.
* `Ink.source` is our basic equivariant **trilinear** form. It
  determines even the pedestal TT above by partial gradient
  (`grad`: gradient in the i-th input of `dot z (source u)`).
* The dot derivatives of u and q are given by `spin` and `rhs`
  respectively. `M,N` are contractions of the q's with the u's.
  They're the only combinations one has to integrate to use the
  cubic answer `Ink.force`. Their driving terms are already
  `Scale.drive` applied to `Ink.source` on leaf polarizations.
* `Ink.force` has local terms `slow` and `fast` applied to
  `Ink.source`. In particular, with three plus polarizations at
  a point, `source` is plus times `-5 - √2/2`; `fast` gives
  this multiple of the unused-direction rank-one form, to be
  multiplied by `drift` (the total diffraction rate, linear in
  frequency). This is the flat nonvanishing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped Matrix

namespace Score

abbrev Vec (R : Type) := R × R
variable {R : Type}

def sum3 [Add R] (f : Fin 3 → R) := f 0 + f 1 + f 2

/-! ## Candidate formulas -/

/-- Two constants used throughout the plane calculation: h half and s √2. -/
structure Ink (R : Type) where
  h : R
  s : R

/-- Expansion matrix entries a, b, c (00, 01, 11) and dot derivative of log L. -/
structure Scale (R : Type) where
  a : R
  b : R
  c : R
  l : R

section
variable [Zero R] [One R] [Add R] [Sub R] [Neg R] [Mul R] [NatCast R]

def dot (u v : Vec R) := u.1 * v.1 + u.2 * v.2
def sc (a : R) (u : Vec R) : Vec R := (a * u.1, a * u.2)
def J (u : Vec R) : Vec R := (-u.2, u.1)

def form (x y z : R) : Sq 2 R := !![x, y; y, z]
def hat (u : Vec R) : Sq 2 R := form u.1 u.2 (-u.1)
def unit (d : R) := form d 0 d
def flat (x : R) (A : Sq 2 R) := Matrix.of fun i j => x * A i j

namespace Ink
variable (k : Ink R)

/-- Carrier ratios. -/
def r (i : Fin 3) : R := ![1, k.s, -(1 + k.s)] i
def ri (i : Fin 3) : R := ![1, k.h * k.s, 1 - k.s] i
def alpha (i : Fin 3) : R := ![-4 - k.s, -1 - 5 * k.h * k.s, 3 * k.s] i
def trace (i : Fin 3) : R := ![3 + k.s, k.h * (3 + k.s), 5 - 3 * k.s] i

def source (u : Fin 3 → Vec R) : Vec R :=
  sum3 fun i => sc (k.alpha i * dot (u (i + 1)) (u (i + 2))) (u i)

/-- For x, y in slots i+1, i+2. -/
def grad (i : Fin 3) (z x y : Vec R) : Vec R :=
  sc (k.alpha i * dot x y) z +
  sc (k.alpha (i + 1) * dot z x) y +
  sc (k.alpha (i + 2) * dot z y) x

def offset (i : Fin 3) (x y : Vec R) : Vec R :=
  sc (-k.ri i) (k.grad i (1, 0) x y)

def pedestal (i : Fin 3) (x y : Vec R) : Sq 2 R :=
  unit (k.trace i * dot x y) + hat (k.offset i x y)

def M (u q : Fin 3 → Vec R) : R :=
  (4 - 2 * k.s) * (dot (u 0) (q 0) + dot (u 1) (q 1))
def N (u q : Fin 3 → Vec R) : R :=
  sum3 fun i => k.r i * dot (J (u i)) (q i)

end Ink

/-- Normalized velocity of the metric screen. -/
def Scale.step (e : Scale R) : Sq 2 R :=
  form (2 * e.a) (2 * e.b) (2 * e.c)
/-- Frame change coefficients. -/
def Scale.spinMat (e : Scale R) : Sq 2 R :=
  !![e.l - e.a, 0; -(2 * e.b), e.l - e.c]
def Scale.shear (e : Scale R) : Sq 2 R :=
  form (2 * e.b) (e.c - e.a) (-(2 * e.b))
def Scale.aim (e : Scale R) : Vec R := (-e.c, -e.b)

def mul2 (A B : Sq 2 R) := Matrix.of fun i j => A i 0 * B 0 j + A i 1 * B 1 j

/-- Normalized screen velocity from B and its dot derivative, g containing phase. -/
def Scale.vel (e : Scale R) (B B' : Sq 2 R) (g : R) : Sq 2 R :=
  B' - mul2 e.spinMatᵀ B - mul2 B e.spinMat + flat g B

def side (t : R) (i : Fin 3) := ![t, -t, 0] i

namespace Ink
variable (k : Ink R) (e : Scale R) (t : R)

def mu : R := e.l - k.h * (e.a + e.c)

def spin (u : Vec R) := sc (2 * e.b) (J u) + sc (k.mu e) u

def slow (z : Vec R) : Sq 2 R :=
  let p := z.1
  let y := k.h * z.2
  form (k.h * e.c * p + 3 * e.b * y) (k.h * (-3 * e.a + 5 * e.c) * y) (-k.h * e.a * p - 5 * e.b * y)

def fast (z : Vec R) := form 0 (k.h * z.2) z.1

def phase (i : Fin 3) : R := k.h * k.ri i * side t i * side t i
def drift : R := k.h * (1 + k.h * k.s) * t * t

def rhs (i : Fin 3) (x y q : Vec R) : Vec R :=
  k.spin e q + sc (e.l - k.drift t) q + sc (k.ri i) (k.grad i e.aim x y)

def force (u q : Fin 3 → Vec R) : Sq 2 R :=
  k.slow e (k.source u) + flat (k.N u q) e.shear +
  flat (k.drift t) (k.fast (k.source u) + flat (k.M u q) (form 1 0 0))

end Ink
end

def Scale.drive [Add R] [Neg R] [Sub R] [Mul R] [NatCast R]
    (e : Scale R) (z : Vec R) : Fin 2 → R :=
  ![2 * (-e.c * z.1 - e.b * z.2), e.c * z.2 - e.b * z.1]

/-! ## Frame and kernel -/

variable [Zoom]

def inkK : Ink K := ⟨2⁻¹, K.sqrt 2⟩

/-- Coordinates of the trace-free part of a symmetric matrix. -/
def pol {R : Type} [Field R] (h : Sq 2 R) : Vec R := ((h 0 0 - h 1 1) / 2, h 0 1)

section
variable (t : Thread) (e : Col 2 K)

/-- Rate factor: the dot derivative is `rate * ∂z`. -/
def rate (z : K) : K := chi z * z.sin / t.D z
/-- Log derivative of Lt (dot derivative). -/
def ell (z : K) : K := -(z.sin + chi z * z.cos) / t.D z
def vol (z : K) : K := (t.H z).det.sqrt
/-- Envelope for homogeneous polarization transport. -/
def env (z : K) : K := ((vol t z).sqrt)⁻¹

open scoped Classical in
def anchor : Col 2 K := if e = 0 then ![1, 0] else e

/-- Adjugate pairing. -/
def width (z : K) : K :=
  let h := t.H z
  h 1 1 * e 0 ^ 2 - 2 * h 0 1 * e 0 * e 1 + h 0 0 * e 1 ^ 2

/-- Length of the tilt covector. -/
def len (z : K) : K := (width t e z).sqrt / vol t z

/-- Orthonormal frame, adapted to the tilt; anchored even when e vanishes. -/
def frame (z : K) : Sq 2 K :=
  let h := t.H z
  let p := anchor e
  (width t p z).sqrt⁻¹ •
  !![(h 1 1 * p 0 - h 0 1 * p 1) / vol t z, -p 1;
     (h 0 0 * p 1 - h 0 1 * p 0) / vol t z, p 0]

def co (z : K) : Sq 2 K := (frame t e z)ᵀ * t.H z

def inFrame (z : K) (B : Sq 2 K) : Sq 2 K :=
  (frame t e z)ᵀ * B * frame t e z

/-- Includes the constant 2π. -/
def outFrame (z : K) (B : Sq 2 K) : Sq 2 K :=
  (2 * K.pi) • ((co t e z)ᵀ * B * co t e z)

/-- Polarization rotation rate (z derivative). -/
def turn (z : K) : K := inFrame t e z (t.dH z) 0 1

def angle (z : K) : K := integralZ (boxZ 0 z) (turn t e)

def scale (z : K) : Scale K :=
  let B := inFrame t e z (t.dH z)
  let c := rate t z / 2
  ⟨ell t z + c * B 0 0, c * B 0 1, ell t z + c * B 1 1, ell t z⟩

def rot (θ : K) (u : Vec K) : Vec K :=
  θ.cos • u + θ.sin • J u

def start (X : Sq 2 K) : Vec K :=
  pol ((chi 0)⁻¹ • inFrame t e 0 X)

/-- Polarization resulting from wall slope X. -/
def leaf (z : K) (X : Sq 2 K) : Vec K :=
  (env t z / env t 0) • rot (angle t e z) (start t e X)

variable (sl : Slopes)

/-- Trilinear source from transported polarizations. -/
def peak (z : K) : Vec K :=
  inkK.source (fun i => leaf t e z (sl i))

/-- Two memory drives; slot 0 couples to the fast output, slot 1 to
the slow output. -/
def drive (z : K) (j : Cell) : K :=
  (scale t e z).drive (peak t e sl z) j / env t z ^ 2

/-- Memory kernel for the specified wall slopes. -/
def response : Kernel where
  c z := outFrame t e z (inkK.slow (scale t e z) (peak t e sl z))
  b z := t.eta z e • outFrame t e z (inkK.fast (peak t e sl z))
  A z := ![0, env t z ^ 2 • outFrame t e z (scale t e z).shear]
  B z := ![(t.eta z e * env t z ^ 2) • outFrame t e z (form 1 0 0), 0]
  h z j := t.D z / chi z ^ 2 * drive t e sl z j

end
end Score

@[instance_reducible] def makeKernelData : KernelData := ⟨Score.response⟩
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Cubic.Plane.makeKernelData

namespace Score
variable [Zoom]

/-! ## Frame identities -/

lemma anchor_eq {e : Col 2 K} (he : e ≠ 0) : anchor e = e :=
  ite_eq_right he

lemma anchor_ne (e : Col 2 K) : anchor e ≠ 0 := by
  unfold anchor
  split
  · exact fun h => one_ne_zero (congrFun h 0)
  · assumption

lemma frame_anchor (t : Thread) (e : Col 2 K) (z : K) :
    frame t (anchor e) z = frame t e z := by
  rw [frame, anchor_eq (anchor_ne e)]
  rfl

structure Site (t : Thread) (z : K) : Prop where
  chi_pos : 0 < chi z
  sym : (t.H z).IsSymm
  det : 0 < (t.H z).det
  entry : 0 < t.H z 0 0
  shift : t.D z ≠ 0

variable {Z z : K} {t : Thread}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Thread.Span.site
    (s : t.Span Z) (hz : z ∈ Icc 0 Z) : Site t z :=
  ⟨sub_pos.mpr (hz.2.trans_lt s.ok.2), s.Hsym _ hz, s.hdet _ hz,
    s.h00 _ hz, s.dne _ hz⟩

namespace Site
variable (h : Site t z)
include h

lemma vol_pos : 0 < vol t z := K.sqrt_pos.mpr h.det

lemma vol_sq : vol t z ^ 2 = (t.H z).det := K.sq_sqrt h.det.le

lemma env_pos : 0 < env t z := inv_pos.mpr (K.sqrt_pos.mpr h.vol_pos)

lemma entry_mul_width (e : Col 2 K) :
    t.H z 0 0 * width t e z =
      (t.H z).det * (e 0) ^ 2 + (t.H z 0 0 * e 1 - t.H z 0 1 * e 0) ^ 2 := by
  rw [width, Matrix.det_fin_two, h.sym.apply 0 1]
  ring

lemma width_pos {e : Col 2 K} (he : e ≠ 0) : 0 < width t e z := by
  apply pos_of_mul_pos_right _ h.entry.le
  rw [h.entry_mul_width]
  by_cases q : e 0 = 0
  · have r : e 1 ≠ 0 := by
      intro r
      apply he
      funext i
      fin_cases i
      exact q
      exact r
    rw [q, mul_zero, sub_zero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h.det.le (sq_nonneg _))
      (sq_pos_of_ne_zero (mul_ne_zero h.entry.ne' r))
  · exact add_pos_of_pos_of_nonneg (mul_pos h.det (sq_pos_of_ne_zero q)) (sq_nonneg _)

lemma len_pos {e : Col 2 K} (he : e ≠ 0) : 0 < len t e z :=
  div_pos (K.sqrt_pos.mpr (h.width_pos he)) h.vol_pos

omit h in
private lemma orth_aux (H : Sq 2 K) (x y v : K)
    (hH : H 1 0 = H 0 1) (hv : v ≠ 0) (hd : v ^ 2 = H.det) :
    let p := H 1 1 * x - H 0 1 * y
    let q := H 0 0 * y - H 0 1 * x
    let P := !![p / v, -y; q / v, x]
    Pᵀ * H * P = (H 1 1 * x ^ 2 - 2 * H 0 1 * x * y + H 0 0 * y ^ 2) • (1 : Sq 2 K) := by
  intro p q P
  rw [Matrix.det_fin_two, hH] at hd
  have eq : Pᵀ * H = !![v * x, v * y; -q, p] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, p, q, Matrix.mul_apply, Fin.sum_univ_two, hH]
    · field_simp
      linear_combination -x * hd
    · field_simp
      linear_combination -y * hd
    · ring
    · ring
  rw [eq]
  have e : H 1 1 * x ^ 2 - 2 * H 0 1 * x * y + H 0 0 * y ^ 2 = p * x + q * y := by dsimp [p, q]; ring
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

lemma co_mul (e : Col 2 K) : co t e z * frame t e z = 1 := by
  dsimp only [co, frame]
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    orth_aux _ _ _ _ (h.sym.apply 0 1) h.vol_pos.ne' h.vol_sq]
  have hw := h.width_pos (anchor_ne e)
  rw [smul_smul, ← sq, inv_pow, K.sq_sqrt hw.le, smul_smul, ← width,
    inv_mul_cancel₀ hw.ne', one_smul]

lemma mul_co (e : Col 2 K) : frame t e z * co t e z = 1 :=
  mul_eq_one_comm.mp (h.co_mul _)

lemma co_sq (e : Col 2 K) : (co t e z)ᵀ * co t e z = t.H z := by
  rw [co, Matrix.transpose_mul, Matrix.transpose_transpose, h.sym.eq, Matrix.mul_assoc,
    ← co, h.mul_co, Matrix.mul_one]

lemma frame_sq (e : Col 2 K) :
    frame t e z * (frame t e z)ᵀ = (t.H z)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_assoc, ← co, h.mul_co]

lemma aim (e : Col 2 K) : e ᵥ* frame t e z = ![len t e z, 0] := by
  by_cases he : e = 0
  · subst e
    rw [Matrix.zero_vecMul]
    simp [len, width]
    funext j; fin_cases j <;> rfl
  dsimp only [frame, len]
  rw [anchor_eq he, Matrix.vecMul_smul]
  have hw := h.width_pos he
  have hne := (K.sqrt_pos.mpr hw).ne'
  funext j
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hne,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases j <;> simp
  · rw [← mul_div_assoc (width t e z).sqrt, ← sq, K.sq_sqrt hw.le, width]
    ring
  · ring

lemma eta (e : Col 2 K) : t.eta z e = len t e z ^ 2 / 2 := by
  rw [Thread.eta, ← h.frame_sq e, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose, h.aim]
  simp [dotProduct, Fin.sum_univ_two, sq]

end Site

/-! ## Radial scale identities -/

lemma sin_lower (hz : 0 < z) (hχ : 0 < chi z) : 2 / K.pi * z ≤ z.sin := by
  have s := Reads.rep z
  have t := s.ev_lt (Reads.pi_const.div (.ofNat 2) two_ne_zero) (sub_pos.mp hχ)
  exact (((Reads.ofNat 2).div Reads.pi_const K.pi_ne_zero).mul s).le s.sin
    (((s.ev_pos hz).and t).mono fun ⟨p, l⟩ => Real.mul_le_sin p.le l.le)

lemma sin_upper (hz : 0 ≤ z) : z.sin ≤ z := by
  apply (le_abs_self _).trans
  simpa [K.sin_zero, abs_of_nonneg hz] using K.abs_sin_sub_sin_le z 0

lemma Site.sin_pos (h : Site t z) (hz : 0 < z) : 0 < z.sin :=
  (mul_pos (div_pos zero_lt_two K.pi_pos) hz).trans_le (sin_lower hz h.chi_pos)

lemma Site.Lt_pos (h : Site t z) (hz : 0 < z) : 0 < Lt z :=
  div_pos h.chi_pos (h.sin_pos hz)

lemma Site.rate_ne (h : Site t z) (hz : 0 < z) : rate t z ≠ 0 :=
  div_ne_zero (mul_pos h.chi_pos (h.sin_pos hz)).ne' h.shift

lemma Site.rate_mul_Lt (h : Site t z) (hz : 0 < z) :
    rate t z * Lt z = chi z ^ 2 / t.D z := by
  have := h.sin_pos hz
  unfold rate Lt
  field_simp

lemma chi_has (z v : K) : HasDifZ chi z v (-v) := by
  rw [← zero_sub]
  exact .sub (.const _) .id

lemma Site.Lt_has [ElemTheory] (h : Site t z) (hz : 0 < z) :
    HasDifZ Lt z (rate t z) (ell t z * Lt z) := by
  let v := rate t z
  have s := h.sin_pos hz
  have he : ell t z * Lt z = (-v * z.sin - chi z * (z.cos * v)) / z.sin ^ 2 := by
    unfold v ell Lt rate
    field_simp
    ring
  rw [he]
  exact (chi_has z v).div HasDifZ.id.sin s.ne'

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane
