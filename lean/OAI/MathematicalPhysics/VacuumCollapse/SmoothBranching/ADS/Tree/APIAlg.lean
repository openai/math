module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Diamond tree: the plane-wave calculation

For the quartic of ADS (`qquartic`). We use
the tree in flat conformal coordinates. Instead of passing through a SUSY
computation we work directly with metric plane waves.

This file describes the waves and states the intermediate results of the
local calculation (`AlgAPI`); they involve no distributions, and notably
**no momentum-conservation constraint**. We use them later *inside*
compactly supported momentum integrals over several independent spins.
The particular solution in a two-wave channel carries no implicit
boundary-value prescription: we allow its leading wall value to be nonzero,
and will account for the correction by a separate wall integral.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open Function Matrix Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Agrees on `s` with a quotient of globally real analytic functions, with
no poles there. The denominator is real even for a complex-valued function. -/
def Fractional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set E) (f : E → F) : Prop :=
  ∃ (p : E → F) (q : E → ℝ), ContDiff ℝ ω p ∧ ContDiff ℝ ω q ∧
    ∀ x ∈ s, q x ≠ 0 ∧ q x • f x = p x

namespace Plane

open Complex (I)

/-! ## Coordinates and plane waves

We work in the flat chart with **radial index first**. All fields are compact
in the conformal-weight sense (as in `WAction`, not a statement about
support). We use a complex radial momentum so that the plane wave
calculation also applies to the decaying wave probing spacelike modes.
-/

def r (X : V 4) : ℝ := X 0

def y (X : V 4) : V 3 := fun i ↦ X i.succ

def pt (ρ : ℝ) (x : V 3) : V 4 := Fin.cons ρ x

def s (X : V 4) : ℂ := I * r X

def mode (k : V 3) (b : ℂ) (X : V 4) : ℂ :=
  Complex.exp (I * (k ⬝ᵥ y X : ℝ) + b * s X)

def embed (A : CM 3) : CM 4 :=
  of (Fin.cons 0 fun i ↦ Fin.cons 0 (A i))

def eta : CM 4 :=
  diagonal (arr4 1 (-1) 1 1)

abbrev Field4 := V 4 → CM 4

def bg : Field4 := fun _ ↦ eta

def vec (k : V 3) : CV 3 := fun i ↦ k i

def tr (A : CM 3) : ℂ := (ceta3 * A).trace

/-- Tangential pairing via matrix multiplication (bilinear). -/
def dot (A B : CM 3) : ℂ := tr (A * ceta3 * B)

structure TT (k : V 3) (A : CM 3) : Prop where
  symm : A.IsSymm
  tf : tr A = 0
  trans : A *ᵥ (ceta3 *ᵥ vec k) = 0

abbrev Leg := V 3 × ℂ × CM 3

def Leg.k (l : Leg) : V 3 := l.1
def Leg.b (l : Leg) : ℂ := l.2.1
def Leg.A (l : Leg) : CM 3 := l.2.2

def Leg.rev (l : Leg) : Leg := (l.k, -l.b, -l.A)

structure GoodLeg (l : Leg) : Prop where
  tt : TT l.k l.A
  null : (minkSq l.k : ℂ) + l.b ^ 2 = 0

def wave (l : Leg) (X : V 4) : CM 4 :=
  (mode l.k l.b X * (1 - l.b * s X)) • embed l.A

/-! ## Polarizations

`out` is true for an outgoing unit (so *both* momenta are taken negatively),
`flip` identifies the radial sheet. Importantly, the argument of `plane`
is in **sheet coordinates**, i.e. *after* applying the flip. Thus `flip`
appears in the polarization and in the argument of the amplitude, *not*
in either momentum.
-/

def negate {E : Type*} [Neg E] (out : Bool) (x : E) : E :=
  if out then -x else x

def plane (out flip : Bool) (a : V 4) : Leg :=
  let b : ℂ := ↑(negate out (rad a))
  (negate out (tang a), b, (b ^ 3)⁻¹ • zsq (mirror (flip ^^ out) a))

def amp (out : Bool) (f : V 4 → ℂ) (x : V 4) : ℂ :=
  if out then conj (f x) else f x

/-- The standing-wave packet; used for amplitudes supported away from
zero radial momentum. -/
def packet (out : Bool) (f : V 4 → ℂ) (X : V 4) : CM 4 :=
  ∑ flip : Bool, ∫ a : V 4, amp out f (mirror flip a) • wave (plane out flip a) X

/-! ## Channels

A coupling assigns to each pair two constant profile matrices, say `U,W`.
The response to the quadratic forcing will have profile `(1−bs) U + s² W`
times the total mode (here `b` is the *total* radial momentum).
-/

structure Compatible (l m : Leg) : Prop where
  radial : l.b + m.b ≠ 0
  mass : (minkSq (l.k + m.k) : ℂ) + (l.b + m.b) ^ 2 ≠ 0

abbrev Coupling := Leg → Leg → CM 3 × CM 3

def channel (c : Coupling) (l m : Leg) (X : V 4) : CM 4 :=
  mode (l.k + m.k) (l.b + m.b) X •
    embed ((1 - (l.b + m.b) * s X) • (c l m).1 + s X ^ 2 • (c l m).2)

/-- Sum of wall matrices `U` in *physical* leg variables (before flips). -/
def wallMatrix (c : Coupling) (o p : Bool) (a : Pr) : CM 3 :=
  ∑ e : Signs, (c (plane o e.1 (mirror e.1 a.1)) (plane p e.2 (mirror e.2 a.2))).1

/-- Interior obstruction paired against leg four. This is the mixed
third-order coefficient of the compact equation with the three channel
responses inserted. We do not include the action weight `r⁻⁴` here. -/
def cubicDensity (h₁ h₂ h₃ h₄ p₁₂ p₁₃ p₂₃ : Field4) (X : V 4) : ℂ :=
  Ext.EE.pair (h₄ X)
    (WAction.d3S r 1 bg h₁ h₂ h₃ X +
     WAction.d2S r 1 bg p₁₂ h₃ X +
     WAction.d2S r 1 bg p₁₃ h₂ X +
     WAction.d2S r 1 bg p₂₃ h₁ X)

def treeDensity (c : Coupling) (e : Branch) (a : Quad) : V 4 → ℂ :=
  let i := plane false e.1.1 a.1.1
  let j := plane false e.1.2 a.1.2
  let k := plane true e.2.1 a.2.1
  let l := plane true e.2.2 a.2.2
  cubicDensity (wave i) (wave j) (wave k) (wave l)
    (channel c i j) (channel c i k) (channel c j k)

/-! ## Canonical test for the coefficients

Set `m=(1,i), n=(1,-i)`. At `B=0` the pairs are
`C=√r [m, 2n], D=C [[1,-t],[t,1]]/√r`, with `r=1+t²`. We also use a
transverse deformation keeping the tangential momentum balance but
with radial fault `B` (near zero).
-/

def canR (t : ℝ) := 1 + t ^ 2

def Can.aSq (t B : ℝ) := canR t + B / 2
def Can.bSq (t B : ℝ) := 4 * canR t - B / 2

def Can.m : V 4 := arr4 1 0 0 1
def Can.n : V 4 := arr4 1 0 0 (-1)

open Can in
def canonical (t B : ℝ) : Quad :=
  ((Real.sqrt (aSq t B) • m, Real.sqrt (bSq t B) • n),
    m + (2 * t) • n, (-t) • m + (2 : ℝ) • n)

structure Visible (t : ℝ) : Prop where
  pos : 0 < t
  ne_half : t ≠ 1 / 2
  ne_two : t ≠ 2

namespace Can

def s2 (t : ℝ) := 4 * t ^ 2 / (canR t) ^ 2

def h (t : ℝ) (σ τ : Signs) : ℝ :=
  if σ.1 = σ.2 then
    if τ = σ then 1 else 0
  else if τ = σ then 1 / (canR t) ^ 4
  else if τ = signsCompl σ then t ^ 8 / (canR t) ^ 4 else 0

def w (t : ℝ) (e : Branch) := 2 / s2 t * h t e.1 e.2

def κ (e : Branch) : ℝ := if e.1.1 = e.1.2 then 1 else 0

def shift (e : Branch) : ℝ := 2 * negate e.1.1 1 - negate e.1.2 1 / 2

def K2 (t : ℝ) (e : Branch) := 64 * (canR t) ^ 2 * w t e

def K1 (t : ℝ) (e : Branch) := -24 * canR t * w t e

def K0 (t : ℝ) (e : Branch) :=
  (16 / s2 t - 16 * κ e - 16 * shift e ^ 2) * w t e

end Can

/-- Identities on the top three coefficients; the derivative combinations
are those appearing when transferring derivatives off a delta on the
radial-fault sheet. -/
structure Values (c : ℕ → ℝ → ℂ) (t : ℝ) (e : Branch) : Prop where
  two : c 4 0 = Can.K2 t e
  one : c 3 0 - 2 * deriv (c 4) 0 = Can.K1 t e
  zero : c 2 0 - deriv (c 3) 0 + deriv (deriv (c 4)) 0 = Can.K0 t e

end Plane

/-! ## Plane-wave calculation: intermediate results

* `wave_eq` and `channel_eq` are the one-leg and two-leg Einstein equations.
* `solve` gives the coupling for the channel. It obeys the even reflection
  rule needed for building an even particular solution from standing waves.
* `coeff` gives the cubic density (with a fourth external wave as test): after
  the overall factor `−2 r²` times the total mode, it is a polynomial of degree
  ≤ 4 in `s`. Its low coefficients fit together through `coeff_one`. The parity
  of each coefficient under radial reversal matches its degree.
* The coefficients extend as fractions, regular on a set also containing
  suitable canonical points. Their values and derivatives in the combinations
  specified in `Values` are explicit there. This will be used together with
  symmetries of the **kernel**, rather than requiring a priori covariance
  of individual off-shell coefficients.
* The contraction `wallMatrix_null` concerns a crossed pair whose spinors
  have a common real column (a parametrization used in the cone calculation).
  It tests the corresponding wall metric against the square of a null
  covector transverse to the momentum; in particular this contraction doesn't
  see traces or longitudinal terms.
-/

open Plane in
class AlgAPI where
  wave_eq {l : Leg} (hl : GoodLeg l) (X) :
    WAction.dS r 1 bg (wave l) X = 0
  solve : Coupling
  channel_eq {l m : Leg} (hl : GoodLeg l) (hm : GoodLeg m)
    (hlm : Compatible l m) (X) :
    WAction.dS r 1 bg (channel solve l m) X +
    WAction.d2S r 1 bg (wave l) (wave m) X = 0
  solve_rev (l m : Leg) : solve l.rev m.rev = solve l m
  solve_symm {l m : Leg} (hl : GoodLeg l) (hm : GoodLeg m) :
    (solve l m).1.IsSymm ∧ (solve l m).2.IsSymm
  solve_smooth {l m : Leg} (h : Compatible l m) :
    ContDiffAt ℝ ∞ (uncurry solve) (l, m)

  -- Bilinear scaling of the wall profile
  solve_smul (l m : Leg) (z w : ℂ) :
    (solve (l.k, l.b, z • l.A) (m.k, m.b, w • m.A)).1 = (z * w) • (solve l m).1
  -- The null contraction needed at a cone-channel vertex
  wallMatrix_null (n b c : V 2)
    (hx : rad (ofCols n b) ≠ 0) (hy : rad (ofCols n c) ≠ 0)
    (ht : Transverse (ofCols n b) (ofCols n c)) :
    let ℓ := vec (polar (b - c) (b - c))
    dot (vecMulVec ℓ ℓ) (wallMatrix solve false true (ofCols n b, ofCols n c)) = 4
  coeff : ℕ → Branch → Quad → ℂ
  density {a : Quad} (ha : Good a) (e : Branch) (X) :
    treeDensity solve e a X =
    (-2 * (r X : ℂ) ^ 2) * mode (balance a) (radial a) X *
    (∑ j ∈ Finset.range 5, s X ^ j * coeff j e a)
  coeff_one (e : Branch) (a) : coeff 1 e a = -(radial a : ℂ) * coeff 0 e a
  parity (j) (e : Branch) (a : Quad) :
    coeff j (branchCompl e) (quadFlips (branchCompl e) a) =
      (-1) ^ j * coeff j e (quadFlips e a)
  domain : Set Quad
  isOpen : IsOpen domain
  good_sub : good ⊆ domain
  canonical_mem {t} (h : Visible t) : canonical t 0 ∈ domain
  fractional (j) (e : Branch) : Fractional domain (coeff j e)
  values {t} (h : Visible t) (e : Branch) :
    Values (fun j B ↦ coeff j e (canonical t B)) t e

namespace Plane

export AlgAPI (solve coeff)

/-- Pair vertex as a function of physical leg variables. -/
def vertex [AlgAPI] := wallMatrix solve

theorem vertex_null [AlgAPI] (n b c : V 2)
    (hx : rad (ofCols n b) ≠ 0) (hy : rad (ofCols n c) ≠ 0)
    (ht : Transverse (ofCols n b) (ofCols n c)) :
    let ℓ := vec (polar (b - c) (b - c))
    dot (vecMulVec ℓ ℓ) (vertex false true (ofCols n b, ofCols n c)) = 4 :=
  AlgAPI.wallMatrix_null n b c hx hy ht

/-! ## Basic coordinate algebra -/

section

variable (ρ : ℝ) (x : V 3) (X : V 4)

@[simp] theorem r_pt : r (pt ρ x) = ρ := rfl
@[simp] theorem y_pt : y (pt ρ x) = x := rfl

@[simp] theorem pt_r_y : pt (r X) (y X) = X := by
  funext i
  cases i using Fin.cases
  · exact Fin.cons_zero ..
  · exact Fin.cons_succ ..

theorem dot_ry (X' : V 4) : X ⬝ᵥ X' = r X * r X' + y X ⬝ᵥ y X' :=
  Fin.sum_univ_succ _

theorem lin_r : Lin r := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem lin_y : Lin y := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem lin_pt : Lin (uncurry pt) :=
  (lin_r.prod lin_y).of_inverse pt_r_y (fun _ ↦ rfl)

theorem lin_cast : Lin (fun t : ℝ ↦ (t : ℂ)) :=
  .of_linear Complex.ofRealCLM.toLinearMap

theorem lin_s : Lin s :=
  (Lin.of_linear (LinearMap.mulLeft ℝ Complex.I)).comp (lin_cast.comp lin_r)

end

@[simp] theorem eta_transpose : etaᵀ = eta := by simp [eta]

@[simp] theorem eta_mul_self : eta * eta = 1 := by
  rw [eta, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

@[simp] theorem eta_inv : eta⁻¹ = eta := inv_eq_right_inv eta_mul_self

section

variable (A B : CM 3)

@[simp] theorem embed_zero_left (j : Fin 4) : embed A 0 j = 0 := rfl

@[simp] theorem embed_zero_right (i : Fin 4) : embed A i 0 = 0 := by
  cases i using Fin.cases <;> rfl

@[simp] theorem embed_succ (i j : Fin 3) : embed A i.succ j.succ = A i j := rfl

private theorem embed_eq (M : CM 4) (h0 : ∀ j, M 0 j = 0) (h1 : ∀ i, M i 0 = 0)
    (h : ∀ i j : Fin 3, M i.succ j.succ = A i j) : embed A = M := by
  apply ext; intro i j
  cases i using Fin.cases
  · exact (h0 _).symm
  cases j using Fin.cases
  · rw [embed_zero_right, h1]
  · exact (h ..).symm

theorem embed_add : embed (A + B) = embed A + embed B :=
  embed_eq _ _ (by simp) (by simp) (fun _ _ ↦ rfl)

theorem embed_smul (z : ℂ) : embed (z • A) = z • embed A :=
  embed_eq _ _ (by simp) (by simp) (fun _ _ ↦ rfl)

def embedL : CM 3 →L[ℂ] CM 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := embed, map_add' := embed_add, map_smul' := fun _ _ ↦ embed_smul .. }

@[simp] theorem embedL_apply : embedL A = embed A := rfl

theorem lin_embed : Lin embed := .of_linear (embedL.toLinearMap.restrictScalars ℝ)

@[simp] theorem embed_zero : embed 0 = 0 := lin_embed.map_zero

theorem embed_transpose : embed Aᵀ = (embed A)ᵀ :=
  embed_eq _ _ (by simp) (by simp) (fun _ _ ↦ rfl)

theorem embed_symm {M : CM 3} (h : M.IsSymm) : (embed M).IsSymm := by
  rw [Matrix.IsSymm, ← embed_transpose, h.eq]

end

/-! ## Tangential pairings -/

section

variable (k l : V 3) (x y : CV 3) (A B C : CM 3)

theorem lin_vec : Lin vec :=
  ⟨fun _ _ ↦ funext fun _ ↦ lin_cast.map_add ..,
    fun _ _ ↦ funext fun _ ↦ lin_cast.map_smul ..⟩

theorem cmink_vec : cmink (vec k) (vec l) = mink k l := by
  rw [cmink_def, mink_def]; push_cast; rfl

def trL : CM 3 →L[ℂ] ℂ :=
  ((traceLinearMap _ ℂ ℂ).comp (LinearMap.mulLeft ℂ ceta3)).toContinuousLinearMap

@[simp] theorem trL_apply : trL A = tr A := rfl

theorem lin_tr : Lin tr := .of_linear (trL.toLinearMap.restrictScalars ℝ)

theorem tr_add : tr (A + B) = tr A + tr B := lin_tr.map_add ..

@[simp] theorem tr_zero : tr 0 = 0 := lin_tr.map_zero

theorem tr_neg : tr (-A) = -tr A := lin_tr.map_neg _

theorem tr_sub : tr (A - B) = tr A - tr B := lin_tr.map_sub ..

theorem tr_smul (z : ℂ) : tr (z • A) = z * tr A := trL.map_smul z A

theorem tr_outer : tr (vecMulVec x y) = cmink x y := by
  rw [tr, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, cmink_comm]; rfl

theorem bil_pair : Bil dot :=
  (bil_matmul.pre (bil_matmul.left ceta3) Lin.id).post lin_tr

theorem dot_add : dot A (B + C) = dot A B + dot A C := bil_pair.add_right ..

theorem add_dot : dot (A + B) C = dot A C + dot B C := bil_pair.add_left ..

@[simp] theorem dot_zero : dot A 0 = 0 := (bil_pair.right A).map_zero

@[simp] theorem zero_dot : dot 0 A = 0 := (bil_pair.left A).map_zero

theorem dot_neg : dot A (-B) = -dot A B := (bil_pair.right A).map_neg _

theorem neg_dot : dot (-A) B = -dot A B := (bil_pair.left B).map_neg _

theorem dot_sub : dot A (B - C) = dot A B - dot A C := (bil_pair.right A).map_sub ..

theorem sub_dot : dot (A - B) C = dot A C - dot B C := (bil_pair.left C).map_sub ..

theorem dot_smul (z : ℂ) : dot A (z • B) = z * dot A B := by
  unfold dot; rw [Matrix.mul_smul, tr_smul]

theorem smul_dot (z : ℂ) : dot (z • A) B = z * dot A B := by
  unfold dot; rw [Matrix.smul_mul, Matrix.smul_mul, tr_smul]

theorem dot_outer : dot A (vecMulVec x y) = cmink (A *ᵥ (ceta3 *ᵥ x)) y := by
  rw [dot, mul_vecMulVec, tr_outer, mulVec_mulVec]

theorem dot_comm : dot A B = dot B A := by
  have h (M N) : dot M N = ((ceta3 * M) * (ceta3 * N)).trace := by
    simp only [dot, tr, mul_assoc]
  rw [h, h, trace_mul_comm]

theorem dot_eta : dot A ceta3 = tr A := by
  rw [dot, mul_assoc, ceta3_mul_self, mul_one]

end

/-! ## Plane legs -/

namespace Leg

variable (l : Leg)

theorem mk : (l.k, l.b, l.A) = l := rfl

theorem ext {l m : Leg} (hk : l.k = m.k) (hb : l.b = m.b) (hA : l.A = m.A) : l = m :=
  Prod.ext hk (Prod.ext hb hA)

theorem lin_k : Lin k := Lin.fst

theorem lin_b : Lin b := Lin.fst.comp Lin.snd

theorem lin_A : Lin A := Lin.snd.comp Lin.snd

@[simp] theorem rev_k : l.rev.k = l.k := rfl
@[simp] theorem rev_b : l.rev.b = -l.b := rfl
@[simp] theorem rev_A : l.rev.A = -l.A := rfl

end Leg

section

variable {k : V 3} {A : CM 3}

theorem TT.smul (h : TT k A) (z : ℂ) : TT k (z • A) where
  symm := h.symm.smul _
  tf := by rw [tr_smul, h.tf, mul_zero]
  trans := by rw [smul_mulVec, h.trans, smul_zero]

theorem TT.neg_k (h : TT k A) : TT (-k) A where
  symm := h.symm
  tf := h.tf
  trans := by rw [lin_vec.map_neg, mulVec_neg, mulVec_neg, h.trans, neg_zero]

end

section

variable (a : V 4) (o e : Bool)

/- We only need a little spin algebra here; see also the projection
calculus for more comprehensive results. -/

private theorem tang_polar :
    vec (tang a) = polar (Spin.asSpin a) (Spin.asSpin (mirror true a)) := by
  apply ext3
  all_goals
    simp only [vec, tang, polar, reCol, imCol, mirror_true, Spin.flip, Spin.asSpin,
      Pi.add_apply, arr3_0, arr3_1, arr3_2, arr2_0, arr2_1, arr4_0, arr4_1, arr4_2,
      arr4_3]
  all_goals apply Complex.ext
  all_goals
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im]
    rarith

theorem tt_zsq : TT (tang a) (zsq a) where
  symm := transpose_vecMulVec ..
  tf := by rw [zsq, tr_outer, zz, cmink_polar]; simp
  trans := by
    have h : zz a ⬝ᵥ (ceta3 *ᵥ vec (tang a)) = 0 := by
      rw [← cmink, tang_polar, zz, cmink_polar]
      simp
    rw [zsq, vecMulVec_mulVec, h, MulOpposite.op_zero, zero_smul]

theorem plane_k : (plane o e a).k = negate o (tang a) := rfl

theorem plane_b : (plane o e a).b = (negate o (rad a) : ℝ) := rfl

theorem plane_A :
    (plane o e a).A = ((plane o e a).b ^ 3)⁻¹ • zsq (mirror (e ^^ o) a) := rfl

end

section

@[simp] theorem negate_false {E : Type*} [Neg E] (x : E) : negate false x = x := rfl

@[simp] theorem negate_true {E : Type*} [Neg E] (x : E) : negate true x = -x := rfl

theorem lin_negate (o : Bool) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lin (negate o : E → E) := by
  cases o
  · exact .id
  · exact .of_linear (-LinearMap.id)

theorem negate_neg {E : Type*} [Neg E] (o : Bool) (x : E) :
    negate o (-x) = -(negate o x) := by cases o <;> rfl

@[simp] theorem negate_ne_zero {E : Type*} [AddGroup E] (o : Bool) (x : E) :
    negate o x ≠ 0 ↔ x ≠ 0 := by cases o <;> simp

private theorem neg_sq_mink (k : V 3) : minkSq (-k) = minkSq k := by
  rw [minkSq, minkSq, (bil_mink.left _).map_neg, (bil_mink.right _).map_neg, neg_neg]

theorem goodLeg_plane (o e : Bool) (a : V 4) : GoodLeg (plane o e a) where
  tt := by
    rw [plane_A, plane_k]
    apply TT.smul
    have h := tt_zsq (mirror (e ^^ o) a)
    rw [tang_mirror] at h
    cases o
    · exact h
    · exact h.neg_k
  null := by
    rw [plane_k, plane_b]
    cases o <;> simp [neg_sq_mink, minkSq_tang]

theorem plane_rev (o e : Bool) (a : V 4) :
    plane o (!e) (mirror true a) = (plane o e a).rev := by
  have hb : (plane o (!e) (mirror true a)).b = -(plane o e a).b := by
    rw [plane_b, rad_mirror_true, negate_neg, plane_b, Complex.ofReal_neg]
  apply Leg.ext
  · rw [Leg.rev_k, plane_k, tang_mirror, plane_k]
  · exact hb
  · have he : ((!e ^^ o) ^^ true) = (e ^^ o) := by cases e <;> cases o <;> rfl
    rw [Leg.rev_A, plane_A, plane_A, hb, ← mirror_xor, he]
    rw [Odd.neg_pow (by decide : Odd 3), inv_neg, neg_smul]

theorem wave_symm {l : Leg} (h : GoodLeg l) (X : V 4) : (wave l X).IsSymm :=
  (embed_symm h.tt.symm).smul _

end

theorem compatible_plane {a b : V 4} (h : Transverse a b) (o p e f : Bool) :
    Compatible (plane o e a) (plane p f b) where
  radial := by
    rw [plane_b, plane_b, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    intro he
    apply h.rad_ne
    have habs (t : Bool) (x : ℝ) : |negate t x| = |x| := by cases t <;> simp
    rw [← habs o, ← habs p (rad b), eq_neg_of_add_eq_zero_left he, abs_neg]
  mass := by
    rw [plane_b, plane_b, plane_k, plane_k, ← Complex.ofReal_add,
      ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    have hp : Complex.normSq (bracket a b) ≠ 0 := by simpa using h.plain
    cases o <;> cases p <;> simp only [negate_false, negate_true]
    · rwa [minkSq_tang_add, neg_ne_zero]
    · rwa [← sub_eq_add_neg, ← sub_eq_add_neg, minkSq_tang_sub]
    · rw [← sub_neg_eq_add (-tang a), ← neg_sub', neg_sq_mink]
      rwa [← sub_neg_eq_add (-rad a), ← neg_sub', neg_sq, minkSq_tang_sub]
    · rwa [← neg_add, ← neg_add, neg_sq_mink, neg_sq, minkSq_tang_add, neg_ne_zero]

/-! ## Regularity -/

section
open SmoothBranching.Extensions

variable {n : ℕ∞ω}

private theorem smooth_spin : ContDiff ℝ n Spin.asSpin := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  all_goals
    simp only [Spin.asSpin, Complex.mk_eq_add_mul_I]
    exact (lin_cast.contDiff.comp (contDiff_apply ℝ ℝ _)).add
      ((lin_cast.contDiff.comp (contDiff_apply ℝ ℝ _)).mul contDiff_const)

theorem smooth_zsq : ContDiff ℝ n zsq := by
  have hz : ContDiff ℝ n zz := bil_polar.diag.contDiff.comp smooth_spin
  exact bil_outer.diag.contDiff.comp hz

theorem smooth_mode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : E → V 3} {b : E → ℂ} {p : E → V 4}
    (hk : ContDiff ℝ n k) (hb : ContDiff ℝ n b) (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (fun x ↦ mode (k x) (b x) (p x)) :=
  ((contDiff_const.mul (lin_cast.contDiff.comp (hk.dotProduct (lin_y.contDiff.comp hp)))).add
    (hb.mul (lin_s.contDiff.comp hp))).cexp

theorem smooth_wave : ContDiff ℝ n (uncurry wave) := by
  have hk : ContDiff ℝ n (fun p : Leg × V 4 ↦ p.1.k) := Leg.lin_k.contDiff.comp contDiff_fst
  have hb : ContDiff ℝ n (fun p : Leg × V 4 ↦ p.1.b) := Leg.lin_b.contDiff.comp contDiff_fst
  exact ((smooth_mode hk hb contDiff_snd).mul (contDiff_const.sub
    (hb.mul (lin_s.contDiff.comp contDiff_snd)))).smul
    (lin_embed.contDiff.comp (Leg.lin_A.contDiff.comp contDiff_fst))

-- Helper also keeps conversions involving lambdas vs partial applications
-- of complex concrete functions cheap.

theorem smooth_uncurry_comp {E F G X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : E → F → G} {e : X → E} {g : X → F}
    (hf : ContDiff ℝ n (uncurry f)) (he : ContDiff ℝ n e) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ f (e x) (g x)) :=
  hf.comp₂ he hg

theorem smooth_uncurry_comp_at {E F G X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : E → F → G} {e : X → E} {g : X → F} {x : X}
    (hf : ContDiffAt ℝ n (uncurry f) (e x, g x))
    (he : ContDiffAt ℝ n e x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun t ↦ f (e t) (g t)) x :=
  hf.comp₂ he hg

theorem smooth_wave_right (l : Leg) : ContDiff ℝ n (wave l) :=
  smooth_uncurry_comp smooth_wave contDiff_const contDiff_id

theorem smooth_channel_right (c : Coupling) (l m : Leg) :
    ContDiff ℝ n (channel c l m) :=
  (smooth_mode contDiff_const contDiff_const contDiff_id).smul
    (lin_embed.contDiff.comp
      (((contDiff_const.sub (contDiff_const.mul lin_s.contDiff)).smul contDiff_const).add
        ((lin_s.contDiff.pow 2).smul contDiff_const)))

end
end Plane

/-! ## Fractional calculus

Closure properties for the analytic-fraction representation used to
continue identities from the canonical test. The domain need not be
connected: the representing functions are analytic on the whole ambient
space.
-/

namespace Fractional

variable {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Set E} {f : E → F} {g : E → G}

theorem of_smooth (hf : ContDiff ℝ ω f) : Fractional s f :=
  ⟨f, fun _ ↦ 1, hf, contDiff_const, fun _ _ ↦ ⟨one_ne_zero, one_smul ..⟩⟩

theorem const (y : F) : Fractional s (fun _ ↦ y) := of_smooth contDiff_const

protected theorem id : Fractional s (fun x ↦ x) := of_smooth contDiff_id

theorem mono (hf : Fractional s f) {t} (h : t ⊆ s) : Fractional t f :=
  let ⟨p, q, hp, hq, he⟩ := hf
  ⟨p, q, hp, hq, fun x hx ↦ he x (h hx)⟩

theorem comp (hf : Fractional s f) {φ : G → E} (hφ : ContDiff ℝ ω φ) {t : Set G}
    (h : Set.MapsTo φ t s) : Fractional t (fun x ↦ f (φ x)) :=
  let ⟨p, q, hp, hq, he⟩ := hf
  ⟨p ∘ φ, q ∘ φ, hp.comp hφ, hq.comp hφ, fun x hx ↦ he (φ x) (h hx)⟩

theorem congr (hf : Fractional s f) {k : E → F} (h : Set.EqOn f k s) : Fractional s k :=
  let ⟨p, q, hp, hq, he⟩ := hf
  ⟨p, q, hp, hq, fun x hx ↦ by rw [← h hx]; exact he x hx⟩

theorem contDiffAt (hf : Fractional s f) {x : E} (hx : s ∈ 𝓝 x) :
    ContDiffAt ℝ ω f x := by
  obtain ⟨p, q, hp, hq, he⟩ := hf
  apply ((hq.contDiffAt.inv (he x (mem_of_mem_nhds hx)).1).smul
    hp.contDiffAt).congr_of_eventuallyEq
  filter_upwards [hx] with y hy
  change f y = (q y)⁻¹ • p y
  rw [← (he y hy).2, inv_smul_smul₀ (he y hy).1]

theorem prod (hf : Fractional s f) (hg : Fractional s g) :
    Fractional s (fun x ↦ (f x, g x)) := by
  obtain ⟨p, q, hp, hq, he⟩ := hf
  obtain ⟨u, v, hu, hv, he'⟩ := hg
  refine ⟨(fun x ↦ (v x • p x, q x • u x)), (fun x ↦ q x * v x),
    (hv.smul hp).prodMk (hq.smul hu), hq.mul hv, fun x hx ↦
    ⟨mul_ne_zero (he x hx).1 (he' x hx).1, Prod.ext ?_ ?_⟩⟩
  · change (_ * _) • f x = _
    rw [mul_comm, mul_smul, (he x hx).2]
  · change (_ * _) • g x = _
    rw [mul_smul, (he' x hx).2]

theorem post (hf : Fractional s f) (L : F →L[ℝ] G) :
    Fractional s (fun x ↦ L (f x)) := by
  obtain ⟨p, q, hp, hq, he⟩ := hf
  refine ⟨(fun x ↦ L (p x)), q, L.contDiff.comp hp, hq,
    fun x hx ↦ ⟨(he x hx).1, ?_⟩⟩
  rw [← map_smul, (he x hx).2]

theorem bounded {B : F × G → H} (hf : Fractional s f) (hg : Fractional s g)
    (hB : IsBoundedBilinearMap ℝ B) :
    Fractional s (fun x ↦ B (f x, g x)) := by
  obtain ⟨p, q, hp, hq, he⟩ := hf
  obtain ⟨u, v, hu, hv, he'⟩ := hg
  refine ⟨(fun x ↦ B (p x, u x)), (fun x ↦ q x * v x),
    hB.contDiff.comp₂ hp hu, hq.mul hv, fun x hx ↦
    ⟨mul_ne_zero (he x hx).1 (he' x hx).1, ?_⟩⟩
  rw [mul_smul, ← hB.smul_right, ← hB.smul_left, (he x hx).2, (he' x hx).2]

theorem lin [FiniteDimensional ℝ F] (hf : Fractional s f) {L : F → G} (hL : Lin L) :
    Fractional s (fun x ↦ L (f x)) :=
  hf.post hL.clm

theorem bil [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {B : F → G → H}
    (hf : Fractional s f) (hg : Fractional s g) (hB : Bil B) :
    Fractional s (fun x ↦ B (f x) (g x)) :=
  hf.bounded hg hB.bounded

theorem clm_apply {L : E → F →L[ℝ] G}
    (hL : Fractional s L) (hf : Fractional s f) :
    Fractional s (fun x ↦ L x (f x)) :=
  hL.bounded hf isBoundedBilinearMap_apply

theorem fst {k : E → F × G} (hk : Fractional s k) :
    Fractional s (fun x ↦ (k x).1) :=
  hk.post (.fst ℝ F G)

theorem snd {k : E → F × G} (hk : Fractional s k) :
    Fractional s (fun x ↦ (k x).2) :=
  hk.post (.snd ℝ F G)

theorem add {k : E → F} (hf : Fractional s f) (hk : Fractional s k) :
    Fractional s (fun x ↦ f x + k x) :=
  (hf.prod hk).post (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem neg (hf : Fractional s f) :
    Fractional s (fun x ↦ -(f x)) :=
  hf.post (-ContinuousLinearMap.id ℝ F)

theorem sub {k : E → F} (hf : Fractional s f) (hk : Fractional s k) :
    Fractional s (fun x ↦ f x - k x) := by
  simpa only [sub_eq_add_neg] using hf.add hk.neg

section

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {u v : E → R}

theorem smul [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    (hu : Fractional s u) (hf : Fractional s f) :
    Fractional s (fun x ↦ u x • f x) :=
  hu.bounded hf isBoundedBilinearMap_smul

theorem mul (hu : Fractional s u) (hv : Fractional s v) :
    Fractional s (fun x ↦ u x * v x) :=
  hu.bounded hv isBoundedBilinearMap_mul

theorem pow (hu : Fractional s u) (n : ℕ) :
    Fractional s (fun x ↦ u x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (s := s) (1 : R))
  | succ n ih => simpa only [pow_succ] using ih.mul hu

end

theorem sum {ι : Type*} (t : Finset ι) {a : ι → E → F}
    (ha : ∀ i, Fractional s (a i)) :
    Fractional s (fun x ↦ ∑ i ∈ t, a i x) := by
  classical
  induction t using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (const (s := s) (0 : F))
  | @insert i t hi ih => simpa only [Finset.sum_insert hi] using (ha i).add ih

theorem pi {ι : Type*} [Fintype ι] {a : E → ι → F} :
    Fractional s a ↔ ∀ i, Fractional s (fun x ↦ a x i) := by
  classical
  constructor
  · exact fun h i ↦ h.post (.proj i)
  · intro h
    suffices H : Fractional s (fun x ↦ ∑ i, Pi.single i (a x i) : E → ι → F) from
      H.congr (fun x _ ↦ Finset.univ_sum_single (a x))
    exact sum _ (fun i ↦ (h i).post (.single ℝ (fun _ ↦ F) i))

theorem matrix {ι κ : Type*} [Fintype ι] [Fintype κ] {a : E → Matrix ι κ F} :
    Fractional s a ↔ ∀ i j, Fractional s (fun x ↦ a x i j) :=
  (pi (a := fun x i j ↦ a x i j)).trans (forall_congr' fun _ ↦ pi)

section

variable {u v : E → ℝ} {z w : E → ℂ}

theorem inv (hu : Fractional s u) (h : ∀ x ∈ s, u x ≠ 0) :
    Fractional s (fun x ↦ (u x)⁻¹) := by
  obtain ⟨p, q, hp, hq, he⟩ := hu
  refine ⟨q, p, hq, hp, fun x hx ↦ ?_⟩
  rw [← (he x hx).2, smul_eq_mul, smul_eq_mul]
  exact ⟨mul_ne_zero (he x hx).1 (h x hx), mul_inv_cancel_right₀ (h x hx) _⟩

theorem div (hu : Fractional s u) (hv : Fractional s v) (h : ∀ x ∈ s, v x ≠ 0) :
    Fractional s (fun x ↦ u x / v x) := by
  simpa only [div_eq_mul_inv] using hu.mul (hv.inv h)

theorem ofReal (hu : Fractional s u) : Fractional s (fun x ↦ (u x : ℂ)) :=
  hu.post Complex.ofRealCLM

theorem re (hz : Fractional s z) : Fractional s (fun x ↦ (z x).re) :=
  hz.post Complex.reCLM

theorem im (hz : Fractional s z) : Fractional s (fun x ↦ (z x).im) :=
  hz.post Complex.imCLM

theorem «conj» (hz : Fractional s z) : Fractional s (fun x ↦ conj (z x)) :=
  hz.post Complex.conjCLE.toContinuousLinearMap

theorem normSq (hz : Fractional s z) : Fractional s (fun x ↦ Complex.normSq (z x)) :=
  (hz.re.mul hz.re).add (hz.im.mul hz.im)

theorem cinv (hz : Fractional s z) (h : ∀ x ∈ s, z x ≠ 0) :
    Fractional s (fun x ↦ (z x)⁻¹) := by
  simp only [Complex.inv_def]
  exact hz.conj.mul ((hz.normSq.inv (fun x hx ↦ by simpa using h x hx)).ofReal)

theorem cdiv (hz : Fractional s z) (hw : Fractional s w) (h : ∀ x ∈ s, w x ≠ 0) :
    Fractional s (fun x ↦ z x / w x) := by
  simpa only [div_eq_mul_inv] using hz.mul (hw.cinv h)

end

protected theorem fderiv (hf : Fractional s f) (hs : IsOpen s) :
    Fractional s (_root_.fderiv ℝ f) := by
  obtain ⟨p, q, hp, hq, he⟩ := show Fractional s f from hf
  have h₁ : Fractional s (_root_.fderiv ℝ p) := of_smooth (hp.fderiv_right le_top)
  have h₂ : Fractional s (_root_.fderiv ℝ q) := of_smooth (hq.fderiv_right le_top)
  have h₃ : Fractional s (fun x ↦ (_root_.fderiv ℝ q x).smulRight (f x)) :=
    h₂.bounded hf (ContinuousLinearMap.smulRightL ℝ E F).isBoundedBilinearMap
  have h₄ := (of_smooth hq).inv (s := s) (fun x hx ↦ (he x hx).1)
  apply (h₄.smul (h₁.sub h₃)).congr
  intro x hx
  have e : q • f =ᶠ[𝓝 x] p :=
    (hs.eventually_mem hx).mono (fun y hy ↦ (he y hy).2)
  dsimp only
  rw [← e.fderiv_eq, fderiv_smul ((hq.differentiable (by simp)) x)
      ((hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)),
    add_sub_cancel_right, inv_smul_smul₀ (he x hx).1]

theorem vanish (hf : Fractional s f) {x : E} (hx : s ∈ 𝓝 x)
    (h : f =ᶠ[𝓝 x] 0) : Set.EqOn f 0 s := by
  obtain ⟨p, q, hp, hq, he⟩ := hf
  have hv : p =ᶠ[𝓝 x] 0 := by
    filter_upwards [hx, h] with y hy hy'
    rw [← (he y hy).2, hy', Pi.zero_apply, smul_zero]
  have hz := hp.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ x) hv
  intro y hy
  have hv' := (he y hy).2.trans (hz (Set.mem_univ y))
  exact (smul_eq_zero.mp hv').resolve_left (he y hy).1

end Fractional

namespace Plane

theorem fractional_plane (o e : Bool) :
    Fractional {a | rad a ≠ 0} (plane o e) := by
  let b (a) := ((plane o e a).b)
  have h : Fractional {a | rad a ≠ 0} b :=
    .ofReal (.of_smooth ((lin_negate o).contDiff.comp qua_rad.contDiff))
  have hn (a) (ha : rad a ≠ 0) : (b a) ^ 3 ≠ 0 := pow_ne_zero _ (by
    unfold b; rwa [plane_b, Complex.ofReal_ne_zero, negate_ne_zero])
  exact (.prod (.of_smooth ((lin_negate o).contDiff.comp qua_tang.contDiff))
    (h.prod (((h.pow _).cinv hn).smul
      (.of_smooth (smooth_zsq.comp (lin_mirror _).contDiff)))))

theorem smooth_plane {n : ℕ∞ω} (o e : Bool) {a : V 4} (h : rad a ≠ 0) :
    ContDiffAt ℝ n (plane o e) a :=
  ((fractional_plane o e).contDiffAt
    (qua_rad.continuous.continuousAt.eventually_ne h)).of_le le_top

theorem smooth_coeff [AlgAPI] {n : ℕ∞ω} (j : ℕ) (e : Branch) {a : Quad} (h : Good a) :
    ContDiffAt ℝ n (coeff j e) a :=
  ((AlgAPI.fractional j e).contDiffAt
    (AlgAPI.isOpen.mem_nhds (AlgAPI.good_sub h))).of_le le_top

/-- The two-leg analogue of `Good`: common regular set before or after flips. -/
structure Clear (a : Pr) : Prop where
  fst : rad a.1 ≠ 0
  snd : rad a.2 ≠ 0
  transverse : Transverse a.1 a.2

theorem Clear.flips {a} (h : Clear a) (e : Signs) : Clear (flips e a) where
  fst := by
    change rad (mirror _ _) ≠ 0
    rw [← abs_ne_zero, abs_rad_mirror, abs_ne_zero]; exact h.fst
  snd := by
    change rad (mirror _ _) ≠ 0
    rw [← abs_ne_zero, abs_rad_mirror, abs_ne_zero]; exact h.snd
  transverse := h.transverse.mirror _ _

section

variable [AlgAPI]

theorem smooth_solve_plane (o p : Bool) (e : Signs) {a} (h : Clear a) :
    ContDiffAt ℝ ∞ (fun z ↦ solve (plane o e.1 z.1) (plane p e.2 z.2)) a :=
  smooth_uncurry_comp_at
    (AlgAPI.solve_smooth (compatible_plane h.transverse o p e.1 e.2))
    ((smooth_plane _ _ h.fst).comp a contDiff_fst.contDiffAt)
    ((smooth_plane _ _ h.snd).comp a contDiff_snd.contDiffAt)

theorem smooth_vertex (o p : Bool) {a} (h : Clear a) :
    ContDiffAt ℝ ∞ (vertex o p) a :=
  ContDiffAt.sum (s := Finset.univ) (fun e _ ↦ ((smooth_solve_plane o p e (h.flips e)).comp a
    (lin_flips e).contDiff.contDiffAt).fst)

theorem vertex_symm (o p : Bool) (a : Pr) : (vertex o p a).IsSymm := by
  rw [Matrix.IsSymm, vertex, wallMatrix, transpose_sum]
  exact Finset.sum_congr rfl fun e _ ↦
    (AlgAPI.solve_symm (goodLeg_plane ..) (goodLeg_plane ..)).1.eq

end

/-! ## Canonical kinematics -/

namespace Can

def axisCol (u v : ℝ) : V 4 := u • m + v • n

theorem axisCol_eq (u v) : axisCol u v = arr4 (u + v) 0 0 (u - v) := by
  funext i; fin_cases i <;> simp [axisCol, m, n, sub_eq_add_neg]

theorem tang_axisCol (u v) : tang (axisCol u v) = arr3 (-u ^ 2 - v ^ 2) (2 * u * v) 0 := by
  apply ext3
  all_goals
    simp only [axisCol_eq, tang, polar, reCol, imCol, Pi.add_apply, arr2_0, arr2_1,
      arr3_0, arr3_1, arr3_2, arr4_0, arr4_1, arr4_2, arr4_3]
    rarith

theorem rad_axisCol (u v) : rad (axisCol u v) = u ^ 2 - v ^ 2 := by
  simp only [axisCol_eq, rad, wedge, reCol, imCol, arr2_0, arr2_1,
    arr4_0, arr4_1, arr4_2, arr4_3]
  rarith

theorem via_axisCol (t B) : canonical t B =
    ((axisCol (Real.sqrt (aSq t B)) 0, axisCol 0 (Real.sqrt (bSq t B))),
      axisCol 1 (2 * t), axisCol (-t) 2) := by
  simp only [axisCol, zero_smul, one_smul, add_zero, zero_add]
  rfl

end Can

theorem canR_pos (t : ℝ) : 0 < canR t := by unfold canR; positivity

namespace Can

variable (t : ℝ) {k : ℕ∞ω}

theorem aSq_pos : 0 < aSq t 0 := by simpa [aSq] using canR_pos t

theorem bSq_pos : 0 < bSq t 0 := by simpa [bSq] using canR_pos t

theorem smooth_aSq : ContDiff ℝ k (aSq t) :=
  contDiff_const.add (contDiff_id.div_const _)

theorem smooth_bSq : ContDiff ℝ k (bSq t) :=
  contDiff_const.sub (contDiff_id.div_const _)

theorem near_pos : ∀ᶠ B in 𝓝 (0 : ℝ), 0 < aSq t B ∧ 0 < bSq t B :=
  ((smooth_aSq (k := ∞) t).continuous.continuousAt.eventually
    (lt_mem_nhds (aSq_pos t))).and
    ((smooth_bSq (k := ∞) t).continuous.continuousAt.eventually
      (lt_mem_nhds (bSq_pos t)))

end Can

theorem smooth_canonical {k : ℕ∞ω} (t : ℝ) : ContDiffAt ℝ k (canonical t) 0 :=
  ((((Can.smooth_aSq t).contDiffAt.sqrt (Can.aSq_pos t).ne').smul contDiffAt_const).prodMk
    (((Can.smooth_bSq t).contDiffAt.sqrt (Can.bSq_pos t).ne').smul contDiffAt_const)).prodMk
    contDiffAt_const

theorem fault_canonical (t : ℝ) :
    ∀ᶠ B in 𝓝 (0 : ℝ), fault (canonical t B) = (0, B) := by
  filter_upwards [Can.near_pos t] with B h
  rw [Can.via_axisCol]
  simp only [fault, balance, total, radial, depth, Can.tang_axisCol, Can.rad_axisCol,
    Real.sq_sqrt h.1.le, Real.sq_sqrt h.2.le]
  unfold Can.aSq Can.bSq canR
  apply Prod.ext
  · apply ext3 <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, arr3_0, arr3_1, arr3_2] <;> rarith
  · dsimp only; rarith

end Plane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
