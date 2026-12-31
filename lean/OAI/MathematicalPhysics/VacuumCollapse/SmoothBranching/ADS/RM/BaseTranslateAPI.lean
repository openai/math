module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation

/-!
# Spectral translations on the sphere

Part of the ADS cylinder calculus. Spatial operators for pullback along
left and right multiplication in the unit quaternion group. Also their
infinitesimal generators; exponentiating along one-parameter groups.

Conventions:

* `leftShift x` for pullback by **left** multiplication: f(q) ↦ f(xq).
* `rightShift x` for pullback by **right** multiplication: f(q) ↦ f(qx).
* The generator for `leftShift` is the usual frame `sframeOp` (right invariant).
* The generator for `rightShift` is called `rightGen` (left invariant).
* Combinations with coefficients v called `leftVel v` / `rightVel v`.

Operate on spatial coefficients; lift to the cylinder via `fiberOp` if desired.
[TranslateAPI] for lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro MeasureTheory S3
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

/-! ## Definitions -/

section
variable {I : Type}

/-- Spectral pullback by left multiplication. -/
def leftShift (x : S3) : SOp I I :=
  ⟨fun q p => spaceWaves.cf₀ (fun y => psi p.1 (x * y)) q.1 * unit p.2 q.2⟩

theorem leftShift_get (x : S3) (q p : Freq × I) :
    (leftShift x).get q p =
      spaceWaves.cf₀ (fun y => psi p.1 (x * y)) q.1 * unit p.2 q.2 := rfl

attribute [irreducible] leftShift

/-- Spectral pullback by right multiplication. -/
def rightShift (x : S3) : SOp I I :=
  ⟨fun q p => spaceWaves.cf₀ (fun y => psi p.1 (y * x)) q.1 * unit p.2 q.2⟩

theorem rightShift_get (x : S3) (q p : Freq × I) :
    (rightShift x).get q p =
      spaceWaves.cf₀ (fun y => psi p.1 (y * x)) q.1 * unit p.2 q.2 := rfl

attribute [irreducible] rightShift

/-- Derivative along right multiplication: q ↦ q exp(t eᵢ). -/
def rightGen (i : Fin 3) : SOp I I :=
  -(smirrorOp ⊚ sframeOp i ⊚ smirrorOp)

theorem rightGen_def (i) :
    rightGen (I := I) i = -(smirrorOp ⊚ sframeOp i ⊚ smirrorOp) := rfl

attribute [irreducible] rightGen

/-- Generator for `leftShift` along `exp(t • v)`. -/
def leftVel (v : V 3) : SOp I I :=
  ∑ i, (v i : ℂ) • sframeOp i

theorem leftVel_def (v : V 3) :
    leftVel (I := I) v = ∑ i, (v i : ℂ) • sframeOp i := rfl

attribute [irreducible] leftVel

/-- Generator for `rightShift` along `exp(t • v)`. -/
def rightVel (v : V 3) : SOp I I :=
  ∑ i, (v i : ℂ) • rightGen i

theorem rightVel_def (v : V 3) :
    rightVel (I := I) v = ∑ i, (v i : ℂ) • rightGen i := rfl

attribute [irreducible] rightVel

end

/-! ## Algebra -/

class Translate.ShiftLemmas : Prop where
  leftShift_support {I : Type} (x) {p q : Freq × I} (h : (leftShift x).get q p ≠ 0) :
      sShell q = sShell p
  rowFin_leftShift {I : Type} (x) : (leftShift (I := I) x).RowFin
  colFin_leftShift {I : Type} (x) : (leftShift (I := I) x).ColFin
  dag_leftShift {I : Type} (x) : (leftShift (I := I) x)† = leftShift x⁻¹
  sbarMat_leftShift {I : Type} (x) : sbarMat (leftShift (I := I) x) = leftShift x

  leftShift_one {I : Type} : leftShift (I := I) 1 = 1
  leftShift_neg_one {I : Type} : leftShift (I := I) (-1) = soppositeOp
  leftShift_mul {I : Type} (x y) :
      leftShift (I := I) (x * y) = leftShift y ⊚ leftShift x
  mbd_leftShift {I : Type} {w} (hw : SRadial (I := I) w) (x) : MBd w w (leftShift x) 1
  mbd_leftShift_spat {I : Type} (s x) : MBd (spat s) (spat s) (leftShift (I := I) x) 1
  mbd_leftShift_one {I : Type} (x) : MBd 1 1 (leftShift (I := I) x) 1

  smirrorOp_leftShift {I : Type} (x) :
      smirrorOp ⊚ leftShift (I := I) x = rightShift x⁻¹ ⊚ smirrorOp
  leftShift_mmul {I : Type} {J : Type} (x) (F : Freq → Matrix J I ℂ)
    (h : ∀ l m, deg l = deg m → F l = F m) :
      leftShift x ⊚ MatOp.mmul F = MatOp.mmul F ⊚ leftShift x

  rightShift_support {I : Type} (x) {p q : Freq × I} (h : (rightShift x).get q p ≠ 0) :
      sShell q = sShell p
  rowFin_rightShift {I : Type} (x) : (rightShift (I := I) x).RowFin
  colFin_rightShift {I : Type} (x) : (rightShift (I := I) x).ColFin
  dag_rightShift {I : Type} (x) : (rightShift (I := I) x)† = rightShift x⁻¹
  sbarMat_rightShift {I : Type} (x) : sbarMat (rightShift (I := I) x) = rightShift x

  rightShift_one {I : Type} : rightShift (I := I) 1 = 1
  rightShift_neg_one {I : Type} : rightShift (I := I) (-1) = soppositeOp
  rightShift_mul {I : Type} (x y) :
      rightShift (I := I) (x * y) = rightShift x ⊚ rightShift y
  mbd_rightShift {I : Type} {w} (hw : SRadial (I := I) w) (x) : MBd w w (rightShift x) 1
  mbd_rightShift_spat {I : Type} (s x) : MBd (spat s) (spat s) (rightShift (I := I) x) 1
  mbd_rightShift_one {I : Type} (x) : MBd 1 1 (rightShift (I := I) x) 1

  smirrorOp_rightShift {I : Type} (x) :
      smirrorOp ⊚ rightShift (I := I) x = leftShift x⁻¹ ⊚ smirrorOp
  rightShift_mmul {I : Type} {J : Type} (x) (F : Freq → Matrix J I ℂ)
    (h : ∀ l m, deg l = deg m → F l = F m) :
      rightShift x ⊚ MatOp.mmul F = MatOp.mmul F ⊚ rightShift x

  leftShift_rightShift {I : Type} (x y) :
      leftShift (I := I) x ⊚ rightShift y = rightShift y ⊚ leftShift x

export Translate.ShiftLemmas (leftShift_support rowFin_leftShift colFin_leftShift dag_leftShift
  sbarMat_leftShift leftShift_one leftShift_neg_one leftShift_mul mbd_leftShift mbd_leftShift_spat
  mbd_leftShift_one smirrorOp_leftShift leftShift_mmul rightShift_support rowFin_rightShift
  colFin_rightShift dag_rightShift sbarMat_rightShift rightShift_one rightShift_neg_one
  rightShift_mul mbd_rightShift mbd_rightShift_spat mbd_rightShift_one smirrorOp_rightShift
  rightShift_mmul leftShift_rightShift)

class Translate.GenLemmas : Prop where
  rightGen_support {I : Type} (i) {p q : Freq × I} (h : (rightGen i).get q p ≠ 0) :
      sShell q = sShell p
  rowFin_rightGen {I : Type} (i) : (rightGen (I := I) i).RowFin
  colFin_rightGen {I : Type} (i) : (rightGen (I := I) i).ColFin
  dag_rightGen {I : Type} (i) : (rightGen (I := I) i)† = -rightGen i
  sbarMat_rightGen {I : Type} (i) : sbarMat (rightGen (I := I) i) = rightGen i

  rightGen_lap {I : Type} :
      1 - (∑ i, rightGen (I := I) i ⊚ rightGen i) = MatOp.weight (spat 2)
  energy_rightGen {I : Type} {w} (hw : SRadial (I := I) w) :
      Energy (w * spat 1) w rightGen
  mbd_rightGen {I : Type} (i s) : MBd (spat (s+1)) (spat s) (rightGen (I := I) i) 1

  comm_rightGen {I : Type} (i j) :
      rightGen (I := I) i ⊚ rightGen j - rightGen j ⊚ rightGen i =
        ∑ k, ((2 * eps3 i j k : ℝ) : ℂ) • rightGen k
  sframeOp_rightGen {I : Type} (i j) :
      sframeOp (I := I) i ⊚ rightGen j = rightGen j ⊚ sframeOp i
  rightGen_mmul {I : Type} {J : Type} (i) (F : Freq → Matrix J I ℂ)
    (h : ∀ l m, deg l = deg m → F l = F m) :
      rightGen i ⊚ MatOp.mmul F = MatOp.mmul F ⊚ rightGen i

  sframeOp_rightShift {I : Type} (i x) :
      sframeOp (I := I) i ⊚ rightShift x = rightShift x ⊚ sframeOp i
  sframeOp_leftShift {I : Type} (i x) :
      sframeOp (I := I) i ⊚ leftShift x =
        ∑ j, (rotate x j i : ℂ) • (leftShift x ⊚ sframeOp j)

  rightGen_leftShift {I : Type} (i x) :
      rightGen (I := I) i ⊚ leftShift x = leftShift x ⊚ rightGen i
  rightGen_rightShift {I : Type} (i x) :
      rightGen (I := I) i ⊚ rightShift x =
        ∑ j, (rotate x⁻¹ j i : ℂ) • (rightShift x ⊚ rightGen j)

  rightGen_eq {I : Type} (i) :
      rightGen (I := I) i =
        ∑ j, sscalarOp (fun x => rotate x j i) ⊚ sframeOp j
  sframeOp_eq_rightGen {I : Type} (i) :
      sframeOp (I := I) i =
        ∑ j, sscalarOp (fun x => rotate x i j) ⊚ rightGen j

export Translate.GenLemmas (rightGen_support rowFin_rightGen colFin_rightGen dag_rightGen
  sbarMat_rightGen rightGen_lap energy_rightGen mbd_rightGen comm_rightGen sframeOp_rightGen
  rightGen_mmul sframeOp_rightShift sframeOp_leftShift rightGen_leftShift rightGen_rightShift
  rightGen_eq sframeOp_eq_rightGen)

/-! ## Physical space -/

class Translate.Physical : Prop where
  left_shift {I : Type} [Fintype I] {u : SField I} {f} (h : SRep u f) (x) :
      SRep (leftShift x u) (fun y => f (x * y))
  stoFn_leftShift {I : Type} [Fintype I] {u : SField I} (hu : Fits (spat 2) u) (x y) :
      stoFn (leftShift x u) y = stoFn u (x * y)

  leftShift_scoeff {I : Type} [Fintype I] {f : S3 → Arr I} (hf : MemLp f 2 area3) (x) :
      leftShift x (scoeff f) = scoeff (fun y => f (x * y))
  leftShift_smatrixOp {I : Type} [Fintype I] {J : Type} [Fintype J] {F : S3 → Matrix J I ℂ}
    (hF : MemLp F ⊤ area3) (x) :
      leftShift x ⊚ smatrixOp F = smatrixOp (fun y => F (x * y)) ⊚ leftShift x
  leftShift_sscalarOp {I : Type} [Fintype I] {f : S3 → ℂ} (hf : MemLp f ⊤ area3) (x) :
      leftShift (I := I) x ⊚ sscalarOp f =
        sscalarOp (fun y => f (x * y)) ⊚ leftShift x

  right_shift {I : Type} [Fintype I] {u : SField I} {f} (h : SRep u f) (x) :
      SRep (rightShift x u) (fun y => f (y * x))
  stoFn_rightShift {I : Type} [Fintype I] {u : SField I} (hu : Fits (spat 2) u) (x y) :
      stoFn (rightShift x u) y = stoFn u (y * x)

  rightShift_scoeff {I : Type} [Fintype I] {f : S3 → Arr I} (hf : MemLp f 2 area3) (x) :
      rightShift x (scoeff f) = scoeff (fun y => f (y * x))
  rightShift_smatrixOp {I : Type} [Fintype I] {J : Type} [Fintype J] {F : S3 → Matrix J I ℂ}
    (hF : MemLp F ⊤ area3) (x) :
      rightShift x ⊚ smatrixOp F = smatrixOp (fun y => F (y * x)) ⊚ rightShift x
  rightShift_sscalarOp {I : Type} [Fintype I] {f : S3 → ℂ} (hf : MemLp f ⊤ area3) (x) :
      rightShift (I := I) x ⊚ sscalarOp f =
        sscalarOp (fun y => f (y * x)) ⊚ rightShift x

  rightGen_scoeff {I : Type} [Fintype I] {f : S3 → Arr I} (hf : Cm S3 1 f) (i) :
      rightGen i (scoeff f) = scoeff (fun x => ∑ j, rotate x j i • Qderiv j f x)
  comm_rightGen_smatrixOp {I : Type} [Fintype I] {J : Type} [Fintype J] {F : S3 → Matrix J I ℂ}
    (hF : Cm S3 1 F) (i) :
      rightGen i ⊚ smatrixOp F - smatrixOp F ⊚ rightGen i =
        smatrixOp (fun x => ∑ j, rotate x j i • Qderiv j F x)
  comm_rightGen_sscalarOp {I : Type} [Fintype I] {f : S3 → ℂ} (hf : Cm S3 1 f) (i) :
      rightGen (I := I) i ⊚ sscalarOp f - sscalarOp f ⊚ rightGen i =
        sscalarOp (fun x => ∑ j, rotate x j i • Qderiv j f x)

namespace SRep
export Translate.Physical (left_shift right_shift)
end SRep

export Translate.Physical (stoFn_leftShift leftShift_scoeff leftShift_smatrixOp leftShift_sscalarOp
  stoFn_rightShift rightShift_scoeff rightShift_smatrixOp rightShift_sscalarOp rightGen_scoeff
  comm_rightGen_smatrixOp comm_rightGen_sscalarOp)

/-! ## Velocity -/

class Translate.Velocity : Prop where
  leftVel_support {I : Type} (v) {p q : Freq × I} (h : (leftVel v).get q p ≠ 0) :
      sShell q = sShell p
  rowFin_leftVel {I : Type} (v) : (leftVel (I := I) v).RowFin
  colFin_leftVel {I : Type} (v) : (leftVel (I := I) v).ColFin
  dag_leftVel {I : Type} (v) : (leftVel (I := I) v)† = -leftVel v
  sbarMat_leftVel {I : Type} (v) : sbarMat (leftVel (I := I) v) = leftVel v
  leftVel_single {I : Type} (i) : leftVel (I := I) (Pi.single i 1) = sframeOp i
  mbd_leftVel {I : Type} {w} (hw : SRadial (I := I) w) (v) :
      MBd (w * spat 1) w (leftVel v) (3 * ‖v‖)

  leftVel_leftShift {I : Type} (v x) :
      leftVel (I := I) v ⊚ leftShift x =
        leftShift x ⊚ leftVel (rotate x *ᵥ v)
  leftVel_rightShift {I : Type} (v x) :
      leftVel (I := I) v ⊚ rightShift x = rightShift x ⊚ leftVel v
  leftVel_flow {I : Type} (v) (t : ℝ) :
      leftVel (I := I) v ⊚ leftShift (exp (t • v)) =
        leftShift (exp (t • v)) ⊚ leftVel v

  rightVel_support {I : Type} (v) {p q : Freq × I} (h : (rightVel v).get q p ≠ 0) :
      sShell q = sShell p
  rowFin_rightVel {I : Type} (v) : (rightVel (I := I) v).RowFin
  colFin_rightVel {I : Type} (v) : (rightVel (I := I) v).ColFin
  dag_rightVel {I : Type} (v) : (rightVel (I := I) v)† = -rightVel v
  sbarMat_rightVel {I : Type} (v) : sbarMat (rightVel (I := I) v) = rightVel v
  rightVel_single {I : Type} (i) : rightVel (I := I) (Pi.single i 1) = rightGen i
  mbd_rightVel {I : Type} {w} (hw : SRadial (I := I) w) (v) :
      MBd (w * spat 1) w (rightVel v) (3 * ‖v‖)

  rightVel_rightShift {I : Type} (v x) :
      rightVel (I := I) v ⊚ rightShift x =
        rightShift x ⊚ rightVel (rotate x⁻¹ *ᵥ v)
  rightVel_leftShift {I : Type} (v x) :
      rightVel (I := I) v ⊚ leftShift x = leftShift x ⊚ rightVel v
  rightVel_flow {I : Type} (v) (t : ℝ) :
      rightVel (I := I) v ⊚ rightShift (exp (t • v)) =
        rightShift (exp (t • v)) ⊚ rightVel v

export Translate.Velocity (leftVel_support rowFin_leftVel colFin_leftVel dag_leftVel
  sbarMat_leftVel leftVel_single mbd_leftVel leftVel_leftShift leftVel_rightShift leftVel_flow
  rightVel_support rowFin_rightVel colFin_rightVel dag_rightVel sbarMat_rightVel rightVel_single
  mbd_rightVel rightVel_rightShift rightVel_leftShift rightVel_flow)

/-! ## Differentiation -/

class Translate.Diff : Prop where
  mul_left {n f} (hf : SPoly n f) (x) : SPoly n (fun y => f (x * y))

  spoly_leftShift {I : Type} (q p : Freq × I) :
      SPoly (deg p.1) (fun x => (leftShift x).get q p)
  cm_leftShift {I : Type} (q p : Freq × I) :
      Cm S3 ∞ (fun x => (leftShift x).get q p)
  Qderiv_leftShift {I : Type} (q p : Freq × I) (i x) :
      Qderiv i (fun x => (leftShift x).get q p) x =
        (leftShift x ⊚ sframeOp i).get q p
  deriv_leftShift {I : Type} (v : V 3) (q p : Freq × I) (t : ℝ) :
      HasDerivAt (fun t => (leftShift (exp (t • v))).get q p)
        ((leftShift (exp (t • v)) ⊚ leftVel v).get q p) t

  cm_leftShift_ap {I : Type} (u : SField I) (p) :
      Cm S3 ∞ (fun x => leftShift x u p)
  Qderiv_leftShift_ap {I : Type} (u : SField I) (p i x) :
      Qderiv i (fun x => leftShift x u p) x =
        leftShift x (sframeOp i u) p
  deriv_leftShift_ap {I : Type} (u : SField I) (v : V 3) (p) (t : ℝ) :
      HasDerivAt (fun t => leftShift (exp (t • v)) u p)
        (leftShift (exp (t • v)) (leftVel v u) p) t

  mul_right {n f} (hf : SPoly n f) (x) : SPoly n (fun y => f (y * x))

  spoly_rightShift {I : Type} (q p : Freq × I) :
      SPoly (deg p.1) (fun x => (rightShift x).get q p)
  cm_rightShift {I : Type} (q p : Freq × I) :
      Cm S3 ∞ (fun x => (rightShift x).get q p)
  Qderiv_rightShift {I : Type} (q p : Freq × I) (i x) :
      Qderiv i (fun x => (rightShift x).get q p) x =
        (rightGen i ⊚ rightShift x).get q p
  deriv_rightShift {I : Type} (v : V 3) (q p : Freq × I) (t : ℝ) :
      HasDerivAt (fun t => (rightShift (exp (t • v))).get q p)
        ((rightShift (exp (t • v)) ⊚ rightVel v).get q p) t

  cm_rightShift_ap {I : Type} (u : SField I) (p) :
      Cm S3 ∞ (fun x => rightShift x u p)
  Qderiv_rightShift_ap {I : Type} (u : SField I) (p i x) :
      Qderiv i (fun x => rightShift x u p) x =
        rightGen i (rightShift x u) p
  deriv_rightShift_ap {I : Type} (u : SField I) (v : V 3) (p) (t : ℝ) :
      HasDerivAt (fun t => rightShift (exp (t • v)) u p)
        (rightShift (exp (t • v)) (rightVel v u) p) t

namespace SPoly
export Translate.Diff (mul_left mul_right)
end SPoly

export Translate.Diff (spoly_leftShift cm_leftShift Qderiv_leftShift deriv_leftShift
  cm_leftShift_ap Qderiv_leftShift_ap deriv_leftShift_ap spoly_rightShift cm_rightShift
  Qderiv_rightShift deriv_rightShift cm_rightShift_ap Qderiv_rightShift_ap deriv_rightShift_ap)

/-! ## Estimates -/

class Translate.Estimates : Prop where
  mbd_leftShift_exp {I : Type} {w} (hw : SRadial (I := I) w) (v) :
      MBd (w * spat 1) w (leftShift (exp v) - 1) (3 * ‖v‖)
  mbd_leftShift_exp_spat {I : Type} (s v) :
      MBd (spat (s+1)) (spat s) (leftShift (I := I) (exp v) - 1) (3 * ‖v‖)

  /-- Estimate approximate eigenvectors for translations via generators. -/
  mbd_leftShift_phase {I K : Type} {w : Wt K} {z} (hz : SRadial (I := I) z) (v) (d : K → ℝ) {A M}
    (h : MBd w z (leftVel v ⊚ A - A ⊚ MatOp.diag (fun i => Complex.I * d i)) M) :
      MBd w z
        (leftShift (exp v) ⊚ A - A ⊚ MatOp.diag (fun i => Complex.exp (Complex.I * d i))) M

  mbd_rightShift_exp {I : Type} {w} (hw : SRadial (I := I) w) (v) :
      MBd (w * spat 1) w (rightShift (exp v) - 1) (3 * ‖v‖)
  mbd_rightShift_exp_spat {I : Type} (s v) :
      MBd (spat (s+1)) (spat s) (rightShift (I := I) (exp v) - 1) (3 * ‖v‖)

  /-- Estimate approximate eigenvectors for translations via generators. -/
  mbd_rightShift_phase {I K : Type} {w : Wt K} {z} (hz : SRadial (I := I) z) (v) (d : K → ℝ) {A M}
    (h : MBd w z (rightVel v ⊚ A - A ⊚ MatOp.diag (fun i => Complex.I * d i)) M) :
      MBd w z
        (rightShift (exp v) ⊚ A - A ⊚ MatOp.diag (fun i => Complex.exp (Complex.I * d i))) M

export Translate.Estimates (mbd_leftShift_exp mbd_leftShift_exp_spat mbd_leftShift_phase
  mbd_rightShift_exp mbd_rightShift_exp_spat mbd_rightShift_phase)

/-! ## Contract -/

class TranslateAPI : Prop where
  shiftLemmas : Translate.ShiftLemmas
  genLemmas : Translate.GenLemmas
  physical : Translate.Physical
  velocity : Translate.Velocity
  diff : Translate.Diff
  estimates : Translate.Estimates

attribute [instance] TranslateAPI.shiftLemmas TranslateAPI.genLemmas TranslateAPI.physical
  TranslateAPI.velocity TranslateAPI.diff TranslateAPI.estimates

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
