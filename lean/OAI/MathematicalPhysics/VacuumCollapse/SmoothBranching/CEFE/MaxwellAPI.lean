module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Split
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Maxwell extraction

We treat the H-residual algebraically. For symmetric source it obeys 6 relations,
`lowSlot e H = 0`. In the identity coframe, any such H has
an 8+18 component description: it is a sum of
* a Dirac component determined by H₀, and
* a component consisting of 18 numbers, organized in a triple of
  Lorentz algebra elements (`MaxA`).

In that frame `readH` extracts these numbers. On `hWedge e r` this becomes
the Maxwell extraction `anti`, namely difference of mixed components
of r with internal duals of spatial components. For general
coframe, `readAt` and `antiAt` read these components after
pulling into the internal frame. In particular imposing `readAt`=0 is
an evolution equation for a in the split system.

See Zc2 and [CV], "A potential for the rescaled curvature".
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false
noncomputable section

open scoped FastInstances FastInstances.Normed Matrix
open scoped Extensions.Matrix VRing

/-! ## Identity coframe -/

def colegs (m : Mat 4 4) : Frm (V 4) := fun i a => m a i
def flatLegs : Frm (V 4) := colegs 1

abbrev MaxA := Sp3 LorAlg

def anti (r : Two LorAlg) : MaxA := fun i => r.1 i - (r.2 i).dual

def lowBit (v : V 4) (p : HP) : LorAlg := skew v p.1 + (skew v p.2).dual

def lowSlot (e : Frm (V 4)) (h : Tri HP) : LorAlg :=
  w13 lowBit e h

def diracSp (n : V 3) (p : HP) : HP :=
  let v := tail p.1
  let w := tail p.2
  (join (-dot n v) ((-p.1 0) • n - cross n w),
   join (-dot n w) ((-p.2 0) • n + cross n v))

def dirac (k : V 4) (p : HP) : HP :=
  k 0 • p + diracSp (tail k) p

def dColumn (p : HP) : Tri HP :=
  fun i => dirac (flatLegs i) p

def hBuild (w : MaxA) (p : HP) : Tri HP :=
  dColumn p + hWedge flatLegs (w, 0)

def untrace (u : Fin 3 → V 3) (i : Fin 3) : V 3 :=
  fun j => u j i - if i == j then (u 0 0 + u 1 1 + u 2 2) * (2:ℝ)⁻¹ else 0

def readH (h : Tri HP) : MaxA :=
  let z := tail (h - dColumn (h 0))
  fun i => (untrace (fun j => tail (z j).2) i, untrace (fun j => tail (z j).1) i)

def lowLift (b : LorAlg) : Tri HP :=
  join 0 fun i => (join (-b.1 i) 0, join (-b.2 i) 0)

/-! ### The decomposition -/

lemma readH_hWedge (r : Two LorAlg) :
    readH (hWedge flatLegs r) = anti r := by vring

lemma lowSlot_hWedge (e : Frm (V 4)) (r : Two LorAlg) :
    lowSlot e (hWedge e r) = 0 := by vring

lemma lowSlot_resH (Ω : ℝ) (e : Frm (V 4)) (r : Two LorAlg) (Y : Current) :
    lowSlot e (resH Ω e r Y) = (-Ω) • (asymSource e Y).dual := by vring

lemma hBuild_0 (w : MaxA) (p : HP) :
    hBuild w p 0 = p := by vring

lemma readH_hBuild (w : MaxA) (p : HP) :
    readH (hBuild w p) = w := by vring

lemma lowSlot_hBuild (w : MaxA) (p : HP) :
    lowSlot flatLegs (hBuild w p) = 0 := by vring

lemma hBuild_eq (h : Tri HP) :
    hBuild (readH h) (h 0) = h - lowLift (lowSlot flatLegs h) := by vring

lemma hBuild_of_lowSlot {h : Tri HP} (hh : lowSlot flatLegs h = 0) :
    hBuild (readH h) (h 0) = h := by
  rw [hBuild_eq, hh, show lowLift 0 = 0 by vring, sub_zero]

/-! ### Symbol -/

section
variable {E : Type}

def contract3 [SMul ℝ E] [Add E] (n : V 3) (a : Sp3 E) : E :=
  sum3 fun i => n i • a i

def contract4 [SMul ℝ E] [Add E] (k : V 4) (a : Frm E) : E :=
  sum4 fun i => k i • a i

def long3 [SMul ℝ E] (n : V 3) (x : E) : Sp3 E :=
  fun i => n i • x

def long4 [SMul ℝ E] (k : V 4) (x : E) : Frm E :=
  fun i => k i • x

def cross3 [SMul ℝ E] [Sub E] (n : V 3) (a : Sp3 E) : Sp3 E :=
  w11Sp (· • ·) n a

def wedgeK [SMul ℝ E] [Sub E] (k : V 4) (a : Frm E) : Two E :=
  w11 (· • ·) k a

end

/-- Internal dual times spatial cross. -/
def rotA (n : V 3) (a : MaxA) : MaxA :=
  fun i => (cross3 n a i).dual

def maxSymb (k : V 4) (a : Frm LorAlg) :=
  k 0 • tail a - long3 (tail k) (a 0) - rotA (tail k) (tail a)

lemma anti_wedgeK (k : V 4) (a : Frm LorAlg) :
    anti (wedgeK k a) = maxSymb k a := by vring

/-- Invert Maxwell symbol in frame-time-zero gauge (k timelike).
Computes numerator and denominator separately. -/
def numA (k : V 4) (w : MaxA) : MaxA :=
  k 0 • (k 0 • w + rotA (tail k) w) -
    long3 (tail k) (contract3 (tail k) w)

def denA (k : V 4) := k 0 * -mdot k k

def solveA (k : V 4) (w : MaxA) := (denA k)⁻¹ • numA k w

lemma maxSymb_solveA {k : V 4} (hk : timelike k) (w : MaxA) :
    maxSymb k (join 0 (solveA k w)) = w := by
  have hp : 0 < denA k := mul_pos hk.1 (neg_pos.mpr hk.2)
  calc
    _ = (denA k)⁻¹ • denA k • w := by vring
    _ = w := inv_smul_smul₀ hp.ne' _

lemma solveA_maxSymb {k : V 4} (hk : timelike k) (a : MaxA) :
    solveA k (maxSymb k (join 0 a)) = a := by
  have hp : 0 < denA k := mul_pos hk.1 (neg_pos.mpr hk.2)
  calc
    _ = (denA k)⁻¹ • denA k • a := by vring
    _ = a := inv_smul_smul₀ hp.ne' _

def diracInv (k : V 4) (p : HP) : HP :=
  (-mdot k k)⁻¹ • (k 0 • p - diracSp (tail k) p)

lemma dirac_right {k : V 4} (hk : mdot k k ≠ 0) (p : HP) :
    dirac k (diracInv k p) = p := by
  calc
    _ = (-mdot k k)⁻¹ • (-mdot k k) • p := by vring
    _ = p := inv_smul_smul₀ (neg_ne_zero.mpr hk) _

lemma dirac_left {k : V 4} (hk : mdot k k ≠ 0) (p : HP) :
    diracInv k (dirac k p) = p := by
  calc
    _ = (-mdot k k)⁻¹ • (-mdot k k) • p := by vring
    _ = p := inv_smul_smul₀ (neg_ne_zero.mpr hk) _

lemma contract_dColumn (k : V 4) (p : HP) :
    contract4 k (dColumn p) = dirac k p := by vring

/-! ## General coframe -/

def antiAt (m : Mat 4 4) (r : Two LorAlg) :=
  anti (pull₂ m⁻¹ r)

def readAt (m : Mat 4 4) (h : Tri HP) :=
  readH (pull₃ m⁻¹ h)

/-- Invert Maxwell symbol on coordinate time, in spatial variables -/
def timeSolve (m : Mat 4 4) (w : MaxA) : MaxA :=
  tail (pull₁ m (join 0 (solveA (m⁻¹ 0) w)))

/-- Complete a spatial two-form with given Maxwell extraction -/
def completeR (m : Mat 4 4) (w z : MaxA) : Two LorAlg :=
  (timeSolve m (w - antiAt m (0,z)), z)

/-- Flux of Dirac component given charge -/
def diracFlux (m : Mat 4 4) (p : HP) : Tri HP :=
  fun i => dirac (m⁻¹ i) (diracInv (m⁻¹ 0) p)

/-- Build h (allowed by lowSlot) from extraction and charge -/
def buildAt (m : Mat 4 4) (w : MaxA) (p : HP) :=
  diracFlux m p + hWedge (colegs m) (timeSolve m w, 0)

/-! ### Maxwell symbol -/

lemma pull₂_wedgeK_lor (m : Mat 4 4) (k : V 4) (a : Frm LorAlg) :
    pull₂ m (wedgeK k a) = wedgeK (pull₁ m k) (pull₁ m a) := by vring

lemma antiAt_wedgeK (m : Mat 4 4) (k : V 4) (a : Frm LorAlg) :
    antiAt m (wedgeK k a) = maxSymb (pull₁ m⁻¹ k) (pull₁ m⁻¹ a) := by
  rw [antiAt, pull₂_wedgeK_lor, anti_wedgeK]

namespace TimeFrame

variable {m : Mat 4 4} (hm : TimeFrame m)
include hm

lemma mul_inv : m * m⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm.det)

lemma inv_mul : m⁻¹ * m = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm.det)

lemma antiAt_timeSolve (w : MaxA) : antiAt m (timeSolve m w,0) = w := by
  let a := join 0 (solveA (m⁻¹ 0) w)
  change antiAt m (tail (pull₁ m a),0) = w
  have h (b : Frm LorAlg) : (tail b,0) = wedgeK (flatLegs 0) b := by vring
  have ht : pull₁ m⁻¹ (flatLegs 0) = m⁻¹ 0 := by generalize m⁻¹ = n; vring
  rw [h, antiAt_wedgeK, ← pull₁_mul, hm.mul_inv, pull₁_one, ht]
  exact maxSymb_solveA hm.dt w

end TimeFrame

lemma pull₁_colegs_inv {m : Mat 4 4} (hm : m.det ≠ 0) :
    pull₁ m⁻¹ (colegs m) = flatLegs :=
  congrArg colegs <|
    (legsMat_pull m⁻¹ (colegs m)).trans (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm))

lemma readAt_hWedge {m : Mat 4 4} (hm : m.det ≠ 0) (r : Two LorAlg) :
    readAt m (hWedge (colegs m) r) = antiAt m r := by
  rw [readAt, ← hWedge_pull, pull₁_colegs_inv hm, readH_hWedge]; rfl

/-- Right inverse to lowSlot, requiring only invertible coframe.
Subtracting the low slot lifted by this map gives an
allowed-space projector. -/
def lowLiftAt (m : Mat 4 4) (b : LorAlg) :=
  push m⁻¹ (lowLift b)

lemma lowSlot_colegs (m : Mat 4 4) (h : Tri HP) :
    lowSlot (colegs m) h = lowSlot flatLegs (push m h) := by vring

lemma lowSlot_lowLift (b : LorAlg) : lowSlot flatLegs (lowLift b) = b := by vring

lemma lowSlot_lowLiftAt {m : Mat 4 4} (hm : m.det ≠ 0) (b : LorAlg) :
    lowSlot (colegs m) (lowLiftAt m b) = b := by
  rw [lowSlot_colegs, lowLiftAt, ← push_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),
    push_one, lowSlot_lowLift]

/-! ## Energies -/

def dot4 (v w : V 4) := v 0 * w 0 + dot (tail v) (tail w)

def dotLor (v w : LorAlg) := dot v.1 w.1 + dot v.2 w.2

def dotHP (v w : HP) := dot4 v.1 w.1 + dot4 v.2 w.2

def dotA (v w : MaxA) := sum3 fun i => dotLor (v i) (w i)

/-- For the symbol in the gauge a(t)=0, with t a timelike
**vector** in the internal frame: testing spatial equations
against this expression gives rise to a causal energy current. -/
def maxTest (t : V 4) (a : Frm LorAlg) :=
  t 0 • tail a + long3 (tail t) (a 0) - rotA (tail t) (tail a)

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise ContDiff
sb_fix_matrix

class MaxwellAPI : Prop where
  timeSolve_antiAt {m : Mat 4 4} (hm : TimeFrame m) (x : MaxA) :
    timeSolve m (antiAt m (x,0)) = x

  antiAt_complete {m : Mat 4 4} (hm : TimeFrame m) (w z : MaxA) :
    antiAt m (completeR m w z) = w

  complete_antiAt {m : Mat 4 4} (hm : TimeFrame m) (r : Two LorAlg) :
    completeR m (antiAt m r) r.2 = r

  buildAt_zero (m : Mat 4 4) (p : HP) : buildAt m 0 p = diracFlux m p

  buildAt_charge {m : Mat 4 4} (hm : TimeFrame m) (w : MaxA) (p : HP) :
    buildAt m w p 0 = p

  readAt_build {m : Mat 4 4} (hm : TimeFrame m) (w : MaxA) (p : HP) :
    readAt m (buildAt m w p) = w

  lowSlot_build {m : Mat 4 4} (hm : TimeFrame m) (w : MaxA) (p : HP) :
    lowSlot (colegs m) (buildAt m w p) = 0

  build_readAt {m : Mat 4 4} (hm : TimeFrame m) {h : Tri HP} (hh : lowSlot (colegs m) h = 0) :
    buildAt m (readAt m h) (h 0) = h

  maxTest_sym {t : V 4} {a b : Frm LorAlg}
      (ha : contract4 t a = 0) (hb : contract4 t b = 0) (k : V 4) :
    dotA (maxSymb k a) (maxTest t b) = dotA (maxSymb k b) (maxTest t a)

  maxTest_pos {t k : V 4} (ht : timelike t) (hk : timelike k)
      {a : Frm LorAlg} (ha : contract4 t a = 0) (hne : a ≠ 0) :
    0 < dotA (maxSymb k a) (maxTest t a)

  dirac_sym (k : V 4) (v w : HP) :
    dotHP (dirac k v) w = dotHP v (dirac k w)

  dirac_pos {k : V 4} (hk : timelike k) {v : HP} (hne : v ≠ 0) :
    0 < dotHP (dirac k v) v

  /- Regularity and linearity -/

  open_timeFrame : IsOpen {m | TimeFrame m}

  open_thread : IsOpen {x : Mat 4 4 × V 3 | Thread x.1 x.2}

  linear_antiAt (m : Mat 4 4) :
    IsLinearMap ℝ (antiAt m)

  cd_antiAt (k : ℕ∞ω) (x : Mat 4 4 × Two LorAlg) (hx : x.1.det ≠ 0) :
    ContDiffAt ℝ k (fun p => antiAt p.1 p.2) x

  linear_readAt (m : Mat 4 4) :
    IsLinearMap ℝ (readAt m)

  cd_readAt (k : ℕ∞ω) (x : Mat 4 4 × Tri HP) (hx : x.1.det ≠ 0) :
    ContDiffAt ℝ k (fun p => readAt p.1 p.2) x

  linear_lowLiftAt (m : Mat 4 4) :
    IsLinearMap ℝ (lowLiftAt m)

  cd_lowLiftAt (k : ℕ∞ω) (x : Mat 4 4 × LorAlg) (hx : x.1.det ≠ 0) :
    ContDiffAt ℝ k (fun p => lowLiftAt p.1 p.2) x

  linear_timeSolve (m : Mat 4 4) :
    IsLinearMap ℝ (timeSolve m)

  cd_timeSolve (k : ℕ∞ω) (x : Mat 4 4 × MaxA) (hx : TimeFrame x.1) :
    ContDiffAt ℝ k (fun p => timeSolve p.1 p.2) x

  linear_diracFlux (m : Mat 4 4) :
    IsLinearMap ℝ (diracFlux m)

  cd_diracFlux (k : ℕ∞ω) (x : Mat 4 4 × HP) (hx : TimeFrame x.1) :
    ContDiffAt ℝ k (fun p => diracFlux p.1 p.2) x

  linear_completeR (m : Mat 4 4) :
    IsLinearMap ℝ (fun x : MaxA × MaxA => completeR m x.1 x.2)

  cd_completeR (k : ℕ∞ω) (x : Mat 4 4 × MaxA × MaxA) (hx : TimeFrame x.1) :
    ContDiffAt ℝ k (fun p => completeR p.1 p.2.1 p.2.2) x

  linear_buildAt (m : Mat 4 4) :
    IsLinearMap ℝ (fun x : MaxA × HP => buildAt m x.1 x.2)

  cd_buildAt (k : ℕ∞ω) (x : Mat 4 4 × MaxA × HP) (hx : TimeFrame x.1) :
    ContDiffAt ℝ k (fun p => buildAt p.1 p.2.1 p.2.2) x

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
