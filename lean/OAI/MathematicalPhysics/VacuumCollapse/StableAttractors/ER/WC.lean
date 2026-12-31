module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLedger
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyRel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLedgerAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

/-!
# Reduced operators in wave form

We transport all the wave coefficients as polynomial operations on fields
and inverse fields. This lets us lift through analytic jet maps and
parameter arcs, price in the jet rings, and read back coefficients at the
PDE level (including for the canonical variation).

Here are the formulas, specialized in `Nil.LiftAPI` and `Impl.Operator`.
In the differential-algebra setting we use raw coefficient slots rather than
the PDE-friendly grouping as `Wave.Coeff`. Three collections:

* `e`: metric wave
* `xo`: gauge-generator wave
* `c`: constraint wave

Each collection is determined by one `Inp` of sheet data and two extra arguments
(the inverse metric and time normalization). Compare `Wave.Einstein.Coeff`:
here we evaluate the same formulas but over arbitrary ℚ-algebras, with the
usual `PolyRel` transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WC

set_option autoImplicit false

open scoped Accelerate

open scoped PolyRel.Tactic
open Wave
variable {ι R S : Type}

/-- Raw wave coefficients. -/
inductive Entry (ι : Type)
  | c (i j : Fin 3)
  | d (i : Fin 3)
  | pot (a b : ι)
  | first (i : Fin 4) (a b : ι)
  deriving Fintype

def Entry.wt : Entry ι → ℕ
  | .c .. | .d .. => 0
  | .pot .. => 2
  | .first .. => 1

theorem Entry.le (k : Entry ι) : k.wt ≤ 2 := by
  cases k <;> simp [wt]

def get (p : Coeff ι) : Entry ι → ℝ
  | .c i j => p.p.c i j
  | .d i => p.p.d i
  | .pot a b => p.low none a b
  | .first i a b => p.low (some i) a b

def put (s : Entry ι → ℝ) : Coeff ι :=
  ((fun i j => s (.c i j), fun i => s (.d i)),
    fun k a b => k.elim (s (.pot a b)) (fun i => s (.first i a b)))

def flatten [Fintype ι] : Coeff ι ≃L[ℝ] (Entry ι → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := get
      invFun := put
      left_inv p := Prod.ext rfl (funext fun k => by cases k <;> rfl)
      right_inv _ := funext fun k => by cases k <;> rfl
      map_add' _ _ := funext fun k => by cases k <;> rfl
      map_smul' _ _ := funext fun k => by cases k <;> rfl }

variable [CommRing R]

/-- Principal acceleration. -/
def high (A : Entry ι → R)
    (q : Four (Four (ι → R))) : ι → R :=
  (∑ i : Fin 3, ∑ j : Fin 3, A (.c i j) • q i.succ j.succ) +
    ∑ i : Fin 3, (2 * A (.d i)) • q i.succ 0

def low [Fintype ι] (A : Entry ι → R)
    (v : ι → R) (p : Four (ι → R)) : ι → R :=
  fun a => (∑ b, A (.pot a b) * v b) + ∑ i, ∑ b, A (.first i a b) * p i b

def acc [Fintype ι] (D : Diff (Fin 4) R) (A : Entry ι → R)
    (v : ι → R) : ι → R :=
  high A (dd4 D v) + low A v (d4 D v)

/-- Wave operator on `R`. -/
def P [Fintype ι] (D : Diff (Fin 4) R) (A : Entry ι → R)
    (v : ι → R) : ι → R :=
  dd4 D v 0 0 - acc D A v

variable [Algebra ℚ R]

/-- Build coefficients; compare `mkCoeff`. -/
def mk [DecidableEq ι] (u : Ten R) (r : R)
    (pot : (ι → R) → ι → R) (first : Four (ι → R) → ι → R) :
    Entry ι → R
  | .c i j => -unpack u i.succ j.succ * r
  | .d i => -unpack u 0 i.succ * r
  | .pot a b => pot (Pi.single b 1) a
  | .first i a b => first (Pi.single i (Pi.single b 1)) a

def e (j : Inp R) (u : Ten R) (r : R) : Entry IdS → R :=
  mk u r
    (fun h => -j.linF u r (Inp.mk h 0 0 0))
    (fun dh => (-r) • Raw.eFirst j.g u j.p j.a dh)

def xo (j : Inp R) (u : Ten R) (r : R) : Entry (Fin 4) → R :=
  mk u r
    (fun v => (-r) • Raw.xPot u j.a j.da (j.dC u) v)
    (fun dv => (-r) • Raw.xFirst u j.a (j.C u) dv)

def c (j : Inp R) (u : Ten R) (r : R) : Entry (Fin 4) → R :=
  mk u r
    (fun v => (-r) • Raw.cPot j.g u j.p j.a j.da v)
    (fun dv => (-r) • Raw.cFirst j.g u j.a (j.C u) dv)

/-! ## Real wave coefficients -/

theorem get_mk [DecidableEq ι] (g : Ten ℝ) (first pot) :
    get (mkCoeff (ι := ι) g first pot) = mk (invTen g) (normalizer g) pot first := by
  funext k
  cases k
  all_goals try rfl
  all_goals simp only [get, mk, mkCoeff, wp, wpOf, Coeff.p, WP.c, WP.d, Mat.shift,
    normalizer, invTen_unpack, div_eq_mul_inv]

theorem get_e (j : Inp ℝ) :
    get j.eCoeff = e j j.u j.r :=
  get_mk ..

theorem get_x (j : Inp ℝ) :
    get j.xCoeff = xo j j.u j.r :=
  get_mk ..

theorem get_c (j : Inp ℝ) :
    get j.cCoeff = c j j.u j.r :=
  get_mk ..

section
variable [Fintype ι]

def complex (a : Coeff ι) : Entry ι → ℂ := fun k => get a k

theorem acc_eq (a : Coeff ι) (v : X 4 → ι → ℂ) (y) :
    a.acc v y = high (complex a) (hes4 v y) + low (complex a) (v y) (grad4 v y) := by
  have hj (i : Fin 4) : Wave.jet v (pd 0 v) y (some i) = grad4 v y i := by
    cases i using Fin.cases <;> simp only [Wave.jet, Fin.cases_zero, Fin.cases_succ] <;> rfl
  funext i
  simp only [Coeff.acc, Coeff.vel, WP.vel, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    Coeff.lower, Fintype.sum_option, hj, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rfl

end

/-! ## In differential algebras -/

def eA (D : Diff (Fin 4) R) (s : Sheet R) := e (s.inp D) s.u s.r
def xA (D : Diff (Fin 4) R) (s : Sheet R) := xo (s.inp D) s.u s.r
def cA (D : Diff (Fin 4) R) (s : Sheet R) := c (s.inp D) s.u s.r

section

variable [Fintype ι] [DecidableEq ι] (D : Diff (Fin 4) R)
variable {pot : (ι → R) → ι → R} {first : Four (ι → R) → ι → R}

omit [Algebra ℚ R]

-- Expansion as in `lower_mkCoeff`.

theorem low_mk (hp : IsLinearMap R pot) (hf : IsLinearMap R first)
    (u : Ten R) (r : R) (v : ι → R) (p : Four (ι → R)) :
    low (mk u r pot first) v p = pot v + first p := by
  let f := hp.mk' pot
  let g := hf.mk' first
  have hv : f v = f (∑ b, v b • Pi.single b 1) := by
    congr 1; funext; simp [Pi.single_apply]
  have h : g p = g (∑ i, ∑ b, p i b • Pi.single i (Pi.single b 1)) := by
    congr 1; funext; simp [Pi.single_apply, ite_apply]
  change low (mk u r f g) v p = f v + g p
  rw [hv, h]
  funext a
  simp only [low, mk, map_sum, map_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

theorem P_mk (hp : IsLinearMap R pot) (hf : IsLinearMap R first)
    {u : Ten R} {r : R} (hr : unpack u 0 0 * r = 1) (v : ι → R) :
    P D (mk u r pot first) v =
      r • Raw.wave u (dd4 D v) - (pot v + first (d4 D v)) := by
  rw [P, acc, low_mk hp hf, ← sub_sub]
  congr 1
  funext a
  simp only [high, mk, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Raw.wave, Fin.sum_univ_succ (n := 3)]
  simp only [dd4, Finset.sum_add_distrib, D.swap 0, unpack_swap u _ 0,
    mul_add, Finset.mul_sum, two_mul, add_mul, neg_mul, Finset.sum_neg_distrib]
  simp only [← mul_assoc]
  simp only [mul_comm r, hr, one_mul]
  abel

end

variable {s : Sheet R} (good : s.Good) (D : Diff (Fin 4) R)
include good

theorem P_e (v : Ten R) : P D (eA D s) v = s.linF D (Sheet.wave v) := by
  rw [eA, e, P_mk D _ _ good.mul, Sheet.linF,
    Inp.linF_decomp (j := s.inp D) good.inv _ ((Sheet.wave v).inp D)]
  · have h : ((Sheet.wave v).inp D).data = 0 := by rw [Sheet.wave_inp]; rfl
    rw [h, smul_add, neg_smul]
    rw [← neg_add, sub_neg_eq_add, ← add_assoc, add_right_comm]
    rfl
  · polylinear
  · polylinear

theorem P_x (v : Four R) : P D (xA D s) v = s.xAux D v := by
  rw [xA, xo, P_mk D _ _ good.mul, Sheet.xAux, Inp.xAux, Inp.xF, Inp.xLow]
  · simp only [neg_smul, smul_add]
    abel
  · polylinear
  · polylinear

theorem P_c (v : Four R) : P D (cA D s) v = s.cAux D v := by
  rw [cA, c, P_mk D _ _ good.mul, Sheet.cAux, Inp.cAux, Inp.cF, Inp.cLow]
  · simp only [neg_smul, smul_add]
    abel
  · polylinear
  · polylinear

omit good

/-! ## Covariance, including the differential weights -/

section

variable {X : Type} [CommRing S] [Algebra ℚ S] (P : PolyRel X R S)

local macro "coeff_weights " f:ident : tactic => `(tactic|
  (intro i
   cases i <;> simp only [Entry.wt, $f:ident, mk] <;> polyrel
   all_goals simp only [Pi.single_apply, ite_apply]
   all_goals polyrel))

polyweights e d [d * IdI.weight i0, 0, 0] : d * Entry.wt i0 := by coeff_weights e
polyweights xo d [d * IdI.weight i0, 0, 0] : d * Entry.wt i0 := by coeff_weights xo
polyweights c d [d * IdI.weight i0, 0, 0] : d * Entry.wt i0 := by coeff_weights c

end

section

variable [CommRing S] [Algebra ℚ S] {D}
variable {d : ℝ} {E : Diff (Fin 4) S} {P : RateLink d D E}

-- Single-weight homogeneity, so we can just regrade directly instead of `Nil.Upgrade`.

def grade (P : RateLink d D E) : PolyRel Unit R S where
  rel w f g := P.rel (d * w) (f ()) g
  zero _ := P.zero'
  rat q := by simpa using P.rat' q
  add := P.add'
  mul h g := by simpa only [Int.cast_add, mul_add] using P.mul' h g

variable {t : Sheet S} (h : P.Fields s t)
include h

theorem grade_inp (i) :
    (grade P).rel (1 * (IdI.weight i : ℤ)) (fun _ => s.inp D i) (t.inp E i) := by
  change P.rel _ _ _
  rcases i with a | ⟨i, a⟩ | ⟨i, j, a⟩ | (a | ⟨i, a⟩ | - | a) <;>
    simp only [one_mul, IdI.weight, IdD.weight, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Int.cast_zero, Int.cast_one, Int.cast_ofNat, mul_zero, mul_one]
  · exact h.metric a
  · simpa only [zero_add] using! (h.metric a).diff i
  · simpa only [zero_add, mul_two] using! ((h.metric a).diff j).diff i
  · exact h.aux a
  · rw [mul_two]; exact (h.aux a).diff i
  · rw [mul_comm]; exact h.lam
  · rw [mul_comm]; exact h.f a

/-- Connection with sheet calculus: the individual metric wave coefficients respect
rate links, at their assigned differential weights. -/
theorem link_e (k : Entry IdS) :
    P.rel (d * k.wt) (eA D s k) (eA E t k) := by
  have hu i : (grade P).rel 0 (fun _ => s.u i) (t.u i) := by
    change P.rel _ _ _; simpa using h.u i
  have hr : (grade P).rel 0 (fun _ => s.r) t.r := by
    change P.rel _ _ _; simpa using h.r
  have H := e.polyrel (grade P) 1 (fun _ => _) _ (grade_inp h)
    (fun _ => _) _ hu (fun _ => _) _ hr k
  change P.rel _ _ _ at H
  simpa using! H

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WC
