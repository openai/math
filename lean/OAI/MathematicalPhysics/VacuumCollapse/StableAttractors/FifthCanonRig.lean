module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLedger
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder

/-!
# Two beams, four slots

The algebraic setting for the canonical force calculation. The basic
operations pass to derivative-twisted, nilpotent slot extensions. We
also use the carrier charge grading and corresponding projections.

`Rig` sets up the phases; `Rephased`, `Outlook` and `Weather`
set up the mean and conservation calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Reckon.DualCache

namespace Diff

variable {R ι σ : Type} [CommRing R] {D : Diff ι R}

def CurlFree (D : Diff ι R) (p : ι → R) : Prop :=
  ∀ i j, D i (p j) = D j (p i)

variable {p q : ι → R}

lemma CurlFree.zero : D.CurlFree 0 :=
  fun _ _ => (D.zero _).trans (D.zero _).symm

lemma CurlFree.add (hp : D.CurlFree p) (hq : D.CurlFree q) :
    D.CurlFree (p + q) :=
  fun _ _ => (D.add ..).trans ((congrArg₂ _ (hp ..) (hq ..)).trans (D.add ..).symm)

lemma CurlFree.smul (hp : D.CurlFree p) {c : R} (hc : ∀ i, D i c = 0) :
    D.CurlFree (c • p) := by
  intro i j
  change D i (c * _) = D j (c * _)
  rw [D.mul, D.mul, hc, hc, zero_mul, zero_mul, hp i j]

/-- Flat twisting data on each slot. -/
structure Twist (D : Diff ι R) (σ : Type) where
  freq : σ → ι → R
  closed (j) : D.CurlFree (freq j)

open Finset

namespace Twist

variable (t : D.Twist σ)

/-- Total slot set frequency. -/
def freqAt (s : Finset σ) (i : ι) : R := ∑ j ∈ s, t.freq j i

theorem closedAt (s : Finset σ) : D.CurlFree (t.freqAt s) := by
  intro i j
  unfold freqAt
  rw [D.sum, D.sum]
  exact sum_congr rfl (fun _ _ => t.closed ..)

/-- Differentiate amplitudes by adding back each phase. -/
def diff : Diff ι (Nil σ R) where
  D i x := ⟨fun s => D i (x.coeff s) + t.freqAt s i * x.coeff s⟩
  add i x y := by ext; simp [D.add, mul_add]; ring
  mul i x y := by
    classical
    ext s
    simp only [Nil.coeff_add, Nil.coeff_mul, mul_sum, D.sum,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro u hu
    have h : t.freqAt (s \ u) i + t.freqAt u i = t.freqAt s i :=
      sum_sdiff (mem_powerset.mp hu)
    rw [D.mul, ← h]
    ring
  swap i j x := by
    ext s
    simp only [D.add, D.mul]
    rw [D.swap i j, t.closedAt s i j]
    ring

theorem coeff_diff (i : ι) (x : Nil σ R) (s : Finset σ) :
    (t.diff i x).coeff s = D i (x.coeff s) + t.freqAt s i * x.coeff s := rfl

end Twist
end Diff

section Vectorwise
open DualNumber

variable {R S σ ι : Type}

/-- Embed as a nominal-only quantity (spelled as a function). -/
def ER.still [Zero R] (x : R) : R[ε] := ⟨x, 0⟩

/-- Real geometry curvature operation. -/
def ER.Sheet.ric [CommRing R] [Algebra ℚ R] (s : ER.Sheet R) (D : Diff (Fin 4) R) :
    ER.Ten R :=
  let j := s.inp D
  ER.Raw.ricPhys s.g s.u j.p j.q j.z j.dz

/-- Omit top coefficient. -/
def Nil.chop [Fintype σ] [Zero R] (x : Nil σ R) : Nil σ R := by
  classical
  exact ⟨fun s => if s = Finset.univ then 0 else x.coeff s⟩

end Vectorwise

namespace Fifth.Canon

abbrev Chord := Finset Slot
abbrev Band (R : Type) := Nil Slot R

def both (a : Bool) : Chord := {(a, true), (a, false)}
def triple (j : Slot) : Chord := insert j (both (!j.1))
def mixed (b c : Bool) : Chord := {(false, b), (true, c)}

def slotSign (j : Slot) : ℤ := if j.2 then 1 else -1
/-- Carrier charge on a beam: +1 for fast, −1 for bias. -/
def charge (a : Bool) (s : Chord) : ℤ :=
  ∑ j ∈ s, if j.1 = a then slotSign j else 0

/-- Mode, recording both charges. -/
def grade (s : Chord) : ℝ :=
  ((charge false s + 5 * charge true s : ℤ) : ℝ)

def mode (j : Slot) : ℝ := grade {j}

open ER

variable {R σ ι : Type} [CommRing R]

def spin (a : Bool) (x : Band R) : Band R := ⟨fun s => (charge a s : R) * x.coeff s⟩

def select (g : ℝ) (x : Band R) : Band R :=
  ⟨fun s => if grade s = g then x.coeff s else 0⟩

/-- Pure in a given mode. -/
def Only (g : ℝ) (x : Band R) : Prop :=
  ∀ s, grade s ≠ g → x.coeff s = 0

def OnlyV (g : ℝ) (x : ι → Band R) : Prop := ∀ i, Only g (x i)

def ModeStable (F : Diff σ (Band R)) : Prop :=
  ∀ ⦃g x⦄, Only g x → ∀ i, Only g (F i x)

/-! ## Algebraic two-beam setting -/

variable [Algebra ℚ R]

/-- Background and phase data. Differential D in low-frequency (L)
units. h = L / K. Slot phases have two components:

* fast carrier phase with covector P at K, sign from fast bit and
  from the choice of signed imaginary unit `I`;
* LF phase on fast slots with covector `a` at L. -/
structure Rig (D : Diff (Fin 4) R) where
  base : Sheet R
  P : Bool → Four R
  a : Bool → Four R
  h : R
  i : R
  I : Bool → R
  P_closed (j) : D.CurlFree (P j)
  a_closed (j) : D.CurlFree (a j)
  const_h (k) : D k h = 0
  const_i (k) : D k i = 0
  const_I (j k) : D k (I j) = 0
  i_sq : i * i = -1
  I_sq (j) : I j * I j = -1
  unit_h : IsUnit h
  good : base.Good
  cross (j) : IsUnit (Raw.bil base.u (P j) (P (!j)))
  self (j) : IsUnit (Raw.quad base.u (a j))
  across (j) : IsUnit (Raw.bil base.u (a j) (P (!j)))

namespace Rig

open Ring (inverse)
variable {D : Diff (Fin 4) R} (r : Rig D)

theorem const_inverse (k) : D k (inverse r.h) = 0 := by
  apply r.unit_h.mul_left_cancel
  have p := D.mul k r.h (inverse r.h)
  rw [r.const_h, zero_mul, zero_add, Ring.mul_inverse_cancel _ r.unit_h, D.one] at p
  rw [← p, mul_zero]

/-- Signed carrier imaginary. -/
def imag (j : Slot) : R := if j.2 then r.I j.1 else -r.I j.1

theorem const_imag (j k) : D k (r.imag j) = 0 := by
  unfold imag; split <;> simp [D.neg, r.const_I]

/-- Twist by LF phases only. -/
def low : D.Twist Slot where
  freq j := if j.2 then r.i • r.a j.1 else 0
  closed j := by
    split
    · exact (r.a_closed _).smul r.const_i
    · exact .zero

/-- Twist by all phases. -/
def high : D.Twist Slot where
  freq j := r.low.freq j + (inverse r.h * r.imag j) • r.P j.1
  closed j := (r.low.closed j).add ((r.P_closed j.1).smul fun k => by
    rw [D.mul, r.const_inverse, r.const_imag, zero_mul, mul_zero, zero_add])

/-- Budget on geometry (slope of D given separately). -/
structure Sized (e d : ℝ) (W : Worth R) : Prop where
  base : r.base.Funded W (d-e)
  P (j) : W.vec 0 (r.P j)
  a (j) : W.vec 0 (r.a j)
  i : W.pay 0 r.i
  I (j) : W.pay 0 (r.I j)
  h : W.pay (e-1) r.h
  inv_h : W.pay (1-e) (inverse r.h)
  cross (j) : W.pay 0 (inverse (Raw.bil r.base.u (r.P j) (r.P (!j))))
  self (j) : W.pay 0 (inverse (Raw.quad r.base.u (r.a j)))
  across (j) : W.pay 0 (inverse (Raw.bil r.base.u (r.a j) (r.P (!j))))
  null (j) : W.pay (-1) (Raw.quad r.base.u (r.P j))
  ortho (j) : W.pay (-1) (Raw.bil r.base.u (r.a j) (r.P j))

end Rig

/-- The metric has all proper coefficients; others are put in degree
zero only. The top metric is left out in this force calculation. -/
structure Lineup (b : Sheet R) (s : Sheet (Band R)) : Prop where
  base : coeffV s ∅ = b
  aux : s.a = vecMap Nil.C b.a
  lam : s.lam = Nil.C b.lam
  f : s.f = vecMap Nil.C b.f
  top : coeffV s.g Finset.univ = 0

open Ring (inverse)
variable {D : Diff (Fin 4) R}

/-! ## Rephased mean setting -/

/-- The phase differential differs from the usual full twist because
it takes the neutral mean pair corrections into account. -/
structure Rephased (_r : Rig D) where
  full : Sheet (Band R)
  axis : Bool → Four (Band R)
  diff : Diff (Fin 4) (Band R)
  factor : R
  inv : R

namespace Rephased

variable {r : Rig D} (w : Rephased r)

def mean : Sheet (Band R) := vecMap (select 0) w.full
def wave (j : Slot) : Ten (Band R) :=
  (Nil.C (inverse r.h) : Band R) • vecMap (select (mode j)) w.full.g

def amp (j : Slot) : Ten R := coeffV (w.wave j) {j}
def force : Ten R := -coeffV (w.full.F w.diff) Finset.univ

structure Ok : Prop where
  lineup : Lineup r.base w.full
  scaled : r.base.Scaled D w.factor w.inv
  twist (k x) : w.diff k x = r.low.diff k x +
    ∑ j, Nil.C (inverse r.h * r.I j) * w.axis j k * spin j x
  curl (j) : r.low.diff.CurlFree (w.axis j)
  only (j) : OnlyV 0 (w.axis j)
  axis (j) : vecMap (Nil.cut (both j)) (w.axis j) = vecMap Nil.C (r.P j)
  null (j) : Nil.cut (both (!j)) (Raw.quad w.mean.u (w.axis j)) = 0

/-- Size assumptions in addition to those on the rig. All proper
equations are accurate to a high power here; this is so that Bianchi
can be used without taking pure fast remainders. -/
structure Sized (e : ℝ) (W : Worth R) (p : Slot → ℝ) : Prop where
  axis (j) : (W.nil p).vec 0 (w.axis j)
  mean : (W.nil p).vec 0 w.mean.g
  wave (j) : (W.nil p).vec 0 (w.wave j)
  mixed : (W.nil p).vec (2*(e-1)) (w.full.g - w.mean.g -
    (Nil.C r.h : Band R) • ∑ j, w.wave j)
  factor : W.pay 0 w.factor
  inv : W.pay 0 w.inv
  lam : W.pay (-100) r.base.lam
  f : W.vec (-100) r.base.f
  F : (W.nil p).vec (-100) (vecMap Nil.chop (w.full.F w.diff))
  C : (W.nil p).vec (-100) (vecMap Nil.chop (w.full.C w.diff))
  ric : (W.nil p).vec (-100) (vecMap Nil.chop (w.full.ric w.diff))

end Rephased

end Fifth.Canon

/-- Exhaustive price filtration with derivative slope and coins. -/
structure Worth.Deluxe {R ι : Type} [CommRing R] [Algebra ℚ R]
    (W : Worth R) (d : ℝ) (D : Diff ι R) : Prop where
  slope : W.Slope d D
  priced (x) : ∃ a, W.pay a x
  coins : Nonempty (W.Coins D)

namespace Fifth.Canon

/-! ## Ray and variation setting -/

open ER DualNumber
open Ring (inverse)

variable {R : Type} [CommRing R] [Algebra ℚ R] {D : Diff (Fin 4) R}

/-- `r`: price of the incoming discrepancy.
Worths at observation (none) and along either ray (some j).
Trace is evaluation at the incident face propagated along the ray. -/
structure Outlook (D : Diff (Fin 4) R) where
  rig : Rig D.onDual
  n : Bool → Four R
  r : ℝ
  cost : Option Bool → Worth R
  trace : Bool → R →+* R

namespace Outlook

/-- Price shift per slot. Along either ray, information on the other
beam is only rough. -/
def fare (loc : Option Bool) (j : Slot) : ℝ :=
  if loc = some (!j.1) then 100000 else 0.008

variable (o : Outlook D)

/-- Coarse variation cost. -/
def cap : ℝ := max o.r 0.2
abbrev coarse (loc) := (o.cost loc).dual o.cap
abbrev sunny (loc) := (o.cost loc).dual o.r
abbrev ray (j) := o.cost (some j)

/-- Nominal direction and scaled ray derivative. -/
def V (j : Bool) : Four R :=
  Raw.mv o.rig.base.fst.u (fstV (o.rig.P j))

def along (j : Bool) (x : R) : R := ∑ i, o.V j i * D i x

def k (j : Bool) : R[ε] := o.rig.P j ⬝ᵥ vecMap still (o.n j)
def N (j : Bool) : Four R[ε] := inverse (o.k j) • o.rig.P j

/-- Geometry bounds and price calculus along rays. Normalization `N`
divides `P` by evaluation at the partner `n`; though this divisor is
nominally one, its variation matters. In particular the `dN` estimate
is not required for variation of `P` itself. -/
structure Ok [Epoch] (e d : ℝ) : Prop where
  floor : -0.65 ≤ o.r
  ceiling : o.r ≤ 4
  budget (loc) : (o.cost loc).Deluxe (d-e) D
  localize (j) {a x} : (o.ray j).pay a x → (o.cost none).pay a x
  trace (j) {a x} : (o.ray j).pay a x → (o.ray j).pay a (o.trace j x)
  along (j) {b x} : (o.ray j).pay (b-e+0.8*Ep.l) (o.along j x) →
    (o.ray j).pay b (x - o.trace j x)
  k_fst (j) : (o.k j).fst = 1
  null (j) : Raw.quad o.rig.base.u (o.rig.P j) = 0
  ortho (j) : Raw.bil o.rig.base.u (o.rig.a j) (o.rig.P j) = 0
  i_snd : o.rig.i.snd = 0
  coarse (loc) : o.rig.Sized e d (o.coarse loc)
  n (loc j) : (o.cost loc).vec 0 (o.n j)
  base (loc) : o.rig.base.fst.Funded (o.cost loc) (Ep.z-e)
  Dg (loc i) : (o.cost loc).vec (Ep.z-e) (vecMap (D i) o.rig.base.fst.g)
  DP (loc i j) : (o.cost loc).vec (Ep.z-e) (vecMap (D i) (fstV (o.rig.P j)))
  Dn (loc i j) : (o.cost loc).vec (Ep.z-e) (vecMap (D i) (o.n j))
  dBase (loc) : o.rig.base.snd.Budget (o.cost loc) (d-e) (o.r-e)
  dN (j) : (o.ray j).vec (o.r-e+d) (sndV (o.N j))
  da (j) : (o.ray j).vec (o.r-e+d) (sndV (o.rig.a j))

/-- Pair intensity, including both slots. -/
def intensity (j : Bool) (u v : Ten R[ε]) : R[ε] :=
  half * o.k j ^ 2 * Raw.deWitt o.rig.base.u u v

/-- Readings: leading nominal product `b`, sum of incoming shifts `s`. -/
structure Face [Epoch] (e : ℝ) (j : Bool) (b s : R) (I : R[ε]) : Prop where
  lead : (o.ray j).pay 0 b
  shift : (o.ray j).pay o.r s
  trace : o.trace j s = s
  along : o.along j s = 0
  nominal : (o.ray j).pay (-0.7 * Ep.l) (o.trace j I.fst - half * b)
  variation : (o.ray j).pay (o.r - 0.9 * e) (o.trace j I.snd - s * o.trace j I.fst)

end Outlook

structure Speeds [Epoch] (e d : ℝ) : Prop where
  slow : Ep.l ≤ d
  gap : 100*d ≤ e
  hi : e ≤ Ep.p

namespace Weather

open ER.Raw

/-- Algebraic version of `columnDust`. -/
def column (u : Ten R) (n m a b : Four R) : Ten R :=
  let U := bil u a a
  let V := bil u b b
  let c := bil u n m
  let d := bil u a m
  let e := bil u b n
  let j := bil u a b
  let A := d^2 + U * inverse e * (d*c - half*c^2*(V+j) * inverse e)
  let B := e^2 + V * inverse d * (e*c - half*c^2*(U+j) * inverse d)
  let M := 2*e*c + V*c^2 * inverse d
  let N := 2*d*c + U*c^2 * inverse e
  let T := -(2*(d*e - c*j))
  (-(inverse (unpack u 0 0) * inverse U * inverse V)) •
    (A • symMul n n + B • symMul m m + M • symMul a m + N • symMul b n +
      T • symMul n m - (c^2) • symMul a b)

def expected (o : Outlook D) : Ten R :=
  column o.rig.base.fst.u (fstV (o.rig.P false)) (fstV (o.rig.P true))
    (fstV (o.rig.a false)) (fstV (o.rig.a true))

variable [Epoch]

/-- Desired conclusion. Force `f` nominally costs zero, is given to
leading order by `expected` times the product of incoming readings,
and varies by the sum-of-shifts rule, all locally. -/
structure Report (e : ℝ) (o : Outlook D) (b s : Bool → R) (f : Ten R[ε]) : Prop where
  cost : (o.cost none).vec 0 (fstV f)
  nominal : (o.cost none).vec (-0.5 * Ep.l) (fstV f - (b false * b true) • expected o)
  variation : (o.cost none).vec (o.r - 0.8*e) (sndV f - (s false + s true) • fstV f)

end Weather
end Fifth.Canon

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
