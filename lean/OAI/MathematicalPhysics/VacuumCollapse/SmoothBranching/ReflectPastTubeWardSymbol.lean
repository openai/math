module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardEngine

/-!
# Kinetic row algebra for tube continuation

Adapters to `CEFE.Wave`. All symbols are **real** here; complex extensions by
linearity. Quantitative versions appear separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ADS.Tube
open scoped Extensions.Matrix
open CEFE
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

namespace Sym
open scoped PolyFamily
open CEFE.Wave

/-! ## Rays and speed -/

def inside (m : Mat 4 4) (p : V 4) : V 4 :=
  raiseSlot (pull₁ m⁻¹ p)

def vec (m : Mat 4 4) (p : V 4) : V 4 := dualVec m p
def dotQ (m : Mat 4 4) (p q : V 4) := dot4 p (vec m q)

/-- Null-square current (density factor not included). -/
def pp (m : Mat 4 4) (p : V 4) : Current :=
  long4 (vec m p) (inside m p)

/-- For coframe variation f, the null-contraction metric variation / 2 -/
def sweep (m : Mat 4 4) (p : V 4) (f : Mat 4 4) : ℝ :=
  mdot (inside m p) (f *ᵥ vec m p)

/-- Normalized change in the eikonal equation -/
def speed (m : Mat 4 4) (p : V 4) (f : Mat 4 4) : ℝ :=
  sweep m p f / vec m p 0

def Light (m : Mat 4 4) (p : V 4) : Prop :=
  Thread m 0 ∧ p ≠ 0 ∧ quad m p = 0

def torsionSrc (m : Mat 4 4) (c : Pot) : Two (V 4) :=
  map₂ Prod.fst (kinetic (colegs m) c)

/-! ## Polar chart and complementary rows -/

/-- Polar data from coframe, optical covector, auxiliary transverse covector -/
def Prism := Mat 4 4 × V 4 × V 4
cefe_inst Prism as Mat 4 4 × V 4 × V 4

def Prism.m (d : Prism) := d.1
def Prism.p (d : Prism) := d.2.1
def Prism.v (d : Prism) := d.2.2

structure Bright (d : Prism) : Prop where
  light : Light d.m d.p
  transverse : dotQ d.m d.v d.p = 0
  spacelike : 0 < quad d.m d.v

def index (m : Mat 4 4) (p : V 4) : ℝ :=
  pull₁ m⁻¹ p 0

def direction (m : Mat 4 4) (p : V 4) : V 3 :=
  (index m p)⁻¹ • tail (inside m p)

def Prism.t (d : Prism) := index d.m d.p
def Prism.n (d : Prism) := direction d.m d.p

def horiz (d : Prism) : V 3 :=
  screen d.n (tail (inside d.m d.v))

def vert (d : Prism) : V 3 :=
  cross d.n (horiz d)

def plus (d : Prism) : Pol :=
  (quad d.m d.v)⁻¹ • (long3 (horiz d) (horiz d) - long3 (vert d) (vert d))

def times (d : Prism) : Pol :=
  (quad d.m d.v)⁻¹ • (long3 (horiz d) (vert d) + long3 (vert d) (horiz d))

def ket (d : Prism) (t : V 2) : Pol :=
  t 0 • plus d + t 1 • times d

def bra (d : Prism) (u : Pol) : V 2 :=
  fun i => dotPol (if i = 0 then plus d else times d) u / 2

/-- Test vector for a hard covector (euclidean choice; e.g. mixed waves) -/
def test (p : V 4) : V 4 :=
  (dot4 p p)⁻¹ • p

/-- Frame-time test vector (single family) -/
def test₀ (m : Mat 4 4) (p : V 4) : V 4 :=
  (index m p)⁻¹ • (fun i => m⁻¹ i 0)

/-- Lift the two TT amplitudes -/
def castTT (d : Prism) (t : V 2) : Pot :=
  waveA d.m d.t d.n (ket d t)

/-- Read TT amplitudes -/
def readTT (d : Prism) (a : Pot) : V 2 :=
  bra d (readWave d.m d.t d.n a)

/-- Normalized polarized cokernel row -/
def cok (d : Prism) (h : Tri HP) : V 2 :=
  (-(vec d.m d.p 0)⁻¹) • bra d (obstruction d.m d.n h)

/-- Off kernel of kinetic symbol -/
def offKer (d : Prism) (a : Pot) : Pot :=
  a - long4 d.p (contract4 (test₀ d.m d.p) a) - castTT d (readTT d a)

/-- Complementary row for null frequency -/
def cmp (d : Prism) (h : Tri HP) : Pot :=
  offKer d (nullSolve d.m d.t d.n h)

/-- Complementary row for mixed frequency -/
def cmpMix (m : Mat 4 4) (p : V 4) (h : Tri HP) : Pot :=
  let a := pole m p h
  (quad m p)⁻¹ • (a - long4 p (contract4 (test p) a))

/-- Current in H source (signs: `HJ I pp = -I.Ω • ...`) -/
def ppH (m : Mat 4 4) (p : V 4) : Tri HP :=
  fun i => (0, pp m p i)

/-- Aligned response to a null-square source. Here ζ is a frequency in the
span of d.p and d.v, nonzero but not necessarily away from the line of d.p. -/
def strike (d : Prism) (ζ : V 4) : Pot :=
  let s := test ζ
  let h := dot4 s d.p • d.v - dot4 s d.v • d.p
  let n := skew (inside d.m d.v) (inside d.m d.p)
  (-(quad d.m d.v * d.m.det)⁻¹) • long4 h n

def Kills (P : V 4) (a : LorAlg) : Prop :=
  a.act P = 0 ∧ a.dual.act P = 0

/-- Functional defining local amplitude of cross polarization.
For current J in span pp(ζ), one can extract by this time-time component. -/
def readPP (m : Mat 4 4) (p : V 4) (j : Current) : ℝ :=
  j 0 0 / pp m p 0 0

/-- Interior product with two-form -/
def ctr₂ {E : Type} [AddCommGroup E] [Module ℝ E] (v : V 4) (q : Two E) : Frm E :=
  fun i => contract4 v (fun j => q.get j i)

/-- Cartan contraction of the torsion source -/
def torso (m : Mat 4 4) (v : V 4) (c : Pot) :=
  legsMat (ctr₂ v (torsionSrc m c))

/-! ## Identities -/

class API : Prop where

  /- Elementary -/

  dot_test {p : V 4} (hp : p ≠ 0) :
    dot4 p (test p) = 1
  dot_test₀ {m : Mat 4 4} {p : V 4} (hp : Light m p) :
    dot4 p (test₀ m p) = 1
  index_ne {m : Mat 4 4} {p : V 4} (hp : Light m p) :
    index m p ≠ 0
  vec_time_ne {m : Mat 4 4} {p : V 4} (hp : Light m p) :
    vec m p 0 ≠ 0
  time_ne {m : Mat 4 4} {p : V 4} (hp : Light m p) :
    p 0 ≠ 0
  pp_time {m : Mat 4 4} {p : V 4} (hp : Light m p) :
    0 < pp m p 0 0
  dotQ_symm (m : Mat 4 4) (p r : V 4) :
    dotQ m p r = dotQ m r p
  dotQ_self (m : Mat 4 4) (p : V 4) :
    dotQ m p p = quad m p
  cross_pair {m : Mat 4 4} {p : V 4} (hp : Light m p) (t : ℝ) :
    readPP m p (t • pp m p) = t

  /- Polarization and complementary rows -/

  kin_castTT {d : Prism} (hd : Bright d) (t : V 2) :
    kin d.m d.p (castTT d t) = 0
  test_castTT {d : Prism} (hd : Bright d) (t : V 2) :
    contract4 (test₀ d.m d.p) (castTT d t) = 0

  read_castTT {d : Prism} (hd : Bright d) (t : V 2) :
    readTT d (castTT d t) = t
  read_long {d : Prism} (hd : Bright d) (z : LorAlg) :
    readTT d (long4 d.p z) = 0
  test_cmp {d : Prism} (hd : Bright d) (h : Tri HP) :
    contract4 (test₀ d.m d.p) (cmp d h) = 0
  read_cmp {d : Prism} (hd : Bright d) (h : Tri HP) :
    readTT d (cmp d h) = 0
  cmp_kin {d : Prism} (hd : Bright d) (a : Pot) :
    cmp d (kin d.m d.p a) = offKer d a
  cok_kin {d : Prism} (hd : Bright d) (a : Pot) :
    cok d (kin d.m d.p a) = 0
  kin_cmp {d : Prism} (hd : Bright d) {h : Tri HP}
      (hlo : lowSlot (colegs d.m) h = 0) (hc : contract4 d.p h = 0) :
    h = kin d.m d.p (cmp d h) -
      vec d.m d.p 0 • obstructLift d.m d.n (ket d (cok d h))
  test_cmpMix (m : Mat 4 4) {p : V 4} (hp : p ≠ 0) (h : Tri HP) :
    contract4 (test p) (cmpMix m p h) = 0
  cmpMix_kin {m : Mat 4 4} (hm : m.det ≠ 0) {p : V 4} (hp : quad m p ≠ 0) (a : Pot) :
    cmpMix m p (kin m p a) = a - long4 p (contract4 (test p) a)

  kin_cmpMix {m : Mat 4 4} (hm : m.det ≠ 0) {p : V 4} (hp : quad m p ≠ 0)
      {h : Tri HP} (hlo : lowSlot (colegs m) h = 0) (hc : contract4 p h = 0) :
    kin m p (cmpMix m p h) = h

  /- Transport of polarizations -/

  cok_angle {d : Prism} (hd : Bright d) {a : Pot}
      (ha : kin d.m d.p a = 0) (ζ : V 4) :
    cok d (kin d.m ζ a) =
      (dotQ d.m ζ d.p / vec d.m d.p 0) • readTT d a
  cok_speed {d : Prism} (hd : Bright d) {a : Pot}
      (ha : kin d.m d.p a = 0) (f : Mat 4 4) :
    cok d (kin f d.p a) = (-speed d.m d.p f) • readTT d a
  /-- Second-order reduced symbol on transverse covectors, symmetrized
  in the derivative slots. -/
  cok_dispersion {d : Prism} (hd : Bright d) {a : Pot}
      (ha : kin d.m d.p a = 0) {η ζ : V 4}
      (hη : dotQ d.m η d.p = 0) (hζ : dotQ d.m ζ d.p = 0) :
    cok d (kin d.m ζ (cmp d (kin d.m η a))) +
        cok d (kin d.m η (cmp d (kin d.m ζ a))) =
      (-dotQ d.m η ζ / vec d.m d.p 0) • readTT d a

  /- Null square source -/

  strike_kin {d : Prism} (hd : Bright d)
      {ζ : V 4} (hne : ζ ≠ 0) (s t : ℝ) (hζ : ζ = s • d.p + t • d.v) :
    kin d.m ζ (strike d ζ) = ppH d.m d.p

  pp_allowed {m : Mat 4 4} {p : V 4} (hp : Light m p) :
    lowSlot (colegs m) (ppH m p) = 0
  cok_pp {d : Prism} (hd : Bright d) :
    cok d (ppH d.m d.p) = 0
  strike_kills {d : Prism} (hd : Bright d) (ζ : V 4) (i : Fin 4) :
    Kills (inside d.m d.p) (strike d ζ i)
  pp_kills {m : Mat 4 4} {p : V 4} (hp : Light m p) (i : Fin 3) :
    Kills (inside m p) (readAt m (ppH m p) i)

  /- Current, torsion and speed -/

  JC_pp {m : Mat 4 4} {p : V 4} (hp : Light m p)
      {a c : Pot} (ha : kin m p a = 0) (hc : kin m p c = 0) :
    JC (colegs m) a c =
      readPP m p (JC (colegs m) a c) • pp m p
  flux_pos {m : Mat 4 4} {p : V 4} (hp : Light m p)
      {a : Pot} (ha : kin m p a = 0) (hx : wedgeK p a ≠ 0) :
    0 < m.det * waveCurrent (colegs m) a 0 0
  variation {m : Mat 4 4} {p : V 4} (hp : Light m p)
      {a c : Pot} (ha : kin m p a = 0) (hc : kin m p c = 0) (f : Mat 4 4) :
    pair13 a (kin f p c) =
      (sweep m p f * readPP m p (JC (colegs m) a c)) • inside m p

  wedge_torso {m : Mat 4 4} {p : V 4} {a : Pot}
      (ha : kin m p a = 0) {v : V 4} (hv : dot4 p v = 1) :
    wedgeK p (colegs (torso m v a)) = torsionSrc m a
  sweep_zero {m : Mat 4 4} {p : V 4} (hp : Light m p)
      {a : Pot} (ha : kin m p a = 0) {f : Mat 4 4}
      (s : ℝ) (hf : wedgeK p (colegs f) = s • torsionSrc m a) :
    sweep m p f = 0

poly_compile [
  inside, vec, dotQ, pp, sweep, speed, torsionSrc,
  Prism.m, Prism.p, Prism.v, index, direction, Prism.t, Prism.n, horiz, vert,
  plus, times, ket, bra, test, test₀, castTT, readTT, cok, offKer,
  cmp, cmpMix, ppH, strike, readPP, ctr₂, torso
]

end Sym
end ADS.Tube

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
