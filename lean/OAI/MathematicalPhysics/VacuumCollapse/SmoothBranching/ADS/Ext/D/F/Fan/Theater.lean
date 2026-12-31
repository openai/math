module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallChance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveIngress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Cleared layout for final splitting

ADS demit. Together with `Layout`, `Book` this gives the notation and
properties used from the layout step (ray geometry, eikonal fitting,
rank preparation and axial arithmetic) in running the station.

* `Theater`: completed layout, with an annulus and incoming cast,
  the meeting beams, and the carriers prepared for emission stations.
* `Ready` collects hypotheses used for the WKB calculation of the
  final splitting.
* `Prep`: provider interface, produces such a layout over the
  annulus and cast.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc E.Place T.Glide
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

/-- The prepared theater. -/
structure Theater extends Chance where
  C : Cast
  lam : K
  S : Stage C
  choir : Choir

namespace Theater

variable (t : Theater)

abbrev chance := t.toChance
abbrev l := t.C.lamp
abbrev unit := t.l.D
abbrev pane := t.C.pane
abbrev w := geo t.y
abbrev L := t.d.Ldiam

/-- Depth band. Use for layout geometry and angular and clock
Deck uniqueness. -/
def Band (q : K4) : Prop := |q 2| ≤ 2.9*t.L

/-! ## Patch coordinates -/

/-- Movement in depth and angle, allowing any change of fiber. -/
def Glimpse (q q' : K4) (p : ℝ) : Prop :=
  High (p + 2*t.db) (q' 2 - q 2) ∧ High (p + t.db) (q' 3 - q 3)

/-- Window as seen on the pocket. -/
abbrev window (r : t.C.Ray) := Glass.window t.db (t.C.eye r)

/-- Two-fiber increment in a Penrose chart. -/
def Lift (g : Glass) (T Z u z : K) : Prop :=
  g.stepT t.l u z = T ∧ g.stepZ t.l u z = Z

/-- Pocket and Penrose coordinates at pocket y transverse intercepts.
Transverse Penrose coordinates transported, including at fixed
fiber pocket coordinates (`slice`). -/
def slice (g : Glass) (T Z X s : K) : K4 :=
  let q := g.port ![0,0,X,s]
  ![T,Z,q 2,q 3]

/-- Common patch geometry, including auxiliary patches for empty-axial
waves. -/
structure Geometry (y : K) (g : Glass) : Prop extends g.Lit t.b t.w t.db t.l where
  eye_eq : g.y = y
  lift (T Z) : ∃ u z, t.Lift g T Z u z
  back_slide {q T Z u z} : q ∈ Glass.window t.db y → t.Lift g T Z u z →
    g.back (slide T Z q) = slide u z (g.back q)
  go {z z' p} : z ∈ Glass.patch → z' ∈ Glass.patch → 0 ≤ p →
    (t.Glimpse (g.port z) (g.port z') p ↔ High p (Glass.xs z' - Glass.xs z))
  drift_fiber {z z' p} : z ∈ Glass.patch → z' ∈ Glass.patch → 0 ≤ p →
    High p (z' - z) → High (p + 0.89*t.db) (g.port z' - g.port z)
  cost_back {q q' p} : q ∈ Glass.window t.db y → q' ∈ Glass.window t.db y → 0 ≤ p →
    High (p + 10*t.db) (q' - q) → High p (g.back q' - g.back q)
  slice_eq {z} : z ∈ Glass.patch →
    slice g (g.port z 0) (g.port z 1) (z 2) (z 3) = g.port z
  slice_into {T Z X s} : Price 0 X → Price 0 s →
    slice g T Z X s ∈ Glass.window t.db y ∧
      Glass.xs (g.back (slice g T Z X s)) = ![X, s]

  α : ExactPrice 0 g.α
  A : ExactPrice 0 g.A
  C : ExactPrice 0 g.C

  /-- Clock slips, including across the fan transaction slot-clock.
  Written for values; differentiation also gives a drive estimate. -/
  slip₁ {z} : z ∈ Glass.patch →
    Price (0.2*t.db)
      (t.l.χ (g.port z) - t.l.χ (Glass.center y) +
       t.l.L * g.A * (z 1 - t.l.τ^3 * z 0))
  slip₂ {z} : z ∈ Glass.patch →
    Price (0.2*t.db)
      (t.S.ν (g.port z) - t.S.ν (Glass.center y) -
       t.S.slope g * (z 1 - t.l.τ^3 * z 0 - t.S.speed g * z 3))
  exact_slope : ExactPrice (-hiss t.y) (t.S.slope g)
  exact_speed : ExactPrice (tilt t.y) (t.S.speed g)

/-- Bases. -/
structure Base : Prop where
  valid : t.chance.Valid
  cast : t.C.Clear t.y t.b t.mz t.lam t.w
  stage : t.S.Clear t.y t.b t.mz
  book : t.S.Book t.y
  geometry (y) : y ∈ Glass.eyes t.b → t.Geometry y (t.C.glass y)
  port : LiftsOn (fun a => (t.C.glass a.1).port a.2) (Glass.eyes t.b ×ˢ Glass.patch)
  port_ray : LiftsOn (fun a : t.C.Ray × K4 => (t.pane a.1).port a.2) {x | x.2 ∈ Glass.patch}
  back_ray : LiftsOn (fun a : t.C.Ray × K4 => (t.pane a.1).back a.2) {x | x.2 ∈ t.window x.1}
  unit_ray : Lifts (fun r => (t.pane r).unit t.b t.l)
  pos : 0 < t.unit
  exact_unit : ExactPrice t.db t.unit
  velocity : Lifts t.S.vz

/-! ## Ray location -/

/-- Readership frames, for excluding overlap on the angle and
first clock sheets. Use all the way to `3*L`. -/
def Reader (r : t.C.Ray) (ξ : K) (q : K4) (w : K) : Prop :=
  |ξ - t.C.slot r| ≤ (0.91 + 0.01*w) * pulse t.y ∧
  |q 3 - t.C.angle r (q 2)| ≤ (1+w) * K.sqrt t.S.ε * t.unit

/-- Second clock slot mask radius. -/
def ticket : K := mon (0.00015*t.db)

abbrev At := t.S.At t.y

structure Shift (ξ η ξ' η' : K) (q q' : K4) : Prop where
  xi : High (width t.y) (ξ' - ξ)
  eta : High (width₂ t.y) (η' - η)
  move : t.Glimpse q q' (width t.y)

/-- Rays are heard on their own sheets, and transaction slots are
also unique, modulo deck periods. -/
structure Separation : Prop where
  aperture {q r} : q ∈ t.window r → t.d.Ap t.b 550 (q 3)
  cast {q r ξ} : t.Band q → t.C.Lives t.y r ξ q → t.Reader r ξ q 0
  heard {q c ξ η} : t.Band q → t.At c ξ η q → t.Reader (t.S.ray c) ξ q 0
  slot {q c ξ η a} : t.At c ξ η q → t.S.atTx c = some a → Price (slit t.y) (η - t.S.slot a)
  angle_price {x} : |x| ≤ 2.9*t.L → ∀ r, Price t.db (t.C.angle r x - t.C.eye r)
  angle_lifts : LiftsOn (Function.uncurry t.C.angle) {p | |p.2| ≤ 3*t.L}
  unique {q r r' ξ u v} : t.Band q → IntK u → Turn v → t.Reader r ξ q 2 →
    t.Reader r' (ξ+u) (q+Pi.single 3 (t.b.a*v)) 2 → r=r' ∧ u=0 ∧ v=0
  window {q r ξ} : t.Band q → t.Reader r ξ q 2 → q ∈ t.window r
  slot_unique {a b v} : t.S.onRay a = t.S.onRay b → IntK v →
    |t.S.slot a - t.S.slot b + v| ≤ 4*t.ticket → a=b ∧ v=0
  shift {q q' ξ η ξ' η' c} : t.Band q → t.Shift ξ η ξ' η' q q' →
    t.At c ξ η q → t.At c ξ' η' q'
  shift_cast {q q' ξ ξ' r} : t.Band q → t.Shift ξ 0 ξ' 0 q q' →
    t.C.Lives t.y r ξ q → t.C.Lives t.y r ξ' q'
  site {q} : t.Band q → ∀ ξ η, t.S.Site t.y ξ η q

/-! ## Ruling geometry -/

/-- Old packet cross-section. -/
def Foot (r : t.C.Ray) (ξ u : K) : Prop :=
  (∀ e : ℝ, 0.81 < e → |ξ - t.C.slot r| ≤ K.real e * pulse t.y) ∧ Price (pinch t.y) u

def oldX (r : t.C.Ray) (u s : K) : K :=
  u + t.C.bias r + t.C.vx r * s

def newX (a : t.S.Tx) (i : Leg) (u s : K) : K :=
  u + t.S.core (t.S.onRay a) + t.S.vx a i * (s - t.S.meeting (t.S.onRay a))

/-- Old s interval on a line, for clearing support. -/
def step (r : t.C.Ray) (ξ u : K) : Set K :=
  {s |
    let p := ![0,0,t.oldX r u s,s]
    p ∈ Glass.patch ∧ t.fan.workX ((t.pane r).port p 2) ∧ t.S.Old t.y r ξ p}

/-- Pocket of a meeting. -/
def Huddle (r : t.C.Ray) (p : K4) : Prop :=
  p ∈ Glass.patch ∧ Price (loose t.y) (p 3 - t.S.meeting r) ∧
  Price (loose t.y) (p 2 - t.S.core r)

/-- Limits along ruling lines. The \(s\) intervals through old rays
are within `step`; compensation by the seal discrepancy is near
`meeting`. New footprints are only used above `-2 depth` and get
tapered again after taking primitives. -/
structure Ruling : Prop where
  meeting (r) : Price 0 (t.S.meeting r)
  core (r) : Price 0 (t.S.core r)
  lifts : Lifts t.S.meeting
  depth_pos : 0 < t.S.depth
  depth_small : t.S.depth < 1e-20 * t.L
  depth_exact : ExactPrice (2*t.db) t.S.depth
  travel (a i) : Price 0 (t.S.vx a i)
  delta (a i) : ExactPrice 0 (t.S.vx a i - t.C.vx (t.S.onRay a))

  step {r ξ u} : Set.OrdConnected (t.step r ξ u)
  hinge {r ξ u s} : t.Foot r ξ u → |s - t.S.meeting r| ≤ t.S.ε^3 →
    s ∈ t.step r ξ u
  small {a i p} : p ∈ Glass.patch → Price (loose t.y) (t.S.offset a i p) →
    (t.pane (t.S.onRay a)).port p 2 < 1e-20 * t.L
  close {r p} : t.Huddle r p →
    0.99*t.S.depth ≤ (t.pane r).port p 2 ∧
    (t.pane r).port p 2 ≤ 1.01*t.S.depth ∧ 0 < t.C.cross r p
  bounded {q r ξ} : t.Band q → t.Reader r ξ q 2 →
    let p := (t.pane r).back q
    |p 2| ≤ t.S.ε⁻¹ ∧ |p 3| ≤ t.S.ε⁻¹
  live_depth {c ξ η q} : t.At c ξ η q → -(3*t.S.depth) ≤ q 2

/-! ## Phases -/

abbrev phase := t.S.phase

/-- Angular frequency in the chart. -/
def energy (c : t.S.Clause) : K := 2*K.pi*(t.phase c).energy

def base (c : t.S.Clause) (q : K4) : K :=
  2*K.pi*(t.phase c).base ((t.pane (t.S.ray c)).back q)

def slow (c : t.S.Clause) : ℝ :=
  if (t.S.atTx c).isSome then fast t.y else old t.y

/-- Slope in a triangular frame. Allows a small *relative* error
and a better additive error through order h². Here `mult` is pitch
per axial index, converting a frequency to the coefficient of v₀
up to such relative error. -/
def mult (F : KMat 4 4) : K := t.l.h * 3 / (t.b.pocketUnit * F 1 1)

structure Carrier (c : t.S.Clause) : Prop where
  index : IntK (t.S.ax c)
  ax_low : Low (-0.97*t.slow c) (t.S.ax c)
  ax_price : Price (-1.03*t.slow c) (t.S.ax c)
  energy_low : Low (-0.99*t.slow c) (t.energy c)
  energy_price : Price (-1.01*t.slow c) (t.energy c)
  pos : 0 < t.energy c ↔ 0 < t.S.ax c
  lattice : (t.phase c).Lattice t.b t.l (t.pane (t.S.ray c)) t.y.time.inherited (t.S.ax c)
  twist : Price (-10*fast t.y) (t.phase c).k
  degree : (t.phase c).trans.totalDegree ≤ Design.c 33
  bounded {z} : z ∈ Glass.patch → Price 0 ((t.phase c).normalized z)
  slope {q F} : q ∈ t.window (t.S.ray c) → Lamp.Triad (t.b.gPocket q) F →
    ∃ b, Price (0.59*t.db) (b-1) ∧
      ∀ {v}, Price 0 v →
        Price (0.89*t.db)
          (t.mult F / t.S.ax c * difZ (t.base c) q (F *ᵥ v) -
            b*(v 0 + t.l.h * v 1 - t.l.k * v 3))

/-- Old momentum when a chord charge is aligned along a leg,
after subtracting that multiple. -/
structure Overtone (r : t.C.Ray) (p : Phase) : Prop where
  low : Low (-0.99*old t.y) (2*K.pi*p.energy)
  price : Price (-1.01*old t.y) (2*K.pi*p.energy)
  plane : p.Plane t.b t.l (t.pane r) (0.001*t.db) (t.C.vz r) (t.C.vx r)
  twist : Price (-10*old t.y) p.k

structure Sound : Prop where
  carrier (c) : t.Carrier c
  old {c} : t.S.atTx c = none → t.Overtone (t.S.ray c) (t.phase c)
  new {c a i n} : t.S.Along c a i n → ¬ t.S.Pure c a i n →
    t.Overtone (t.S.ray c) (t.phase c - n • t.S.wave a i)
  chord {c a} : t.S.atTx c = some a → ∀ z ∈ Glass.patch,
    Price (Stage.newFee t.y)
      ((2*K.pi / t.S.scale (t.S.ray c)) • (t.phase c).cov z -
        t.S.chord a (t.S.key c))
  mixed {c} : t.S.Mixed c → ∀ z ∈ Glass.patch,
    let k := (t.phase c).normalized z
    ExactPrice 0 (k ⬝ᵥ (((t.pane (t.S.ray c)).metric t.b t.l z)⁻¹ *ᵥ k))
  yaw (r) : ExactPrice (tilt t.y) (t.S.yaw r)

  screen (i) : Lifts (fun r => Stage.screen t.C r i)
  mix : Lifts t.S.mix

/-! ## Fractions leaving -/

/-- Carrying outward. -/
structure Out : Prop where
  external : t.choir.External t.chance
  pitch {i u z F v} : u ∈ t.chance.box →
    let f := t.choir.front i
    f.Outer t.chance (t.chance.slot z u) →
    Lamp.Triad (t.b.gPocket u) F → Price 0 v →
    Price (0.3*t.db)
      (t.mult F / f.freq * difZ (f.phase t.chance 0) u (F *ᵥ v) - (v 0 - v 3))
  exit {c ξ η q} : t.At c ξ η q → (q 2) ≤ 0.1 * t.S.depth →
    ∃ a i n, t.S.Pure c a i n
  voice {c a i n} : t.S.Pure c a i n →
    ∃ j m k, (m = n ∨ m = -n) ∧ Price 0 (k : K) ∧
      let f := t.choir.front j
      t.S.ax c = m * f.freq ∧
      ∀ {ξ η q}, IntK (ξ - t.l.χ q) → IntK (η - t.S.ν q) →
      Price (0.269*t.ω) (q 2) → t.At c ξ η q →
      f.Inner t.chance (t.chance.slot 0 q) ∧
      KC.wave ((t.phase c).value t.l (t.pane (t.S.ray c)) ξ q) =
        KC.phase (m * f.phase t.chance 0 q) * KC.wave (k*ξ)

/-- The completed geometry. -/
structure Ready : Prop extends t.Base where
  separation : t.Separation
  ruling : t.Ruling
  sound : t.Sound
  out : t.Out

end Theater

/-- Provider: build a cleared theater on top of the cast and exit. -/
class Prep [Request] [Design] [Forecast] [Block] : Prop where
  prepare [Zoom] {p : Chance} {C : Cast} {lam} :
    p.Valid → C.Clear p.y p.b p.mz lam (geo p.y) →
    ∃ S choir, Theater.Ready ⟨p,C,lam,S,choir⟩

section
omit [Request] [Design] [Forecast]

/-! ## Phase calculus -/

namespace Phase
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

open MvPolynomial

private def zPoly (f : Glass.XS K) (p : K4) := eval (Glass.xs p) f

private theorem hol_poly (f : Glass.XS K) :
    Hol (zPoly f) Set.univ := by
  induction f using MvPolynomial.induction_on with
  | C => unfold zPoly; simp; exact .const _
  | add f g hf hg =>
    have e : zPoly (f+g) = fun p => zPoly f p + zPoly g p := funext fun p => map_add ..
    rw [e]
    exact hf.add hg
  | mul_X f i hf =>
    have e : zPoly (f*X i) = fun p => zPoly f p * Glass.xs p i := by
      ext p
      simp [zPoly]
    rw [e]
    refine hf.mul ?_
    fin_cases i <;> simp [Glass.xs] <;> zmove

private theorem fix_deriv {p v : K4} {f : K4 → K} {a b} (h : HasDifZ f p v a) (e : b = a) :
    HasDifZ f p v b := e.symm ▸ h

private theorem comp (q v : K4) (i) : HasDifZ (fun x => x i) q v (v i) :=
  @HasDifZ.apply _ _ _ _ q v _ (fun _ : Fin 4 => K) _ _ _ _ _ .id i

private theorem diff_poly (p v : K4) (f : Glass.XS K) :
    HasDifZ (zPoly f) p v
      (eval (Glass.xs p) (pderiv 0 f)*v 2 + eval (Glass.xs p) (pderiv 1 f)*v 3) := by
  induction f using MvPolynomial.induction_on with
  | C =>
    unfold zPoly
    simp
    exact HasDifZ.const _
  | add f g hf hg =>
    have e : zPoly (f+g) = fun p => zPoly f p + zPoly g p := funext fun p => map_add ..
    rw [e]
    refine fix_deriv (hf.add hg) ?_
    simp only [map_add]
    ring
  | mul_X f i hf =>
    have e : zPoly (f*X i) = fun p => zPoly f p * Glass.xs p i := by
      ext p
      simp [zPoly]
    rw [e]
    have h : HasDifZ (fun p => Glass.xs p i) p v (Glass.xs v i) := by
      fin_cases i <;> simp [Glass.xs] <;> exact comp p v _
    refine fix_deriv (hf.mul h) ?_
    fin_cases i <;> simp [zPoly, pderiv_X, Glass.xs] <;> ring

theorem hol_base (p : Phase) : Hol p.base Set.univ := by
  refine Hol.add ?_ (hol_poly p.trans)
  zmove

theorem diff_base (p : Phase) (q v : K4) : HasDifZ p.base q v (p.cov q ⬝ᵥ v) := by
  refine fix_deriv
    ((((HasDifZ.const p.energy).mul (comp q v 0)).add
      ((HasDifZ.const p.z).mul (comp q v 1))).add (diff_poly q v p.trans)) ?_
  simp [cov, dotProduct, Fin.sum_univ_four, add_assoc]

theorem hol_cov (p : Phase) : Hol p.cov Set.univ := by
  unfold cov
  change Hol (fun q => ![p.energy,p.z,zPoly _ q,zPoly _ q]) _
  zmove [hol_poly]
  all_goals zside

variable {A R : Type} [Reps A R]

private theorem lifts_poly {p : A → Glass.XS K} (d : ℕ)
    (l : ∀ v, Lifts (fun a => (p a).coeff v))
    (h : ∀ a m, (p a).coeff m ≠ 0 → ∀ i, m i ≤ d) :
    Lifts (fun x : A × K4 => eval (Glass.xs x.2) (p x.1)) := by
  let e : (Fin 2 → Fin (d+1)) → Fin 2 →₀ ℕ :=
    fun m => Finsupp.equivFunOnFinite.symm (fun i => m i)
  let s := Finset.univ.image e
  have sub (a) : (p a).support ⊆ s := by
    intro m hm
    apply Finset.mem_image.mpr
    exact ⟨fun i => ⟨m i, Nat.lt_succ_of_le (h _ _ (mem_support_iff.mp hm) i)⟩,
      Finset.mem_univ _, Finsupp.equivFunOnFinite.symm_apply_apply _⟩
  have eqp (a X) :
      eval X (p a) = ∑ m ∈ s, (p a).coeff m * (X 0 ^ m 0 * X 1 ^ m 1) := by
    rw [eval_eq']
    refine (Finset.sum_subset (sub a) ?_).trans ?_
    · intro m _ hm
      rw [notMem_support_iff.mp hm, zero_mul]
    · simp only [Fin.prod_univ_two]
  simp_rw [eqp]
  simp [Glass.xs]
  zmove [l]
  zside

theorem Public.base {p : A → Phase} (h : Public p) {d : ℕ}
    (b : ∀ a, (p a).trans.totalDegree ≤ d) :
    Lifts (fun x : A × K4 => (p x.1).base x.2) := by
  have poly := lifts_poly d h.trans fun a _ m i =>
    degreeOf_le_iff.mp ((degreeOf_le_totalDegree _ i).trans (b a)) _ (mem_support_iff.mpr m)
  unfold Phase.base
  zmove [h.energy, h.z, poly]
  zside

theorem Public.cov {p : A → Phase} (h : Public p) {d : ℕ}
    (b : ∀ a, (p a).trans.totalDegree ≤ d) :
    Lifts (fun x : A × K4 => (p x.1).cov x.2) := by
  have poly (i : Fin 2) :
      Lifts (fun x : A × K4 => eval (Glass.xs x.2) (pderiv i (p x.1).trans)) := by
    refine lifts_poly (p := fun a => pderiv i (p a).trans) d ?_ ?_
    · simp only [coeff_pderiv]
      zmove [h.trans]
    · intro a m hm j
      rw [coeff_pderiv] at hm
      refine (Nat.le_add_right _ _).trans (degreeOf_le_iff.mp
        ((degreeOf_le_totalDegree _ j).trans (b a)) _ (mem_support_iff.mpr (left_ne_zero_of_mul hm)))
  unfold Phase.cov
  zmove [h.energy, h.z, poly]
  zside

theorem base_slide (p : Phase) (u z : K) (q : K4) :
    p.base (slide u z q) = p.base q + p.energy * u + p.z * z := by
  simp [base, Glass.xs, slide]
  ring

end Phase
end

namespace Theater

variable {t : Theater}

theorem Base.ray (h : t.Base) (r) :
    t.Geometry (t.C.eye r) (t.pane r) := h.geometry _ (h.cast.eye r)

theorem Geometry.value_slide {y g} (hg : t.Geometry y g) (hl : t.l.Clear t.b t.w t.db)
    {p : Phase} {freq ax : K} (h : p.Carrier t.b t.l g freq ax) (ξ T Z : K)
    {q} (hq : q ∈ Glass.window t.db y) :
    p.value t.l g ξ (slide T Z q) =
      p.value t.l g ξ q +
        (freq * (T * t.b.pocketUnit * t.b.red) + ax * (Z * t.b.pocketUnit / 3)) / (2*K.pi) := by
  obtain ⟨u,z,e⟩ := hg.lift T Z
  have f := h u z
  rw [e.1,e.2] at f
  rw [Phase.value,Phase.value,hg.back_slide hq e,Phase.base_slide]
  unfold Lamp.χ
  rw [hl.slide_eq, add_assoc _ (_*u), f]
  ring

end Theater

namespace Phase

omit [Request] [Design] [Forecast]

@[simp] theorem base_zero (q) : base 0 q = 0 := by
  unfold base
  change 0 * _ + 0 * _ + MvPolynomial.eval _ 0 = _
  simp

@[simp] theorem base_add (p p' : Phase) (q) : (p+p').base q = p.base q + p'.base q := by
  unfold base
  change (_ + _) * _ + (_ + _) * _ + MvPolynomial.eval _ (p.trans + p'.trans) = _
  rw [add_mul, add_mul, map_add]
  abel

@[simp] theorem cov_zero (q) : cov 0 q = 0 := by
  unfold cov
  change ![0,0,MvPolynomial.eval _ (MvPolynomial.pderiv _ 0),
    MvPolynomial.eval _ (MvPolynomial.pderiv _ 0)] = _
  simp

@[simp] theorem cov_add (p p' : Phase) (q) : (p+p').cov q = p.cov q + p'.cov q := by
  unfold cov
  change ![p.energy + p'.energy, p.z + p'.z,
    MvPolynomial.eval _ (MvPolynomial.pderiv _ (p.trans+p'.trans)),
    MvPolynomial.eval _ (MvPolynomial.pderiv _ (p.trans+p'.trans))] = _
  ext i
  fin_cases i <;> simp

def baseHom (q : K4) : Phase →+ K := ⟨⟨fun p => p.base q,base_zero _⟩,fun _ _ => base_add ..⟩

def covHom (q : K4) : Phase →+ K4 := ⟨⟨fun p => p.cov q,cov_zero _⟩,fun _ _ => cov_add ..⟩

def energyHom : Phase →+ K := ⟨⟨energy,rfl⟩,fun _ _ => rfl⟩
def axialHom : Phase →+ K := ⟨⟨z,rfl⟩,fun _ _ => rfl⟩
def kHom : Phase →+ K := ⟨⟨k,rfl⟩,fun _ _ => rfl⟩
def transHom : Phase →+ Glass.XS K := ⟨⟨trans,rfl⟩,fun _ _ => rfl⟩

end Phase

/-! ## Crossings -/

namespace Theater

/-- Transversality at the meeting for offsets. -/
structure Cutting (t : Theater) : Prop where
  vx (r) : Price 0 (t.C.vx r)
  travel (a i) : Price 0 (t.S.vx a i)
  delta (a i) : ExactPrice 0 (t.S.vx a i - t.C.vx (t.S.onRay a))
  distinct (a) {i j} : i ≠ j → ExactPrice 0 (t.S.vx a i - t.S.vx a j)

theorem Ready.cutting {t : Theater} (h : t.Ready) : t.Cutting :=
  ⟨h.cast.vx,h.ruling.travel,h.ruling.delta,fun a => h.stage.chart.distinct a _ _⟩

/-- Price of meeting offsets, no patch condition. -/
def Near (t : Theater) (r : t.C.Ray) (b : ℝ) (p : K4) :=
  Price b (p 3 - t.S.meeting r) ∧ Price b (p 2 - t.S.core r)

variable {t : Theater} {r : t.C.Ray} {a : t.S.Tx} {i j : Leg} {p : K4} {b : ℝ}

theorem Near.mono {b'} (n : t.Near r b p) (e : b' ≤ b) : t.Near r b' p :=
  ⟨n.1.mono e, n.2.mono e⟩

theorem old_eq : t.C.offset r p =
    p 2 - t.S.core r - t.C.vx r * (p 3 - t.S.meeting r) := by
  rw [Cast.offset,Stage.core,mul_sub]
  abel

theorem Near.patch (n : t.Near r b p) (d : 0 ≤ b)
    (m : Price 0 (t.S.meeting r)) (k : Price 0 (t.S.core r)) : p ∈ Glass.patch :=
  ⟨by simpa using (n.mono d).2.add k, by simpa using (n.mono d).1.add m⟩

theorem Ready.huddle (h : t.Ready) (n : t.Near r (loose t.y) p) : t.Huddle r p :=
  ⟨n.patch (by
      have := t.y.f_pos
      unfold loose pinch
      positivity) (h.ruling.meeting _) (h.ruling.core _), n⟩

namespace Cutting

private theorem solve {v w : K}
    (ev : Price b (p 2 - t.S.core r - v * (p 3 - t.S.meeting r)))
    (ew : Price b (p 2 - t.S.core r - w * (p 3 - t.S.meeting r)))
    (d : ExactPrice 0 (v-w)) (z : Price 0 v) : t.Near r b p := by
  have u := (ew.sub ev).div d.2
  rw [sub_sub_sub_cancel_left, ← sub_mul, mul_div_cancel_left₀ _ d.ne_zero,sub_zero] at u
  have x := ev.add (zero_add b ▸ z.mul u)
  rw [sub_add_cancel] at x
  exact ⟨u,x⟩

variable (h : t.Cutting)
include h

theorem pair (ei : Price b (t.S.offset a i p))
    (ej : Price b (t.S.offset a j p)) (e : i ≠ j) : t.Near (t.S.onRay a) b p :=
  solve ei ej (h.distinct a e) (h.travel _ _)

theorem both (ei : Price b (t.S.offset a i p))
    (e : Price b (t.C.offset (t.S.onRay a) p)) : t.Near (t.S.onRay a) b p := by
  rw [old_eq] at e
  exact solve ei e (h.delta _ _) (h.travel _ _)

theorem old (n : t.Near r b p) : Price b (t.C.offset r p) := by
  rw [old_eq]
  exact n.2.sub (zero_add b ▸ (h.vx _).mul n.1)

theorem new (n : t.Near (t.S.onRay a) b p) (i) : Price b (t.S.offset a i p) :=
  n.2.sub (zero_add b ▸ (h.travel _ _).mul n.1)

end Cutting

end Theater

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
