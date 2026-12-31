module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.MatrixPacketOperations
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.WashStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Reel
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Shadow


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity
open Set Metric

/-! ## Sites and lanes

Coordinates relative to a physical origin. We will take the lane grid
spacing P cells and fine spacing P² cells; site spacing a dyadic
multiple of fine spacing.
-/

namespace Book

variable (p : Cell)

def offset (j : ℕ) : R3 :=
  WithLp.toLp 2 fun _ => p.h * p.P * j

def base (x : Site) : R3 :=
  WithLp.toLp 2 fun i => p.pitch * (x i)

def point (x : Place) : R3 :=
  base p x.site + offset p x.lane

theorem base_apply (x : Site) (i) : base p x i = p.pitch * (x i) := rfl

theorem offset_apply (j : ℕ) (i) : offset p j i = p.h * p.P * j := rfl

theorem point_apply (x : Place) (i) :
    point p x i = p.pitch * x.site i + p.h * p.P * x.lane := rfl

@[simp] theorem base_zero : base p 0 = 0 := by ext; simp [base_apply]

@[simp] theorem offset_zero : offset p 0 = 0 := by ext; simp [offset_apply]

theorem base_add (x y : Site) : base p (x + y) = base p x + base p y := by
  ext; simp [base_apply, mul_add]

end Book

/-! ## Cut units and profiles -/

namespace Caps

abbrev kit (c : Caps) := Wash.kit c.N
abbrev reg (c : Caps) := c.kit.toRegister

def fee (c : Caps) (E : ℝ) := c.Q⁻¹ * (c.cell E).unit

def Duties (c : Caps) : Set ℝ :=
  Icc (c.Q⁻¹ * c.V ^ (-10 : ℝ)) (c.Q⁻¹ * c.V ^ (10 : ℝ))

/-- Board at a book cut, with physical slot positions `x`. -/
def cut (c : Caps) (E : ℝ) {C : Type} (x : C → R3) : Board C :=
  (c.cell E).board x (c.fee E) (c.cell E).regRad

/-- Admissible profile on a cell: encodes a unit signal. -/
structure Canon (c : Caps) (E : ℝ) (f : VF) : Prop where
  packet : IsPacket (c.cell E).regRad f
  read : c.reg.read f = 1
  near : SupLe (f - c.reg.profile) E⁻¹

def Profiles (c : Caps) (E : ℝ) {C : Type} (f : C → VF) : Prop :=
  ∀ i, c.Canon E (f i)

end Caps

open SDK

namespace Book

/-- Cell array encoding signals `v` on profiles `f`. -/
def encode {C : Type} (f : C → VF) (v : C → ℂ) : C → VF :=
  fun i => v i • f i

/-- Score and outlet profiles for a book operation. -/
structure Tip (C : Type) where
  score : MotionSchedule
  profile : Env → C → VF

variable {C K : Type}

structure Mirror (c : Caps) (E : ℝ) (T : Tip C) : Prop where
  profiles {e} : c.Mild E T.score.I e → c.Profiles E (T.profile e)
  test_profile {m e} : TestEnv m T.score.I e →
    (∀ z ∈ disk, c.Mild E T.score.I (e z)) →
    ∀ i, TestVF m (fun z => T.profile (e z) i)

/-- Profile accuracy and heater budget; the outlet profiles used here
depend only on the environment. -/
structure Polished (c : Caps) (E : ℝ) (T : Tip C) : Prop extends Mirror c E T where
  heater {e k B} : c.Mild E T.score.I e →
    k ≤ c.depth → B ∈ Icc 1 c.high → Pace T.score.I k B e.w →
    ∀ i, Silky k 0.7 ((c.tax k) ^ 2 * B) (T.profile e i)

/-! ## Book instructions -/

/-- Error allowance on auxiliary gains. -/
def ε (E : ℝ) := E ^ (-0.015 : ℝ)

/-- Radius inflation in replay. -/
abbrev price (c : Caps) := c.u 1500

/-- Budget for the stamp in replay. -/
abbrev cost (c : Caps) := c.u 60000

/-- Signal bound at entry into a book instruction. -/
abbrev cap (c : Caps) := c.u 300

structure Tested (m : Mode) (G : ℂ → Gears C) (l : ℂ → C → ℂ) : Prop where
  idle (i) : Test m fun z => (G z).idle i
  arm (a i) : Test m fun z => (G z).arm a i
  factor (i) : Test m fun z => (G z).factor (l z) i

/-- Chamber subroutine with a specific score and gain semantics. As in `Step.eval`,
the gear data supply all auxiliary gains for all signal inputs. They may depend on
a proxy; in multiplication the multiplier also takes a light configuration (`l`).
Emission knows these lights but not the proxy. Neither needs to see the other signals. -/
structure Solver (C : Type) extends Tip C where
  gears : Env → (C → VF) → (ℝ → VF) → Gears C
  emission : Env → (C → VF) → (C → ℂ) → (ℝ → VF)

/-- A solution to one book opcode.

* Profiles, gains, emission: size and disk tests, also smoothness ("heater" prices)
  for emission and the profiles.
* When lights are consistent with the lit cells and the proxy matches, replay in
  chamber dynamics (tiny cuts), allowing even very large signals on the other cells.
  Matching is on the half-open interval `J`, though other hypotheses such as proxy
  bounds are on the closed interval `I`.
* We also record darkness: no emission or proxy dependency in dark opcodes. -/
structure Sound (c : Caps) (E : ℝ) (x : C → R3)
    (s : Step C) (D : Solver C) : Prop extends Polished c E D.toTip where
  gears {e f q} : c.Mild E D.score.I e → c.Profiles E f → c.Proxy D.score.I q →
    (D.gears e f q).Good (ε E)
  emission {e f l} : c.Mild E D.score.I e → c.Profiles E f →
    (∀ i, ‖l i‖ ≤ 2) →
    Radiant.Plain c E D.score e (D.emission e f l)
  pace {e f l k B} : c.Mild E D.score.I e → c.Profiles E f →
    (∀ i, ‖l i‖ ≤ 2) →
    k ≤ c.depth → B ∈ Icc 1 c.high → Pace D.score.I k B e.w →
    Pace D.score.I k ((c.tax k) ^ 10 * B) (D.emission e f l)
  test_gears {m e} {f : ℂ → C → VF} {q} {l : ℂ → C → ℂ} :
    TestEnv m D.score.I e → (∀ i, TestVF m (fun z => f z i)) →
    TestTape m D.score.I q → (∀ i, Test m (fun z => l z i)) →
    (∀ z ∈ disk, c.Mild E D.score.I (e z)) →
    (∀ z ∈ disk, c.Profiles E (f z)) →
    (∀ z ∈ disk, c.Proxy D.score.I (q z)) →
    (∀ z ∈ disk, ∀ i, ‖l z i‖ ≤ 2) →
    Tested m (fun z => D.gears (e z) (f z) (q z)) l
  test_emission {m e} {f : ℂ → C → VF} {l : ℂ → C → ℂ} :
    TestEnv m D.score.I e → (∀ i, TestVF m (fun z => f z i)) →
    (∀ i, Test m (fun z => l z i)) →
    (∀ z ∈ disk, c.Mild E D.score.I (e z)) →
    (∀ z ∈ disk, c.Profiles E (f z)) →
    (∀ z ∈ disk, ∀ i, ‖l z i‖ ≤ 2) →
    TestTape m univ (fun z => D.emission (e z) (f z) (l z))
  shadow {e f q l v} :
    c.Mild E D.score.I e → c.Profiles E f → c.Proxy D.score.I q →
    (∀ i, ‖l i‖ ≤ 2) →
    EqOn v l s.lit → (∀ i, ‖v i‖ ≤ cap c) →
    EqOn q (c.proxyOf (D.emission e f l)) D.score.J →
    Shadow c D.score (c.cut E x) (c.cut E x) e
      (encode f v) (encode (D.profile e) (s.eval (D.gears e f q) l v))
      (D.emission e f l) (price c) (cost c)
  dark : s.lit = ∅ → ∀ e f l, D.emission e f l = 0
  dark_gears : s.lit = ∅ → ∀ e f q, D.gears e f q = D.gears e f 0

/-! Budgets for the constituent steps of a book instruction. Includes whole
dark routes and arithmetic steps; caps leave clearance for large dark signals. -/
namespace Mid
abbrev price (c : Caps) := c.u 1200
abbrev cost (c : Caps) := c.u 55000
abbrev cap (c : Caps) := c.u 350
abbrev err (E : ℝ) := E ^ (-0.020 : ℝ)
end Mid

structure Keeper (C K : Type) extends Tip K where
  gain : Env → (C → VF) → K → ℂ

/-- Copy from arbitrary sources to the new layout, charging individual gains.
Shadow budget better than for one book operation (leaves room for e.g. copies
as part of paths through arithmetic). -/
structure Copies (c : Caps) (E : ℝ) (x : C → R3) (y : K → R3)
    (p : K → C) (D : Keeper C K) : Prop extends Polished c E D.toTip where
  gain {e f} : c.Mild E D.score.I e → c.Profiles E f →
    ∀ i, ‖D.gain e f i - 1‖ ≤ Mid.err E
  test_gain {m e} {f : ℂ → C → VF} :
    TestEnv m D.score.I e → (∀ i, TestVF m (fun z => f z i)) →
    (∀ z ∈ disk, c.Mild E D.score.I (e z)) →
    (∀ z ∈ disk, c.Profiles E (f z)) →
    ∀ i, Test m (fun z => D.gain (e z) (f z) i)
  shadow {e f v} :
    c.Mild E D.score.I e → c.Profiles E f → (∀ i, ‖v i‖ ≤ Mid.cap c) →
    Shadow c D.score (c.cut E x) (c.cut E y) e
      (encode f v) (encode (D.profile e) (fun i => D.gain e f i * v (p i)))
      0 (Mid.price c) (Mid.cost c)

/-- Keep the cells specified by `u`, with individual gains, and erase the rest. -/
abbrev Keeps (c : Caps) (E : ℝ) (x : C → R3) (u : K → C) := Copies c E x (x ∘ u) u

structure Reset (C : Type) extends Tip C where
  read : Env → C → VF → ℂ

/-- Scalarize: read a whole bank of packets by linear functionals, landing at a
scalar cut (up to a choice of fee). Entry radius `r`, fees `u` to `v`, gain target
`g`. Prices even better than for one book operation; the extra room is useful in
building those operations. -/
structure Resets (c : Caps) (E : ℝ) (x : C → R3)
    (u v r g : ℝ) (D : Reset C) : Prop extends Polished c E D.toTip where
  read {e f A} :
    c.Mild E D.score.I e → IsPacket r f → SupLe f A →
    ∀ i, ‖D.read e i f - g * c.reg.read f‖ ≤ E⁻¹ * A
  smul {e f} :
    c.Mild E D.score.I e → IsPacket r f →
    ∀ i (z : ℂ), D.read e i (z • f) = z * D.read e i f
  add {e f f'} :
    c.Mild E D.score.I e → IsPacket r f → IsPacket r f' →
    ∀ i, D.read e i (f + f') = D.read e i f + D.read e i f'
  test_read {m e f A} :
    TestEnv m D.score.I e → TestVF m f →
    (∀ z ∈ disk, c.Mild E D.score.I (e z)) →
    (∀ z ∈ disk, IsPacket r (f z)) → (∀ z ∈ disk, SupLe (f z) A) →
    ∀ i, Test m (fun z => D.read (e z) i (f z))
  shadow {e f} :
    c.Mild E D.score.I e → (∀ i, IsPacket r (f i)) → (∀ i, SupLe (f i) (c.u 500)) →
    Shadow c D.score
      ((c.cell E).board x u r) ((c.cell E).board x v (c.cell E).regRad) e
      f (encode (D.profile e) (fun i => D.read e i (f i)))
      0 (c.u 900) (c.u 49000)

/-! ## Licensing: what programs are always available? -/

/-- Time range for a low instruction (e.g. one setting of a dial). -/
abbrev Dial.times (c : Caps) := Icc ((c.N * c.N) ^ (-900 : ℝ)) (1 : ℝ)

/-- Time range for one book instruction. -/
def Length (c : Caps) (d : ℝ) := d ∈ Icc (c.N ^ (-100 : ℝ)) 1

/-- Charge to seats in `A`. -/
def Paid (c : Caps) (A : Set R3) (a b : ℝ) (S : MotionSchedule) :=
  S.a = a ∧ S.b = b ∧ S.Performs (c.seated A)

def locate (p : Cell) (z : R3) (slot : C → Place) (i : C) := z + point p (slot i)

/-- Optional broadcast (described by the source-selection map). -/
inductive Repeat (slot : C → Place) : (C → C) → Prop
  | refl : Repeat slot id
  | fan {A B : Type} [Addr A] [Addr B] {f : B → A} {x : A → C} {d : B → C} :
      (Step.broad f x d).Valid slot → Repeat slot (Function.extend d (x ∘ f) id)

/-- At this fixed layout one can run any valid book opcode. Duration and
opcode (including mix constants) are fixed before the program is issued; then
the subroutine and in particular its score are fixed before any environments, proxies
or signals are plugged in.

Also: keep a region (at most `n` books), optionally after a broadcast. -/
structure Stock (c : Caps) (E : ℝ) (A : Set R3)
    (x : C → R3) (n : ℕ) (slot : C → Place) : Prop where
  solve {a b} {s : Step C} :
    Length c (b - a) → s.Valid slot →
    ∃ D, Sound c E x s D ∧ Paid c A a b D.score
  copy {a b} {K : Type} [Fintype K] {u : K → C} {r : C → C} :
    Length c (b - a) → Function.Injective u → Regions n (range (slot ∘ u)) → Repeat slot r →
    ∃ D, Copies c E x (x ∘ u) (r ∘ u) D ∧ Paid c A a b D.score

theorem Stock.keep {c E A} {x : C → R3} {n slot} (h : Stock c E A x n slot)
    {a b} {K : Type} [Fintype K] {u : K → C} (ht : Length c (b - a))
    (hu : Function.Injective u) (hr : Regions n (range (slot ∘ u))) :
    ∃ D, Keeps c E x u D ∧ Paid c A a b D.score :=
  h.copy ht hu hr .refl

def Roomy (c : Caps) (E : ℝ) (A : Set R3) (z : R3) (w n : ℕ) :=
  ∀ {C : Type} [Fintype C] {slot : C → Place},
    Function.Injective slot → (∀ i, (slot i).Fits w n) →
    Stock c E A (locate (c.cell E) z slot) n slot

/-- Layout requirements. Physical cells on a shelf will be assigned according to
`locate`: places with sites of width `w`, lane count `n`, origin `z`. Leave room to
do routing and arithmetic; require also the dyadic refinement for slides. -/
structure Space (c : Caps) (l : Reel) (E : ℝ) (z : R3) (R : ℝ) (w n : ℕ) : Prop where
  allows : c.Allows E
  fits : l.Fits c z R
  refinement : ∃ m, (c.cell E).Refinement m
  large : 1 ≤ (c.cell E).pitch * 2 ^ w
  room : (c.cell E).pitch * 2 ^ w * (10 ^ 6 * l.m ^ 10) ≤ R
  lanes : (n : ℝ) ≤ c.M ^ (1e-12 : ℝ)

/-- Compiler license for a reel. Also supports reset on any bank that fits. -/
structure Workshop (c : Caps) (l : Reel) : Prop where
  books {E z R w n} :
    Space c l E z R w n →
    Roomy c E (closedBall z (l.seat R)) z w n
  reset {E z R a b u v r g} {C : Type} [Fintype C] {x : C → R3} :
    c.Allows E → l.Fits c z R →
    Bank (c.cell E) R x →
    Length c (b - a) → u ∈ c.Duties → v ∈ c.Duties →
    r ∈ Icc 1 (c.N ^ (0.5 : ℝ)) → |g| ≤ c.N →
    ∃ D, Resets c E (fun i => z + x i) u v r g D ∧
      Paid c (closedBall z (l.seat R)) a b D.score

class API : Prop where
  workshop : ForReels Workshop

end Book
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
