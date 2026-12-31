module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalRows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Solving a membrane in profile coordinates

Reflecting proof; actual versus leading single-cell profiles (ADS hcell).

* `Meter`: bookkeeping and envelopes for the perturbation argument.
  We seek corrections of roughly price D in sup, and L for one derivative
  in longitude (we can run into singularities of the external field).
  Besides frequency and velocity costs we have to consider how close we are
  to vertical, and also track helicity differences.
* `Seat.Head`: hypotheses of geometry, bounds (`Seat.Sturdy`) and leading
  solution estimates. Also variants for lifts, analytic families.
* `SolTheory`: solving the **true** profile system. We obtain the solution
  (`Seat.solve`) and linearized inverse, with estimates for both,
  liftability for families and results for analytic families.
  There's also a setting (`full = false`) where one needn't yet solve for
  all slopes.
* Utility lemmas about meters and envelopes (e.g. linear operations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

section
variable [Request] [Design]

/-- Envelope parameters (*exponents*, not values in K). -/
@[ext (iff := false)] structure Meter where
  primary : Bool
  /-- Basic aperture. -/
  r : ℝ
  /-- Satellite aperture. -/
  sat : ℝ
  /-- Cost of large velocity. -/
  k : ℝ
  /-- Price of a basic correction. -/
  D : ℝ
  /-- Price of its longitude derivative. -/
  L : ℝ

namespace Meter

section
variable (M : Meter)

/-- Bandwidth window size scale. -/
def a : ℝ := if M.primary then a₀ else a₁

/-- Room for strict contraction, and for reparametrizing. -/
abbrev H : ℝ := M.a * c 19

/-- Loss scale. Zero in tight primary estimates. -/
def m (p : ℝ) : ℝ := if M.primary = true ∧ p = M.r then 0 else M.a

/-- Inclination discount in D. -/
abbrev sig : ℝ := M.D - (M.r - M.k)

/-- Beyond linear tilt. -/
abbrev R : ℝ := min M.r (M.D + 2000 * M.H)

/-- Inversion aperture. -/
abbrev Width (p : ℝ) : Prop := M.r ≤ p ∧ p ≤ auxTop

end

def preset : Meter :=
  ⟨true, 1 - a₀, 1 - a₀, 0, 1 - a₀, 1 - a₀⟩

structure Good (M : Meter) : Prop where
  primary : M.primary = true → M = preset
  ord : M.primary = false → 1 ≤ M.r ∧ M.Width M.sat
  budget :
    0 ≤ M.k ∧
    M.r - M.k ≤ M.D ∧
    M.D ≤ M.r ∧
    M.sig + 10000 * M.H ≤ M.L ∧
    M.L ≤ M.D

theorem preset_good : preset.Good where
  primary _ := rfl
  ord h := by simp [preset] at h
  budget := by simp [sig, H, a, preset]; price []

variable {M : Meter} {p : ℝ}

theorem a_cost (M : Meter) : a₁ ≤ M.a ∧ M.a ≤ a₀ := by
  unfold a
  split <;> price []

theorem H_pos (M : Meter) : 0 < M.H := by price [M.a_cost]

theorem m_cost (M : Meter) (p : ℝ) : 0 ≤ M.m p ∧ M.m p ≤ M.a := by
  unfold m
  split <;> price [M.a_cost]

theorem m_min (M : Meter) (p : ℝ) : M.m M.r ≤ M.m p := by
  cases h : M.primary
  · simp [m, h]
  · rw [show M.m M.r = 0 from ite_eq_left ⟨h, rfl⟩]
    exact (M.m_cost _).1

theorem m_primary (h : M.primary = true) : M.m M.r = 0 := ite_eq_left ⟨h, rfl⟩

theorem m_ord (h : M.primary = false) (p : ℝ) : M.m p = a₁ := by simp [m, h, a]

theorem Good.range (h : M.Good) :
    1 - M.a ≤ M.r ∧ M.Width M.sat := by
  cases hp : M.primary
  · price [h.ord hp, M.a_cost]
  · rw [h.primary hp]
    simp only [a, preset, Width, ↓reduceIte]
    price []

theorem Good.r (h : M.Good) : M.Width M.r :=
  ⟨le_rfl, h.range.2.1.trans h.range.2.2⟩

theorem Good.sat (h : M.Good) : M.Width M.sat := h.range.2

theorem Good.top (h : M.Good) : M.Width auxTop := ⟨h.r.2, le_rfl⟩

theorem Good.span (h : M.Good) (hp : M.Width p) :
    max p M.sat ≤ M.r + 2 * M.m p := by
  unfold m
  split
  · next e =>
      rw [e.2, h.primary e.1]
      simp [preset]
  · price [hp, h.range, M.a_cost]

/-- Summary for linear inequality calculations. -/
theorem Good.ledger (h : M.Good) :
    0 < M.a ∧ 10000 * M.a ≤ M.H ∧ 10000 * M.H ≤ 1 ∧
    1 - M.a ≤ M.r ∧ M.r ≤ 1 + M.a ∧
    M.sig = M.D - (M.r - M.k) ∧
    0 ≤ M.k ∧ M.r - M.k ≤ M.D ∧ M.D ≤ M.r ∧
    M.sig + 10000 * M.H ≤ M.L ∧ M.L ≤ M.D := by
  refine ⟨?_, ?_, ?_, h.range.1, ?_, rfl, h.budget⟩
  · price [M.a_cost]
  · price [M.a_cost]
  · price [M.a_cost]
  · price [M.a_cost, h.r]

/-- Allowed loss, leading estimates. -/
abbrev fee (M : Meter) (p : ℝ) := M.m p * c 16

/-- Allowed loss, perturbation conclusions. -/
abbrev toll (M : Meter) (p : ℝ) := M.m p * c 18

theorem losses (M : Meter) (p : ℝ) :
    0 ≤ M.m p ∧ 10000 * M.m p ≤ M.fee p ∧
    10000 * M.fee p ≤ M.toll p ∧ 1000000 * M.toll p ≤ M.H :=
  ⟨(M.m_cost _).1, by price [M.m_cost p],
    by price [M.m_cost p], by price [M.m_cost p]⟩

end Meter
end

/-- Price of one derivative (typically along longitude).
Including differentiability makes this convenient for linear operations. -/
structure Speed [Zoom] {A : Type} [Sub A] [SMul K A] [Prices A]
    (q : ℝ) (u : K → A) : Prop where
  hasDifZ (ψ) : HasDifZ u ψ 1 (difZ u ψ 1)
  price (ψ) : Price q (difZ u ψ 1)

/-- Difference between the two helicities. -/
def helDiff {I A : Type} [Sub A] (g : I → Fin 2 → A) : I → A :=
  fun i => g i 1 - g i 0

section
variable [Request] [Design] [Block] [Loom]

namespace Meter

variable (M : Meter)

/-- Basic solution sizes. In particular the frequency is more
tightly controlled, as necessitated by the big velocity term
in the stationarity equation. -/
structure Light (q : ℝ) (z : Vars) : Prop where
  price : Price q z
  m : Price (q + M.k) z.m
  f : Price (q + M.k) z.f

/-- Basic row sizes. Energy constraint given the same weight as mass. -/
structure Load (q : ℝ) (y : Vars) : Prop where
  price : Price q y
  nu : Price (q + M.k) y.nu

/-- Including derivative control on carriers. -/
structure Bright (q : ℝ) (z : Vars) : Prop extends Light M q z where
  dm (i j) : Speed (q + M.k) (z.m i j)
  df (i j) : Speed (q + M.k) (z.f i j)
  du (i j x) : Speed q (fun ψ => z.u i j ψ x)

structure Clear (q : ℝ) (y : Vars) : Prop extends Load M q y where
  dm (i j) : Speed q (y.m i j)
  df (i j) : Speed q (y.f i j)
  du (i j x) : Speed q (fun ψ => y.u i j ψ x)

/-- Perturbation ball. Note the strong spin target on the frequency.
We aim to fold spin-dependent phases even into non-resonance
error estimates; for this price 2r would already be comfortable. -/
structure Ball (q : ℝ) (z : Vars) : Prop where
  light : M.Light (q + M.D) z
  bright : M.Bright (q + M.L) z
  harm : Price (q + 2 * M.r) z.harm
  spin_m : Price (q + (M.r + M.k)) (helDiff z.m)
  spin_f : Price (q + (M.r + M.D + M.k - 6 * M.H)) (helDiff z.f)
  spin_u : Price (q + M.r) (helDiff z.u)

/-- Perturbation box in row space. -/
structure Box (q : ℝ) (y : Vars) : Prop where
  load : M.Load (q + M.D) y
  clear : M.Clear (q + M.L) y
  harm : Price (q + 2 * M.r) y.harm
  spin_m : Price (q + (M.r + M.D - 6 * M.H)) (helDiff y.m)
  spin_f : Price (q + M.r) (helDiff y.f)
  spin_u : Price (q + M.r) (helDiff y.u)

end Meter

open Pack

/-- Control of the external field in body coordinates, including
the displacement from studying the equator at shear longitude ψ
to evaluating the field at a nearby sky point. We use aperture
`r-4n` for such displacements. -/
structure Meter.Edge (M : Meter) (W : KS2 → K) : Prop where
  price : Price 0 W
  equator : ∀ ψ, Price 0 (difZ (fun t => W (lon 1 t 0)) ψ 1)
  shift {n : ℝ} : n = M.a ∨ n = M.m M.r →
    ∀ {d z}, Price (M.r - 4 * n) (d, z) →
    let f ψ := W (lon 1 (ψ + d) z) - W (lon 1 ψ 0)
    Price (M.r - n * c 12) f ∧
    ∀ ψ, Price (M.L - n * c 12) (difZ f ψ 1)

namespace Seat

variable (s : Seat) (M : Meter)

/-- Geometry and base-state bounds. In the near-vertical case
note the additional smallness `sig` of longitude derivatives. -/
structure Sturdy : Prop extends s.Sound M.primary M.r M.sat where
  good : M.Good
  rest : M.primary = true → s.Rest
  b : Price 0 s.base.b
  axial : Price (-M.k) (s.w 2)
  tilt : Price (M.D - M.r) (s.w 0, s.w 1)
  edge : M.Edge s.W
  parity (i) : ∃ b : K, b ^ 2 = 1 ∧ ∀ j ψ y,
      s.base.u i j ψ (-y) = b • s.base.u i j ψ y
  slow (i j ψ) :
    Price (M.sig - M.m M.r * c 12)
      (difZ (s.base.m i j) ψ 1, difZ (s.base.f i j) ψ 1,
        fun y => difZ (fun t => s.base.u i j t y) ψ 1)

/-- Leading term induced by transverse rotation in the equations.
On a parity eigenstate it's across the state. Each species gets
such a term; we can't generally capture them all with the pin columns. -/
def tilt : Vars :=
  { (0 : Vars) with
    u := fun i j ψ =>
      let a := s.bowl s.base i j
      let q k := pinLead |a.β| a.sign (a.D ψ) ψ k (s.base.u i j ψ)
      (s.ell * a.β) • (s.w 1 • q 2 - s.w 0 • q 3) }

end Seat

/-! ## Input: estimates in the leading problem -/

/-- Which problems need to be solved. In a preliminary construction
for the primary (`full` false), stick to the rest sector at tight width.
This avoids a nondegeneracy check which we can perform a posteriori. -/
structure Meter.Use (M : Meter) (full : Bool) (p : ℝ) (lock rest : Bool) : Prop where
  width : M.Width p
  lock_le : lock ≤ !M.primary
  rest_le : rest ≤ M.primary
  first : full = false → M.primary = true → rest = true ∧ p = M.r

namespace Seat

variable (s : Seat) (M : Meter)

abbrev Pool (p : ℝ) (rest : Bool) (z : Vars) : Prop :=
  (s.venue M.r M.sat p).Fit z ∧ (rest = true → z.Rest)

/-- Also varying the occupation in one problem. -/
structure Splash (p : ℝ) (lock : Bool) (lam : K) : Prop where
  val : Price (M.D - M.H) lam
  on : lam ≠ 0 → M.primary = false ∧ s.Active 0 ∧ p = auxTop ∧ lock = false

/-- Nonlinear residual in the leading problem. -/
def rem (lock : Bool) (lam : K) (z : Vars) : Vars :=
  s.j lock lam z - s.jac lock z - lam • s.jdose

section

variable (p : ℝ) (lock rest : Bool)
local notation "V" => s.Pool M p rest

/-- Leading estimates, fixed width. -/
structure Kernel : Prop where
  jac_pool {z} : V z → V (s.jac lock z)
  jac_add {z z'} : V z → V z' →
    s.jac lock (z + z') = s.jac lock z + s.jac lock z'
  jac_smul {z} : V z → ∀ a : K, s.jac lock (a • z) = a • s.jac lock z
  inv_pool {y} : V y → V (s.resolvent lock y)
  inv_left {z} : V z → s.resolvent lock (s.jac lock z) = z
  inv_right {y} : V y → s.jac lock (s.resolvent lock y) = y
  light {y q} : V y → M.Load q y → M.Light (q - M.fee p) (s.resolvent lock y)
  bright {y q} : V y → M.Clear q y → M.Bright (q - M.fee p) (s.resolvent lock y)
  ball {y q} : V y → M.Box q y → M.Ball (q - M.fee p) (s.resolvent lock y)
  rem {lam z} : s.Splash M p lock lam → V z → M.Ball (-M.H) z →
    V (s.rem lock lam z) ∧
    M.Box (-M.fee p) (s.rem lock lam z) ∧
    M.Clear (M.R - M.fee p) (s.rem lock lam z)
  arc_rem {lam z} : Arc lam → Arc z →
    (∀ t ∈ delta, s.Splash M p lock (lam t) ∧ V (z t) ∧ M.Ball (-M.H) (z t)) →
    Arc fun t => s.rem lock (lam t) (z t)

end

structure Head (full : Bool) : Prop extends Sturdy s M where
  kernel {p lock rest} : M.Use full p lock rest → Kernel s M p lock rest
  dose : M.primary = false → s.Active 0 →
    (s.venue M.r M.sat auxTop).Fit s.jdose ∧
    M.Clear (-M.fee auxTop) s.jdose ∧
    M.Box (-M.D - M.fee auxTop) s.jdose

/-- Liftability hypotheses. -/
structure HeadJoint {P R : Type} [Reps P R]
    (s : P → Seat) (M : P → Meter) (U : Set P) (full : Bool) : Prop where
  head : ∀ t ∈ U, (s t).Head (M t) full
  primary : ∃ b, ∀ t ∈ U, (M t).primary = b
  joint : Seat.Joint s U
  resolvent {lock rest} {p : P → ℝ} {y q} :
    (∀ t ∈ U, (M t).Use full (p t) lock rest ∧
      (s t).Pool (M t) (p t) rest (y t) ∧ Price q (y t)) →
    Vars.Joint y U →
    Vars.Joint (fun t => (s t).resolvent lock (y t)) U

def marks := (s.ell, s.β, s.flag, s.sign, s.wind s.base)

def pace (s' : Seat) :=
  (s.τ - s'.τ, s.base.m - s'.base.m, s.base.f - s'.base.f, s.base.u - s'.base.u,
    fun i j ψ => difZ (s.base.f i j) ψ 1 - difZ (s'.base.f i j) ψ 1)

/-- Arc hypotheses. The pose times can vary; body frame and row phases
can even be arbitrary. For tuning inclination we need room to continue
along fairly big arcs despite e.g. the packets having rapid phase. -/
structure HeadArc (s : K → Seat) (M : Meter) (full : Bool) : Prop where
  head : ∀ t ∈ delta, (s t).Head M full
  fixed : ∀ t ∈ delta, (s t).marks = (s 0).marks
  base : Arc fun t => (s t).base
  times : Arc fun t => (s t).τ
  w : Arc fun t => (s t).w
  field (ψ) {z} : Price (M.r - 4 * M.m M.r) z → Arc fun t => (s t).W (lon 1 ψ z)
  step : ∀ t ∈ delta, Price (M.a * c 16) ((s t).pace (s 0))
  resolvent {a : K} {y} : Price 0 a → Arc y →
    (∀ t ∈ delta, (s (a * t)).Pool M M.r M.primary (y t) ∧
      M.Box (-M.H / 10) (y t)) →
    Arc fun t => (s (a * t)).resolvent (!M.primary) (y t)
  rem {a : K} {z} : Price 0 a → Arc z →
    (∀ t ∈ delta, (s (a * t)).Pool M M.r M.primary (z t) ∧
      M.Ball (-M.H / 10) (z t)) →
    Arc fun t => (s (a * t)).rem (!M.primary) 0 (z t)

/-! ## Outputs -/

variable [Through]

structure Root (z : Vars) : Prop extends s.Hot M.primary M.r M.sat z where
  rest : M.primary = true → z.Rest
  near : M.Ball (-M.H / 10) z

/-- Correction in chart variables. -/
def solve : Vars :=
  Classical.epsilon (s.Root M)

section

local notation "z" => s.solve M

/-- Solution and first-order tilt estimate. -/
structure Resolution : Prop extends s.Root M z where
  ball : M.Ball (-M.toll M.r) z
  tilt_fit : (s.venue M.r M.sat M.r).Fit s.tilt
  tilt_clear : M.Clear (M.D - M.toll M.r) s.tilt
  first :
    M.Light (M.R - M.toll M.r) (z - s.resolvent (!M.primary) (-s.tilt))
  unique {a} : s.Root M a → a = z

/-- Answering row data using the true Jacobian. -/
abbrev returner (lock : Bool) (y : Vars) : Vars :=
  s.answer M.r M.sat z lock y

/-- Activation tangent (occupation change by 1, unlocked). -/
def activate : Vars :=
  s.returner M false (-s.fuel false z)

structure Sensitive (p : ℝ) (lock : Bool) : Prop extends s.Gear M.r M.sat p z lock where
  sharp {y q} : (s.venue M.r M.sat p).Fit y → M.Box q y →
    let e := s.returner M lock y - s.resolvent lock y
    M.Ball (q - M.toll p) (s.returner M lock y) ∧
    M.Ball (q + M.H / 2) e ∧ M.Bright (q + M.D + M.H / 2) e
  rest {y q} : M.primary = true →
    (s.venue M.r M.sat p).Fit y → y.Rest → Price q y →
    (s.returner M lock y).Rest ∧ Price (q - M.toll p) (s.returner M lock y)

/-- Occupation sensitivity for an ordinary cell with satellite. -/
structure Activation : Prop where
  fit : (s.venue M.r M.sat auxTop).Fit (s.activate M)
  ball : M.Ball (-M.D - M.H / 10000) (s.activate M)
  bright : M.Bright (-M.H / 10000) (s.activate M)
  leading : M.Bright (M.H / 3) (s.activate M - s.resolvent false (-s.jdose))

end

end Seat

/-! ## Contract -/

variable [Through]

class SolTheory : Prop where
  resolution {s : Seat} {M full} :
    s.Head M full → s.Resolution M
  sensitive {s : Seat} {M p lock} :
    s.Head M true → M.Width p → lock ≤ !M.primary → s.Sensitive M p lock
  activation {s : Seat} {M} :
    s.Head M true → M.primary = false → s.Active 0 → s.Activation M

  rotate {s : Seat} {θ frm χ M full} :
    s.Head M full → (s.next θ frm χ).Head M full →
    (s.next θ frm χ).solve M = (s.solve M).turn θ
  arc {s : K → Seat} {M full} :
    Seat.HeadArc s M full →
    ∀ {a : K}, Price (if M.primary then 0 else 40 * M.H) a →
    Arc fun t => (s (a * t)).solve M
  joint {P R : Type} [Reps P R] {s : P → Seat} {M U full} :
    Seat.HeadJoint s M U full → Vars.Joint (fun t => (s t).solve (M t)) U
  returner_joint {P R : Type} [Reps P R] {s : P → Seat} {M U y q lock} :
    Seat.HeadJoint s M U true →
    (∀ t ∈ U, lock ≤ !(M t).primary ∧
      ((s t).venue (M t).r (M t).sat auxTop).Fit (y t) ∧ Price q (y t)) →
    Vars.Joint y U → Vars.Joint (fun t => (s t).returner (M t) lock (y t)) U

namespace Seat.Head
export SolTheory (resolution sensitive activation rotate)
end Seat.Head

namespace Seat.HeadArc
export SolTheory (arc)
end Seat.HeadArc

namespace Seat.HeadJoint
export SolTheory (returner_joint)
end Seat.HeadJoint

theorem Seat.Head.dial [SolTheory] {s : Seat} {M} (h : s.Head M true)
    (hz : (s.solve M).geo = 0) :
    s.Dial M.primary M.r M.sat (s.solve M) where
  toHot := h.resolution.toHot
  silent := hz
  gear h₁ h₂ hl := (h.sensitive ⟨h₁, h₂⟩ hl).toGear

end

/-! ## Linear operations on balls, boxes, etc. -/

namespace Speed

variable [Zoom] {A : Type} [Prices A] [AddCommGroup A] [Module K A]
  {p q : ℝ} {u v : K → A}

theorem mono (h : Speed p u) (hqp : q ≤ p) : Speed q u :=
  ⟨h.hasDifZ, fun x => (h.price x).mono hqp⟩

variable [PriceGroup A]

theorem of_deriv (h : ∀ x, ∃ y, HasDifZ u x 1 y ∧ Price q y) : Speed q u := by
  constructor
  · intro x; obtain ⟨_, hd, _⟩ := h x; rw [hd.difZ]; exact hd
  · intro x; obtain ⟨_, hd, hp⟩ := h x; rw [hd.difZ]; exact hp

theorem const (a : A) : Speed q (fun _ => a) :=
  of_deriv fun _ => ⟨0, .const a, .zero⟩

theorem zero : Speed q (0 : K → A) := const _

theorem add (h : Speed q u) (g : Speed q v) : Speed q (u + v) :=
  of_deriv fun x => ⟨_, (h.hasDifZ x).add (g.hasDifZ x), (h.price x).add (g.price x)⟩

theorem neg (h : Speed q u) : Speed q (-u) :=
  of_deriv fun x => ⟨_, (h.hasDifZ x).neg, (h.price x).neg⟩

theorem sub (h : Speed q u) (g : Speed q v) : Speed q (u - v) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem smul [PriceSMul K A] (h : Speed q u) {a : K} (ha : Price p a) :
    Speed (p + q) (a • u) :=
  of_deriv fun x => ⟨_, (h.hasDifZ x).const_smul a, ha.smul (h.price x)⟩

theorem shift (h : Speed q u) (d : K) : Speed q (fun x => u (x - d)) := by
  refine of_deriv fun x => ⟨_, ?_, h.price (x - d)⟩
  intro p
  obtain ⟨r, hr⟩ := h.hasDifZ (x - d) p
  refine ⟨r, fun t ht ne => ?_⟩
  dsimp only
  rw [add_sub_right_comm]
  exact hr t ht ne

end Speed

section

variable {I A : Type} [AddCommGroup A] (g h : I → Fin 2 → A)

theorem helDiff_zero : helDiff (0 : I → Fin 2 → A) = 0 :=
  funext fun _ => sub_self _

theorem helDiff_add : helDiff (g + h) = helDiff g + helDiff h :=
  funext fun _ => add_sub_add_comm ..

theorem helDiff_neg : helDiff (-g) = -helDiff g :=
  funext fun _ => (neg_sub' ..).symm

theorem helDiff_sub : helDiff (g - h) = helDiff g - helDiff h := by
  rw [sub_eq_add_neg, helDiff_add, helDiff_neg, sub_eq_add_neg]

theorem helDiff_smul {R : Type} [Monoid R] [DistribMulAction R A] (a : R) :
    helDiff (a • g) = a • helDiff g :=
  funext fun _ => (smul_sub ..).symm

end

theorem Speed.close [Zoom] {A : Type} [Sub A] [SMul K A] [Prices A]
    {q : ℝ} {u : K → A} (h : ∀ p < q, Speed p u) : Speed q u :=
  ⟨(h _ (sub_one_lt _)).hasDifZ, fun x => Price.close fun p hp => (h p hp).price x⟩

namespace Meter

private theorem offset {p r : ℝ} {P : ℝ → Prop} (h : ∀ q < p, P (q + r)) :
    ∀ t < p + r, P t := by
  intro t ht
  exact sub_add_cancel t r ▸ h (t - r) (sub_lt_iff_lt_add.mpr ht)

variable [Request] [Design] [Block] [Loom]
variable {M : Meter} {p q : ℝ} {x y : Vars} {a : K}

namespace Light

theorem mono (h : M.Light p x) (hqp : q ≤ p) : M.Light q x where
  price := h.price.mono hqp
  m := h.m.mono (add_le_add_left hqp _)
  f := h.f.mono (add_le_add_left hqp _)

theorem close (h : ∀ q < p, M.Light q x) : M.Light p x where
  price := .close fun q hq => (h q hq).price
  m := .close (offset fun q hq => (h q hq).m)
  f := .close (offset fun q hq => (h q hq).f)

theorem zero : M.Light p 0 where
  price := .zero
  m := .zero
  f := .zero

theorem add (h : M.Light p x) (g : M.Light p y) : M.Light p (x + y) where
  price := h.price.add g.price
  m := h.m.add g.m
  f := h.f.add g.f

theorem smul (h : M.Light q x) (ha : Price p a) : M.Light (p + q) (a • x) where
  price := ha.smul h.price
  m := by rw [add_assoc]; exact ha.smul h.m
  f := by rw [add_assoc]; exact ha.smul h.f

theorem neg (h : M.Light p x) : M.Light p (-x) := by
  simpa only [zero_add, neg_one_smul] using h.smul Price.one.neg

theorem sub (h : M.Light p x) (g : M.Light p y) : M.Light p (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

end Light

namespace Load

theorem mono (h : M.Load p x) (hqp : q ≤ p) : M.Load q x where
  price := h.price.mono hqp
  nu := h.nu.mono (add_le_add_left hqp _)

theorem close (h : ∀ q < p, M.Load q x) : M.Load p x where
  price := .close fun q hq => (h q hq).price
  nu := .close (offset fun q hq => (h q hq).nu)

theorem zero : M.Load p 0 where
  price := .zero
  nu := .zero

theorem add (h : M.Load p x) (g : M.Load p y) : M.Load p (x + y) where
  price := h.price.add g.price
  nu := h.nu.add g.nu

theorem smul (h : M.Load q x) (ha : Price p a) : M.Load (p + q) (a • x) where
  price := ha.smul h.price
  nu := by rw [add_assoc]; exact ha.smul h.nu

theorem neg (h : M.Load p x) : M.Load p (-x) := by
  simpa only [zero_add, neg_one_smul] using h.smul Price.one.neg

theorem sub (h : M.Load p x) (g : M.Load p y) : M.Load p (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

end Load

namespace Bright

theorem mono (h : M.Bright p x) (hqp : q ≤ p) : M.Bright q x where
  toLight := h.toLight.mono hqp
  dm i j := (h.dm i j).mono (add_le_add_left hqp _)
  df i j := (h.df i j).mono (add_le_add_left hqp _)
  du i j z := (h.du i j z).mono hqp

theorem close (h : ∀ q < p, M.Bright q x) : M.Bright p x where
  toLight := .close fun q hq => (h q hq).toLight
  dm i j := .close (offset fun q hq => (h q hq).dm i j)
  df i j := .close (offset fun q hq => (h q hq).df i j)
  du i j z := .close fun q hq => (h q hq).du i j z

theorem zero : M.Bright p 0 where
  toLight := .zero
  dm _ _ := .zero
  df _ _ := .zero
  du _ _ _ := .zero

theorem add (h : M.Bright p x) (g : M.Bright p y) : M.Bright p (x + y) where
  toLight := h.toLight.add g.toLight
  dm i j := (h.dm i j).add (g.dm i j)
  df i j := (h.df i j).add (g.df i j)
  du i j z := (h.du i j z).add (g.du i j z)

theorem smul (h : M.Bright q x) (ha : Price p a) : M.Bright (p + q) (a • x) where
  toLight := h.toLight.smul ha
  dm i j := by rw [add_assoc]; exact (h.dm i j).smul ha
  df i j := by rw [add_assoc]; exact (h.df i j).smul ha
  du i j z := (h.du i j z).smul ha

theorem neg (h : M.Bright p x) : M.Bright p (-x) := by
  simpa only [zero_add, neg_one_smul] using h.smul Price.one.neg

theorem sub (h : M.Bright p x) (g : M.Bright p y) : M.Bright p (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

end Bright

namespace Clear

theorem mono (h : M.Clear p x) (hqp : q ≤ p) : M.Clear q x where
  toLoad := h.toLoad.mono hqp
  dm i j := (h.dm i j).mono hqp
  df i j := (h.df i j).mono hqp
  du i j z := (h.du i j z).mono hqp

theorem close (h : ∀ q < p, M.Clear q x) : M.Clear p x where
  toLoad := .close fun q hq => (h q hq).toLoad
  dm i j := .close fun q hq => (h q hq).dm i j
  df i j := .close fun q hq => (h q hq).df i j
  du i j z := .close fun q hq => (h q hq).du i j z

theorem zero : M.Clear p 0 where
  toLoad := .zero
  dm _ _ := .zero
  df _ _ := .zero
  du _ _ _ := .zero

theorem add (h : M.Clear p x) (g : M.Clear p y) : M.Clear p (x + y) where
  toLoad := h.toLoad.add g.toLoad
  dm i j := (h.dm i j).add (g.dm i j)
  df i j := (h.df i j).add (g.df i j)
  du i j z := (h.du i j z).add (g.du i j z)

theorem smul (h : M.Clear q x) (ha : Price p a) : M.Clear (p + q) (a • x) where
  toLoad := h.toLoad.smul ha
  dm i j := (h.dm i j).smul ha
  df i j := (h.df i j).smul ha
  du i j z := (h.du i j z).smul ha

theorem neg (h : M.Clear p x) : M.Clear p (-x) := by
  simpa only [zero_add, neg_one_smul] using h.smul Price.one.neg

theorem sub (h : M.Clear p x) (g : M.Clear p y) : M.Clear p (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

end Clear

namespace Ball

theorem mono (h : M.Ball p x) (hqp : q ≤ p) : M.Ball q x where
  light := h.light.mono (add_le_add_left hqp _)
  bright := h.bright.mono (add_le_add_left hqp _)
  harm := h.harm.mono (add_le_add_left hqp _)
  spin_m := h.spin_m.mono (add_le_add_left hqp _)
  spin_f := h.spin_f.mono (add_le_add_left hqp _)
  spin_u := h.spin_u.mono (add_le_add_left hqp _)

theorem close (h : ∀ q < p, M.Ball q x) : M.Ball p x where
  light := .close (offset fun q hq => (h q hq).light)
  bright := .close (offset fun q hq => (h q hq).bright)
  harm := .close (offset fun q hq => (h q hq).harm)
  spin_m := .close (offset fun q hq => (h q hq).spin_m)
  spin_f := .close (offset fun q hq => (h q hq).spin_f)
  spin_u := .close (offset fun q hq => (h q hq).spin_u)

theorem zero : M.Ball p 0 where
  light := .zero
  bright := .zero
  harm := .zero
  spin_m := by rw [Vars.zero_m, helDiff_zero]; exact .zero
  spin_f := by rw [Vars.zero_f, helDiff_zero]; exact .zero
  spin_u := by rw [Vars.zero_u, helDiff_zero]; exact .zero

theorem add (h : M.Ball p x) (g : M.Ball p y) : M.Ball p (x + y) where
  light := h.light.add g.light
  bright := h.bright.add g.bright
  harm := h.harm.add g.harm
  spin_m := by rw [Vars.add_m, helDiff_add]; exact h.spin_m.add g.spin_m
  spin_f := by rw [Vars.add_f, helDiff_add]; exact h.spin_f.add g.spin_f
  spin_u := by rw [Vars.add_u, helDiff_add]; exact h.spin_u.add g.spin_u

theorem smul (h : M.Ball q x) (ha : Price p a) : M.Ball (p + q) (a • x) where
  light := by rw [add_assoc]; exact h.light.smul ha
  bright := by rw [add_assoc]; exact h.bright.smul ha
  harm := by rw [add_assoc]; exact ha.smul h.harm
  spin_m := by rw [Vars.smul_m, helDiff_smul, add_assoc]; exact ha.smul h.spin_m
  spin_f := by rw [Vars.smul_f, helDiff_smul, add_assoc]; exact ha.smul h.spin_f
  spin_u := by rw [Vars.smul_u, helDiff_smul, add_assoc]; exact ha.smul h.spin_u

theorem neg (h : M.Ball p x) : M.Ball p (-x) := by
  simpa only [zero_add, neg_one_smul] using h.smul Price.one.neg

theorem sub (h : M.Ball p x) (g : M.Ball p y) : M.Ball p (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

end Ball

namespace Box

theorem mono (h : M.Box p x) (hqp : q ≤ p) : M.Box q x where
  load := h.load.mono (add_le_add_left hqp _)
  clear := h.clear.mono (add_le_add_left hqp _)
  harm := h.harm.mono (add_le_add_left hqp _)
  spin_m := h.spin_m.mono (add_le_add_left hqp _)
  spin_f := h.spin_f.mono (add_le_add_left hqp _)
  spin_u := h.spin_u.mono (add_le_add_left hqp _)

theorem close (h : ∀ q < p, M.Box q x) : M.Box p x where
  load := .close (offset fun q hq => (h q hq).load)
  clear := .close (offset fun q hq => (h q hq).clear)
  harm := .close (offset fun q hq => (h q hq).harm)
  spin_m := .close (offset fun q hq => (h q hq).spin_m)
  spin_f := .close (offset fun q hq => (h q hq).spin_f)
  spin_u := .close (offset fun q hq => (h q hq).spin_u)

theorem zero : M.Box p 0 where
  load := .zero
  clear := .zero
  harm := .zero
  spin_m := by rw [Vars.zero_m, helDiff_zero]; exact .zero
  spin_f := by rw [Vars.zero_f, helDiff_zero]; exact .zero
  spin_u := by rw [Vars.zero_u, helDiff_zero]; exact .zero

theorem add (h : M.Box p x) (g : M.Box p y) : M.Box p (x + y) where
  load := h.load.add g.load
  clear := h.clear.add g.clear
  harm := h.harm.add g.harm
  spin_m := by rw [Vars.add_m, helDiff_add]; exact h.spin_m.add g.spin_m
  spin_f := by rw [Vars.add_f, helDiff_add]; exact h.spin_f.add g.spin_f
  spin_u := by rw [Vars.add_u, helDiff_add]; exact h.spin_u.add g.spin_u

theorem smul (h : M.Box q x) (ha : Price p a) : M.Box (p + q) (a • x) where
  load := by rw [add_assoc]; exact h.load.smul ha
  clear := by rw [add_assoc]; exact h.clear.smul ha
  harm := by rw [add_assoc]; exact ha.smul h.harm
  spin_m := by rw [Vars.smul_m, helDiff_smul, add_assoc]; exact ha.smul h.spin_m
  spin_f := by rw [Vars.smul_f, helDiff_smul, add_assoc]; exact ha.smul h.spin_f
  spin_u := by rw [Vars.smul_u, helDiff_smul, add_assoc]; exact ha.smul h.spin_u

theorem neg (h : M.Box p x) : M.Box p (-x) := by
  simpa only [zero_add, neg_one_smul] using h.smul Price.one.neg

theorem sub (h : M.Box p x) (g : M.Box p y) : M.Box p (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

end Box

/-- The ball used for error estimates ensures chart admissibility.
It need not ensure sharp width on the primary. -/
theorem Good.ball_visit (h : M.Good) {s : Seat}
    (hf : (s.venue M.r M.sat p).Fit x) (hb : M.Ball (-M.H) x) :
    (s.venue M.r M.sat p).Visit x where
  toFit := hf
  small := hb.light.price.high (by
    change 10 ^ 8 * (auxTop - M.r) < _
    price [h.ledger, M.a_cost])
  fsmall := hb.light.f.mono (by price [h.ledger])
  flip_small i := by
    rw [←neg_sub]
    exact (hb.spin_f i).neg.mono (by price [h.ledger])
  fder i j ψ := ((hb.bright.df i j).price ψ).mono (by price [h.ledger])

end Meter

section
variable [Zoom] {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [Cart A] [ArcTheory] {p q : ℝ}

theorem Speed.hol {f : K → A} (h : ∀ x, Hol f (disc p x)) (hq : Price q f) :
    Speed (q - p) f where
  hasDifZ x := (show HolAt f x from ⟨_, h x⟩).hasDifZ 1
  price x := by
    simpa only [add_zero] using
      (h x).price_difZ_disc (fun y _ => hq y) mem_disc_self Price.one

variable [Reps A R]

theorem Ribbon.speed {f : K → A} (h : Ribbon p f) (hq : Price q f) :
    Speed (q - p) f := Speed.hol h.hol hq

theorem Web.speed {r s} {u : Pattern A} (h : Web p r s u) (hq : Price q u) (y : Y) :
    Speed (q - p) (fun ψ => u ψ y) := by
  apply Speed.hol _ (fun ψ => hq ψ y)
  intro x a ha hm
  exact h.hol x y (g := fun t => (a t, y))
    ⟨ha, .const y⟩ (fun _ ht => ⟨hm ht, mem_disc_self⟩)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
