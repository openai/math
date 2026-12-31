module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Stave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.StudioCore

/-!
# Rescue at one pen

Interface for prescription of an effective density at specified precision
by an idle metric edit and a small program. The edits are made to the
surrogate (`F1`) equation in the WKB studio of an era, retaining hard
label/patch conditions.

Cf. ADS (D: station glider repair, outlet rescue, private disk). In
particular the rescue is constrained by the linearized Bianchi identity.
The interface only targets the price-leading response; it will be used with
a separate estimate comparing this to the actual change in the surrogate.

* `D.Studio.head`: wave contribution from single-program insertions.
* `D.Studio.Rescue.HardCard`: rescue option for small hard patches, no drive.
* `D.Studio.Rescue.Card`: variant with drive, regional (apron) accuracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Classical ComplexConjugate

variable [Zoom]
variable (s : Studio) (drive : Set s.Stamp)

/-! ## Price-leading response -/

/-- Degrees to keep, using the sizes of the hard transaction (24 waves)
or solo (2 waves), according to the type of the single marker. -/
def Front (d : MI (s.Tag Unit)) : Prop :=
  s.count s.marker d = 1 ∧
  d.size = if s.count drive d = 0 then 25 else 3

/-- Wave side of the response: extract coefficients with just one
program-marker occurrence and the corresponding number of waves. -/
def head (a : Sky) (u : s.Program) : MF :=
  ∑ d ∈ (MI.cap s.cap).filter (s.Front drive), (s.single a (s.venue a) u).eff d

/-- Response of the effective density at leading order: add the bare
linearization to the wave contribution, at the venue. -/
def response (a : Sky) (h : MF) (u : s.Program) : MF :=
  Raw.L s.Λ (s.venue a) h + s.head drive a u

namespace Rescue

open DSL

/-- Shipping data of one option to rescue. A wing, a list of slots
(where prescriptions can spend program markers), and allowed synchrony
(at pairs of skies, by a Euclidean motion).
-/
structure Booth where
  wing : Sky → Wing K
  slots : Set s.Slot
  sync : Sky → Sky → Rotate.Iso → Prop

/-! ## Customers

The customer chooses a scalar predicate `P` on spacetime fields
jointly in all cases (e.g., in phase twists). It will be preserved
componentwise. For example, `P` may mean "a hard label on this patch".
It need not be multiplicative; it must be admissible as the degree-1
layer of a tape. The customer also chooses certain exact symmetries to
preserve.
-/

/-- The customer's settings. -/
structure Order (β ρ : Type) where
  sky : Seat β ρ → Sky
  tape : Tape Unit β ρ
  pair : Seat β ρ → Seat β ρ → Rotate.Iso → Prop

variable {s}
variable {β ρ : Type}

/-- The scalar predicate. -/
abbrev Order.P (o : Order β ρ) : Strip β ρ → Prop :=
  o.tape (MI.basis ())

variable [Request] [Design] [Forecast] (y : Year) (k : Year.Rank)

variable (b : Booth s) (o : Order β ρ)

/-- Armor: tape and synchrony. -/
structure Armor [Finite ρ] : Prop where
  mild : Mild o.sky
  sound : s.air.Sound o.sky Set.univ o.tape
  star {f} : o.P f → o.P (fun t z => conj (f t z))
  wide {f} : o.P f → ∀ t, UniformZ (y.x * c 75) (f t)
  sync {i j φ} : o.pair i j φ → b.sync (o.sky i) (o.sky j) φ

/-- Permitted spacetime tensor. -/
structure Tensor (d : Seat β ρ → MF) : Prop where
  symm (k x) : (d k x).IsSymm
  real (k x i j) : conj (d k x i j) = d k x i j
  rows (i j) : o.P (fun t z => d (t,z.1) z.2 i j)
  rotate {i j φ} : o.pair i j φ → ∀ x, d j (φ.pos x) = φ.mat (d i x)

/-- Permitted program. -/
structure Signal (u : Seat β ρ → s.Program) : Prop where
  outside (i) {m} : m ∉ b.slots → u i m = 0
  real (i) : s.PairedProgram (u i) (u i)
  fields (m) : o.P (fun t z => u (t,z.1) m z.2)
  rotate {i j φ} : o.pair i j φ → ∀ m x, u j m (φ.pos x) = u i m x

/-- Minimal-reserve fee. -/
def charge (m : s.Slot) : ℝ :=
  if s.stamp m ∈ drive then 2 * y.cheap k else 24 * y.p k

/-- Costs of a prescription. -/
structure Cost (q : ℝ) (h : MF) (u : s.Program) : Prop where
  metric : Price (q - y.x * c 194) h
  program (m) : Price (q - y.x * c 194 - charge drive y k m) (u m)

/-- Reply. -/
structure Reply (q : ℝ) (h : Seat β ρ → MF) (u : Seat β ρ → s.Program) : Prop where
  space : Tensor o h
  signal : Signal b o u
  cost (i) : Cost drive y k q (h i) (u i)

/-! ## Hard patch rescue -/

/-- View of a suitable wing point. -/
def Hard (w : Wing K) (x : K4) : Prop :=
  ∃ a, x = w.chart.pos a ∧ 0.99 ≤ w.shine a.1 ∧ 0.99 ≤ w.canvas a ∧
    (w.hinge a = 0 ∨ w.hinge a = 1)

/-- Demand for price-q rescue in a hard patch. -/
structure HardDemand [Finite ρ] (q : ℝ) (d : Seat β ρ → MF) : Prop where
  armor : Armor y b o
  support {f} : o.P f → ∀ t v x, f t (v,x) ≠ 0 → Hard (b.wing (o.sky (t,v))) x
  tensor : Tensor o d
  price (i) : Price q (d i)
  compatible (i) : Price (q + y.x * c 190) (Raw.div (s.venue (o.sky i)) (d i))

/-- Its reply. -/
structure HardReply (q : ℝ) (d h : Seat β ρ → MF) (u : Seat β ρ → s.Program) : Prop
    extends Reply drive y k b o q h u where
  fit (i) : Price (q + y.x * c 176) (s.response drive (o.sky i) (h i) (u i) - d i)

/-- Rescue option for hard customers. -/
structure HardCard : Prop where
  rescue {β ρ : Type} [Finite ρ] {o : Order β ρ} {q d} :
    38 * y.p k ≤ q → HardDemand y b o q d →
    ∃ h u, HardReply drive y k b o q d h u

/-! ## Rescue with drive

Here a spacetime pin provides margins on which to iterate internally.
We charge accuracy only through the good part of the pin (and of
the canvas).
-/

/-- View through the good part (slightly relaxed constants for the input
bounds). -/
def InApron (w : Wing K) (pin : K4 → K) (x : K4) : Prop :=
  0.39 ≤ pin x ∧ ∃ a, x = w.chart.pos a ∧ 0.95 ≤ w.shine a.1 ∧ 0.39 ≤ w.canvas a

/-- A world patch to be treated. -/
structure Porch [Finite ρ] (U : Set K4) (pin : K4 → K) : Prop where
  range (x) : pin x ∈ Set.Icc 0 1
  wide : UniformZ (y.x * c 75) pin
  band : Band 0 (o.tape 0) (fun _ z => pin z.2)
  rotate {i j φ} : o.pair i j φ → ∀ x, pin (φ.pos x) = pin x
  preserves (i) :
    let w := b.wing (o.sky i)
    ∀ a, 0.95 ≤ w.shine a.1 → 0.39 ≤ w.canvas a →
      0.39 ≤ pin (w.chart.pos a) →
      ∀ t, Rotate.Trail w a t →
        pin (w.chart.pos a) ≤ pin (w.chart.pos (a.1,t))
  covers (i) :
    let w := b.wing (o.sky i)
    ∀ a, w.chart.pos a ∈ U → 0.95 ≤ w.shine a.1 → 0.05 ≤ w.canvas a →
      0.9 ≤ w.canvas a ∧ 0.9 ≤ pin (w.chart.pos a)
  reserve (i x) : InApron (b.wing (o.sky i)) pin x →
    Price (y.x * c 190) (Raw.E s.Λ (s.venue (o.sky i)) x)

/-- Launch-local support condition. -/
def There (w : Wing K) (x : K4) : Prop :=
  ∃ a, x = w.chart.pos a ∧ 0.99 ≤ w.shine a.1 ∧ 0.9 ≤ w.canvas a

/-- Apron-based demand. -/
structure Demand [Finite ρ] (q : ℝ) (d : Seat β ρ → MF) (U : Set K4) (pin : K4 → K) : Prop where
  armor : Armor y b o
  porch : Porch y b o U pin
  tensor : Tensor o d
  price (i) : Price q (d i)
  support (i x) : d i x ≠ 0 → There (b.wing (o.sky i)) x
  compatible (i x) : InApron (b.wing (o.sky i)) pin x →
    Price (q + y.x * c 190) (Raw.div (s.venue (o.sky i)) (d i) x)

/-- Its reply. On the patch the price-leading response fits. Drive
signals are constant along rulings through good canvas. -/
structure ApronReply (q : ℝ) (d h : Seat β ρ → MF) (u : Seat β ρ → s.Program)
    (U : Set K4) : Prop extends Reply drive y k b o q h u where
  fit (i) : Raw.PriceOn U (q + y.x * c 176) (s.response drive (o.sky i) (h i) (u i) - d i)
  clean (i m) : s.stamp m ∈ drive →
    let w := b.wing (o.sky i)
    ∀ a, 0.5 ≤ w.shine a.1 → 0.45 ≤ w.canvas a →
      difZ (fun a' => u i m (w.chart.pos a')) a (0, 1) = 0

/-- Rescue option. -/
structure Card : Prop where
  rescue {β ρ : Type} [Finite ρ] {o : Order β ρ} {q d U pin} :
    38 * y.p k ≤ q → Demand y b o q d U pin →
    ∃ h u, ApronReply drive y k b o q d h u U

end Rescue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio
