module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemKT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Prime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeChart

/-!
# Ordinary cells and KT systems

Reflecting proof, interface for the excursion construction at the end of ADS hcell.

* `Dye.Run`: properties at one point on an excursion, notably solution of the
  membrane-cell equations (and of a stress equation) and well-posedness
  of the KT systems.
* `PaletteOK`: the contract for moving along excursions with mass adjustments.
  The field for these excursions is taken from the primary.
* Here the stress and torque correctors (the two corners) are also part of
  the moving data. See the `corners` clause.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

variable [Through]

/-- Route interval (extended slightly). -/
def road : Set K := Set.Icc (-0.001) 1.001

/-- Mass interval. -/
def pond : Set K := Set.Icc 0.8 1.2

/-- Magnitude of the sine at the end of an excursion. -/
def Port.rise (p : Port) : K := K.sqrt (1-p.c^2)

namespace Dye

def turn (θ : K) (x : Dye) : Dye :=
  { x with
    stem := x.stem.turn x.wind θ
    corner := fun j => (x.corner j).turn x.wind θ }

/-- Scalar-level offset. -/
def offset (x : Dye) : K :=
  x.stem.b + x.stem.σ * (gasH x.beta - K.real Vv * K.logSize)

def chart (x : Dye) :=
  (x.s, x.c, x.stem.chart, x.wind, x.beta, x.corner)

omit [Through] in
theorem price_chart (x : Dye) (p) : Price p x.chart ↔ Price p x := Iff.rfl

omit [Through] in
theorem arc_chart (x : K → Dye) :
    Arc (fun t => (x t).chart) ↔ Arc x := Iff.rfl

/-- Equation for a corner. It gives freedom in one tilt column
(first corner) and in the stress (second corner). -/
structure Corner (x : Dye) (j : Fin 2) (a : Aux) : Prop where
  lam : a.y.lam = 0
  W : a.y.W = 0
  w : a.y.w = 0
  mass : difZ Bud.σ x.stem.toBud a.y = 0
  stress : difZ Bud.stress x.stem.toBud a.y = if j = 0 then 0 else x.s ^ 2
  geo : a.geo = Pi.single 1 (Pi.single 3 (if j = 0 then x.s else 0))
  phase : a.phase = 0
  G : x.stem.dG a.y + x.stem.cols a = 0
  tilt : a.Tilt (-(SmoothBranching.ADS.c 32 : ℝ)) x.s x.wind
  nu {i} : ¬x.stem.Active i → a.y.nu i = 0

/-- One point on an excursion, including orientation and bounds.
All the energies of the active species are assigned in the construction,
but only their sum appears in these specifications (the satellite is dormant). -/
structure Run (x : Dye) (W : KS2 → K) (p : Port) (σ α : K) : Prop where
  circle : x.s ^ 2 + x.c ^ 2 = 1
  cosine : mon 5 ≤ x.c
  beta_pos : 0 < x.beta
  beta : Price (-10) x.beta
  beta_inv : Price (-10) x.beta⁻¹
  offset : |x.offset| ≤ 100 * K.logSize
  w : x.stem.w = x.beta • axisZ
  field : x.stem.W = W
  mass : x.stem.σ = σ
  stress : x.stem.toBud.stress = 0
  frm : x.stem.can.frm =
    let r := K.sqrt ((1+x.c)/2)
    KS3.az α * KSph.toSph (packQ (arr3 0 (-x.s / (2*r)) 0) r)
  τ : x.stem.can.τ = 0

  b : x.stem.can.b = 1
  flag {i} : x.stem.Active i → |x.stem.can.flag i| = 1
  wind (i) : IntK (x.wind i / 2)
  wind_zero {i} : ¬x.stem.Active i → x.wind i = 0
  wind_price : Price (-3) x.wind
  sat : x.stem.Active 0 ↔ p.ts ≠ 0
  ears_sat : p.ts ≠ 0 → x.stem.ears 0 = 1
  width {q} : x.stem.can.Fits q ↔ Low q p.ell ∧ (p.ts ≠ 0 → Low q (p.ts*p.ell))
  perfect {q} : Low q p.ell → q ≤ auxTop → x.stem.Perfect false q
  corners (j) : Corner x j (x.corner j)
  corner_fit {q} (j) : Low q p.ell → q ≤ auxTop → (x.corner j).Fits x.stem.can false q
  price : Price (-(SmoothBranching.ADS.c 32 : ℝ)) x

end Dye

open WGeo Palette

variable [Book] [Prime] [Palette]

class PaletteOK : Prop where
  run {p : Port} {t σ} : p.Admits → t ∈ road → σ ∈ pond → ∀ α,
    (go p t σ α).Run Prime.stem.W p σ α
  endpt {p : Port} {σ} : p.Admits → σ ∈ pond → ∀ α, (go p 1 σ α).c = p.c
  taper {p : Port} {t σ} : p.Admits → t ∈ road → σ ∈ pond → ∀ α,
    ∃ a : K, 0 < a ∧ ExactPrice 0 a ∧ (go p t σ α).s = a * t * p.rise
  level {p : Port} {t σ σ'} : p.Admits → t ∈ road → σ ∈ pond → σ' ∈ pond → ∀ α,
    |(go p t σ α).offset - (go p t σ' α).offset| ≤ 100 * K.logSize * |σ - σ'|

  turn {p : Port} {t σ} : p.Admits → t ∈ road → σ ∈ pond → ∀ α θ,
    go p t σ (α+θ) = (go p t σ α).turn θ
  flag {p : Port} {t t' σ σ'} : p.Admits → t ∈ road → t' ∈ road → σ ∈ pond → σ' ∈ pond →
    ∀ α α', (go p t σ α).stem.can.flag = (go p t' σ' α').stem.can.flag
  wind {p : Port} {t t' σ σ'} : p.Admits → t ∈ road → t' ∈ road → σ ∈ pond → σ' ∈ pond →
    ∀ α α', (go p t σ α).wind = (go p t' σ' α').wind
  start {p p' : Port} {σ} : p.Admits → p'.Admits → p.ell = p'.ell → p.ts = p'.ts →
    σ ∈ pond → ∀ α, go p 0 σ α = go p' 0 σ α
  pole {p : Port} {σ} : p.Admits → σ ∈ pond → ∀ α,
    (go p 0 σ α).stem.Pole (go p 0 σ α).wind
  tip {p : Port} {t σ} : p.Admits → t ∈ road → σ ∈ pond → ∀ α,
    PriceTilt (-(SmoothBranching.ADS.c 32 : ℝ)) (go p t σ α).s
      ((go p t σ α).chart - (go p 0 σ α).chart)
  joint {P R : Type} [Reps P R] {U : Set P} {p : P → Port} {t σ α : P → K} :
    (∀ y ∈ U, (p y).Admits ∧ t y ∈ road ∧ σ y ∈ pond) →
    LiftsOn p U → LiftsOn t U → LiftsOn σ U → LiftsOn α U →
    Dye.Joint (fun y => go (p y) (t y) (σ y) (α y)) U

  back_joint {P R : Type} [Reps P R] {U : Set P} {p : P → Port} {t σ α : P → K}
    {a : P → Aux} {r : ℝ} :
    (∀ y ∈ U, (p y).Admits ∧ t y ∈ road ∧ σ y ∈ pond) →
    LiftsOn p U → LiftsOn t U → LiftsOn σ U → LiftsOn α U → Aux.Joint a U →
    (∀ y ∈ U, Price r (a y)) →
    (∀ y ∈ U, (a y).Fits (go (p y) (t y) (σ y) (α y)).stem.can false auxTop) →
    ∀ lock, Aux.Joint (fun y =>
      (go (p y) (t y) (σ y) (α y)).stem.back false lock (a y)) U
  arc {p : Port} {t σ α : K → K} : p.Admits →
    (∀ z ∈ delta, t z ∈ road ∧ σ z ∈ pond) →
    Arc t → Arc σ → Arc α →
    (∀ z ∈ delta, Price (SmoothBranching.ADS.c 32) (t z - t 0, σ z - σ 0, α z - α 0)) →
    Arc (fun z => go p (t z) (σ z) (α z))

  lip {p : Port} {t t' σ σ' α α'} {r : ℝ} : p.Admits →
    t ∈ road → t' ∈ road → σ ∈ pond → σ' ∈ pond →
    Price r (t-t', σ-σ', α-α') → Price (r - c 33)
      ((go p t σ α).chart - (go p t' σ' α').chart)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
