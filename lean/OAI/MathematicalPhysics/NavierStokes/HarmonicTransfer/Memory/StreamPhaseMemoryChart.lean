module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Offset


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Memory

open Analysis.AsymptoticField Filter Set Topology
open scoped FastPack
variable [Scale]

abbrev TZ := 𝓡 × 𝓡
abbrev TZY := TZ × 𝓡
abbrev TZYQ := TZY × 𝓡

/-- Geometry in the macro variables t, z, y. The optional mode sets an
axial cutoff length: this is for the nominal problem and turns off the
grating memory mechanism. -/
structure Chart where
  per : 𝓡
  B : ℝ
  y : ℝ
  base : ℝ
  mode : Option ℝ
  per_big : per = 0 ∨ (0 < per ∧ ‖P‖ < ‖per‖)
  one_lt_B : 1 < B
  B_le : B ≤ ‖Bc‖
  cap_y : yBand.radius ≤ y
  y_le : y ≤ 1
  base_big : ‖emissionTimescale‖ ≤ base
  base_eq : mode = none → base = ‖emissionTimescale‖

/-- Prototype speed, active stripe and label memory for one stream.
Outside `stripe` use plain rates. Inside, slope μ. Heating is specified
as a function of q and the reduced memory phase b. -/
structure Atlas where
  v : 𝓡 → 𝓡
  stripe : Set 𝓡
  μ : 𝓡
  offset : 𝓡
  heat : 𝓡 → 𝓡 → Prop
  weight : 𝓡 → 𝓡 → LWeight
  reg : RegularOn v qBand.dom
  jet : ∀ q ∈ qBand.dom, JetBound {d | ‖d‖ ≤ 1} v q (max 1 ‖v q‖)
  speed : ∀ q ∈ qBand.dom, ‖v q‖ ≤ ‖P‖
  interior : stripe ⊆ Icc (51/100) (399/100)
  affine : ∀ q ∈ stripe, v =ᶠ[𝓝 q] (fun p => μ * p + offset)
  slope : ‖μ‖ = 1 ∨ ‖μ‖ = ‖P‖
  offset_le : ‖offset‖ ≤ ‖μ‖
  heated : ∀ {q b}, heat q b → q ∈ stripe ∧ μ = 1 ∧ |b| ≤ 100*emissionTimescale
  low : ∀ q b i, heat q b → Label.low i → (weight q b).w i = 1

variable (c : Chart) (a : Atlas)

namespace Atlas

/-- Axial coordinate advected at prototype speed. -/
def A (x : TZYQ) : 𝓡 := x.1.1.2 - x.1.1.1 * a.v x.2

theorem stripe_dom {q} (hq : q ∈ a.stripe) : q ∈ qBand.dom :=
  qBand.Icc_dom ⟨(show (1/2:𝓡) ≤ 51/100 by norm_num).trans (a.interior hq).1,
    (a.interior hq).2.trans (show (399/100:𝓡) ≤ 4 by norm_num)⟩

end Atlas

namespace Chart

theorem B_one : 1 ≤ c.B := c.one_lt_B.le

/-- Centered residue (identity on the line). -/
def bar (z : 𝓡) : 𝓡 := cbar c.per z

/-- Time scale. -/
def S (t : 𝓡) : ℝ := max ‖t‖ c.base

/-- Axial scale; optionally nominal. -/
def Z (x : TZ) : ℝ :=
  max (c.S x.1) (match c.mode with
    | none => min ‖P‖ ‖c.bar x.2‖
    | some l => min (‖P‖ * c.S x.1) l)

def τ (t : 𝓡) := c.B / c.S t
def ζ (x : TZ) := c.B / c.Z x

def dir (x : TZ) : Set TZ :=
  {d | ‖d‖ ≤ (c.τ x.1)⁻¹} ×ˢ {d | ‖d‖ ≤ (c.ζ x)⁻¹}

def dirY (x : TZY) : Set TZY := c.dir x.1 ×ˢ {d | ‖d‖ ≤ c.y}

def dirQ (x : TZYQ) : Set TZYQ := c.dirY x.1 ×ˢ {d | ‖d‖ ≤ c.B⁻¹}

/-- Plain horizontal. -/
abbrev box (x : TZ) := Key.box (c.dir x) x

abbrev boxY (x : TZY) := Key.box (c.dirY x) x

abbrev boxQ (x : TZYQ) := Key.box (c.dirQ x) x

/-- Time condition needed for the phase calculus. -/
def Good (t : 𝓡) : Prop :=
  (0 < t → ‖t‖ ≤ c.base) ∧ (c.mode = none → t ≤ -(10000*emissionTimescale))

def b (x : TZYQ) : 𝓡 := c.bar (a.A x) / x.2

/-- Local branch of the b-coordinate at x (used at hot points, where the
residue is localizable as an ordinary translation). -/
def branch (x z : TZYQ) : 𝓡 :=
  (a.A z + (c.bar (a.A x) - a.A x)) / z.2

def Hot (x : TZYQ) : Prop := c.mode = none ∧ a.heat x.2 (c.b a x)

/-- Reference length in phase. -/
def length : ℝ :=
  match c.mode with
  | none => ‖a.μ‖ * c.base
  | some l => if ‖a.μ‖ = 1 then max c.base l else ‖a.μ‖ * c.base
def width (x : TZYQ) : ℝ := max (c.length a) ‖c.bar (a.A x)‖

section
variable {E : Type} {E₀ : ℕ → Type}
    [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Allowed probes for memory at x. In addition require that `g u = x`. -/
structure Allowed (x : TZYQ) (D : Set E) (g : E → TZYQ) (u : E) : Prop where
  map : PositiveOrderJetBound D g u (c.dirQ x)
  cool : x.2 ∈ a.stripe → ¬ c.Hot a x →
    CJetOffset D (a.A ∘ g) u (c.width a x / c.B)
  hot : c.Hot a x → CJetOffset D (c.branch a x ∘ g) u ‖Om‖⁻¹

end

theorem regularAt_A (x : TZYQ) (hx : x.2 ∈ qBand.dom) : RegularAt a.A x := by
  have hv := (a.jet x.2 hx).reg
  exact (RegularAt.id.fst.fst.snd).sub
    (RegularAt.id.fst.fst.fst.mul (hv.comp RegularAt.id.snd))

theorem regularAt_branch (x : TZYQ) (hx : x.2 ∈ qBand.dom) : RegularAt (c.branch a x) x :=
  ((regularAt_A a x hx).add (.const _)).div RegularAt.id.snd (qBand.ne hx)

open Classical in
/-- Key for the memory condition. -/
def key (x : TZYQ) : Key TZYQ where
  x := x
  weight := if c.Hot a x then a.weight x.2 (c.b a x) else .low
  phase := if c.Hot a x then c.branch a x else (fun _ => 0)
  reg := by
    split
    · rename_i h; exact c.regularAt_branch a x (a.stripe_dom (a.heated h.2).1)
    · exact .const _
  allow := c.Allowed a x

end Chart
end HarmonicTransfer.Memory

end

end OAI.MathematicalPhysics.NavierStokes
