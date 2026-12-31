module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Emission

/-!
# Light elimination and plane inversion

Solving the projected equation in light gauge on a glider plane;
see F E2, "The light gauge", and "The periodic oscillator".
After the auxiliary equations are solved there are two scalar
equations in circular polarization. This file gives elimination
recipes and properties, and plane inversion laws.

The plane inversion estimates include square-energy estimates at
a normalization where the axial frequency has the full angular
scale of the frequency window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

namespace Hermite

/-- Size properties of the matched coefficient. -/
structure SizeLaw : Prop where
  positive {h : K} (hi : IntK h) (hp : 0 ≤ h) : 0 < size h.sqrt h
  inverse {h : K} (hi : IntK h) (hp : 0 ≤ h)
    {P : ℝ} (hP : 0 ≤ P) (hl : Price (-P) h) :
    Price (-(P / 2)) (size h.sqrt h)⁻¹
  lifts : LiftsOn (fun h : K => (size h.sqrt h)⁻¹) {h | IntK h ∧ 0 ≤ h}

end Hermite

namespace Plane

variable (p : Plane)

/-! ## Auxiliary elimination

For a symmetric source `f` we want a field `u` in light gauge with

    L u + f

vanishing on the light tests (i.e., the components away from the
`U` row and column). First we do three triangular steps, leaving just
a residual on the circular screen components. All steps have pivots
a nonzero conditioned factor times `q²`, with `q` the axial frequency.
-/

/-- Circular screen component. -/
def component (σ : K) (u : MF) (X : K4) : KC :=
  EE.pair (circ (-σ) ((p.A (X 3))⁻¹)) (u X)

/-- Circular screen density. -/
def toneDen (σ : K) (v : K4 → KC) : MF :=
  fun X => (p.A (X 3) * p.clockRate (X 3)) • v X • circ σ ((p.A (X 3))⁻¹)

/-- Extract a tone from a residual. -/
def toneGet (σ : K) (f : MF) (X : K4) : KC :=
  (p.A (X 3) * p.clockRate (X 3))⁻¹ • EE.pair (circ (-σ) (p.A (X 3))) (f X)

/-- First correction. Its `33` equation tests the screen trace:

    L(u)^{33} = A q² (u₀₀/A² + u₂₂).
-/
def traceFix (l : Label) (f : MF) : MF :=
  fun X =>
    let a := p.A (X 3)
    let t := (-(2 * a * l.q ^ 2)⁻¹) • (f X 3 3)
    !![a ^ 2 • t, 0, 0, 0; 0, 0, 0, 0; 0, 0, t, 0; 0, 0, 0, 0]

/-- Mixed correction. The `03` and `23` equations have negative pivots. -/
def mixFix (l : Label) (f : MF) : MF :=
  fun X =>
    let a := p.A (X 3)
    let y := (a / l.q ^ 2) • (f X 0 3)
    let z := (a * l.q ^ 2)⁻¹ • (f X 2 3)
    !![0, 0, 0, y; 0, 0, 0, 0; 0, 0, 0, z; y, 0, z, 0]

/-- Longitudinal correction using the screen-trace test. -/
def lastFix (l : Label) (f : MF) : MF :=
  fun X =>
    let a := p.A (X 3)
    let t := (-(2 * a * l.q ^ 2)⁻¹) • (a ^ 2 • (f X 0 0) + f X 2 2)
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, t]

/-- Auxiliary solution, with circular components zero. -/
def aux (l : Label) (f : MF) : MF :=
  let v := p.traceFix l f
  let u := v + p.mixFix l (p.rest.L v + f)
  u + p.lastFix l (p.rest.L u + f)

/-- Reduced forcing: circular residual of the auxiliary solution. -/
def forcing (l : Label) (σ : K) (f : MF) : K4 → KC :=
  p.toneGet σ (p.rest.L (p.aux l f) + f)

/-- Light-gauge reduction laws at a label. -/
structure LightLaws (l : Label) : Prop where
  extension {σ} (hσ : σ = 1 ∨ σ = -1) {v} (hv : Profile l v) :
    Profile l (p.extend l σ v) ∧ Light (p.extend l σ v)
  component_ext {σ} (hσ : σ = 1 ∨ σ = -1) (v) :
    p.component σ (p.extend l σ v) = v ∧ p.component (-σ) (p.extend l σ v) = 0
  density {σ} (hσ : σ = 1 ∨ σ = -1) {v} (hv : Profile l v) :
    keepOff 1 (p.rest.L (p.extend l σ v)) = p.toneDen σ (p.osc l σ v)
  auxiliary {f} (hf : Profile l f) (hs : SymF f) :
    Profile l (p.aux l f) ∧ Light (p.aux l f)
  component_aux {σ} (hσ : σ = 1 ∨ σ = -1) (f) :
    p.component σ (p.aux l f) = 0
  residual {f} (hf : Profile l f) (hs : SymF f) :
    keepOff 1 (p.rest.L (p.aux l f) + f) =
      p.toneDen 1 (p.forcing l 1 f) + p.toneDen (-1) (p.forcing l (-1) f)
  recover {f} (hf : Profile l f) (hs : SymF f)
    {u} (hu : Profile l u) (hl : Light u)
    {r v}
    (h : keepOff 1 (p.rest.L u + f) = p.toneDen 1 r + p.toneDen (-1) v) :
    u = p.aux l f + p.extend l 1 (p.component 1 u) + p.extend l (-1) (p.component (-1) u) ∧
    p.osc l 1 (p.component 1 u) + p.forcing l 1 f = r ∧
    p.osc l (-1) (p.component (-1) u) + p.forcing l (-1) f = v

end Plane

/-! ## Energy -/

namespace Mode

/-- L² energy price, on the section. -/
def Energy (p : ℝ) (u : K4 → KC) : Prop :=
  Price (2 * p) (pave fun X => (u X).re ^ 2 + (u X).im ^ 2)

/-- Componentwise energy price. -/
def Energies (p : ℝ) (u : MF) : Prop :=
  ∀ i j, Energy p (fun X => u X i j)

open scoped ComplexConjugate

/-- Energy calculus. -/
structure EnergyLaws : Prop where
  zero (p : ℝ) : Energy p 0
  add {l : Label} {u v : K4 → KC} (hu : Profile l u) (hv : Profile l v)
    {p} : Energy p u → Energy p v → Energy p (u + v)
  star {l : Label} {u : K4 → KC} (hu : Profile l u)
    {p} : Energy p u → Energy p (fun X => conj (u X))
  mul {l : Label} {u : K4 → KC} (hu : Profile l u)
    {f : K4 → KC} (hf : Reg f)
    {p q} (h : ∀ X, u X ≠ 0 → Price q (f X)) :
    Energy p u → Energy (p + q) (f * u)
  pairing {l l' : Label} {u v : K4 → KC} (hu : Profile l u) (hv : Profile l' v)
    {f : K4 → KC} (hf : Reg f)
    {p p' q} (h : ∀ X, u X ≠ 0 → Price q (f X)) :
    Energy p u → Energy p' v → Price (p + p' + q) (pave fun X => f X * u X * v X)

/-! ## Balance

Here `R` is the largest cost of a derivative in the window.
Work at the scale where the charge has exact cost `R`.
-/

/-- Scale and frequency conditions. -/
structure Balanced (w P R : ℝ) (l : Label) : Prop extends FitsWindow w P R l where
  scale : ExactPrice (-R) l.q

/-- A note in the spectral window. -/
structure Member (P R : ℝ) (n : Note) : Prop where
  valid : n.Valid
  level : Price (-P) n.level
  key : Price (-R) n.key

/-- A gap outside one voice. -/
def GapOff (p : Plane) (P : ℝ) (l : Label) (i : Voice) (g : ℝ) : Prop :=
  ∀ j : Voice, j.Valid l → j ≠ i → Price (-P) j.level → Low g (p.Λ (l.note j))

/-- Column estimates. -/
structure Members (p : Plane) (P R : ℝ) (l : Label) (n : Note) : Prop where
  wave : Window P R l (p.wave n)
  wave_energy : Energies 0 (p.wave n)
  dual : Window P R l (p.dual n)
  dual_energy : Energies 0 (p.dual n)
  ne : p.dual n ≠ 0

/-- Gapped solve, including an energy estimate for zero observation. -/
structure Gapped (p : Plane) (P R : ℝ) (l : Label) (Y : MF) (g : ℝ) : Prop where
  pass : p.rest.Pass l Y (Window P R l) (g + 4 * R)
  gain {f} (hf : Window P R l f) (hs : SymF f) {r} (he : Energies r f) :
    Energies (r + R - g) (p.rest.answer Y f 0).1
  second {f} (hf : Window P R l f) (hs : SymF f) {r} (he : Energies r f) :
    Price r (p.rest.answer Y f 0).2

/-- Estimates at a balanced window. -/
structure InBalance (p : Plane) (w P R : ℝ) (l : Label) : Prop where
  deriv {u : K4 → KC} (hu : Window P R l u) (i : Fin 4)
    {r} : Energy r u → Energy (r - R) (Cal.D i u)
  of_price {u : K4 → KC} (hu : Window P R l u)
    {r} : Price r u → Energy r u
  price {u : K4 → KC} (hu : Window P R l u)
    {r} : Energy r u → Price (r - 2 * R) u
  member {i : Voice} (hi : i.Valid l) (h : Member P R (l.note i)) :
    Members p P R l (l.note i)
  vacant {g : ℝ} (hg : 0 ≤ g)
    (gap : ∀ i : Voice, i.Valid l → Price (-P) i.level → Low g (p.Λ (l.note i))) :
    Gapped p P R l 0 g
  retained {i : Voice} (hi : i.Valid l) (h : Member P R (l.note i))
    {g : ℝ} (hg : 0 ≤ g)
    (gap : GapOff p P l i g) :
    Gapped p P R l (p.dual (l.note i)) g
  modulo_low {S : ℝ} (small : S ≤ P) (fit : FitsWindow w S S l)
    {g : ℝ} (hg : 0 ≤ g)
    (gap : ∀ i : Voice, i.Valid l → Price (-P) i.level →
      Price g (p.Λ (l.note i)) → Price (-S) i.level)
    {f} (hf : Window P R l f) (hs : SymF f)
    {r} (he : Energies r f) :
    ∃ u, Window P R l u ∧ Light u ∧ Energies (r + R - g) u ∧
      Wide S l (keepOff 1 (p.rest.L u + f))

open Emission

/-- Analytic dependence for a gapped inversion with narrow oscillator
energy. The pointwise hypotheses allow varying twist. -/
structure BalanceArc (p : Plane) (R : ℝ) (n : K → Note) : Prop where
  dual : StripArc (fun z => (n z).key) (fun z => p.dual (n z))
  wave : StripArc (fun z => (n z).key) (fun z => p.wave (n z))
  answer {f : K → MF} {a : K → KC}
    (source : ∀ z ∈ delta, Window 0 R (n z).lab (f z) ∧ SymF (f z))
    (hf : StripArc (fun z => (n z).key) f) (ha : Arc a)
    (bounded : ∃ r : ℝ, ∀ z ∈ delta, Price r (f z) ∧ Price r (a z)) :
    let ans z := p.rest.answer (p.dual (n z)) (f z) (a z)
    StripArc (fun z => (n z).key) (fun z => (ans z).1) ∧
    Arc (fun z => (ans z).2)

/-- Plane elimination and inversion at a valid plane. -/
structure PlaneSolver (p : Plane) (w : ℝ) : Prop where
  light {l : Label} (charge : l.q ≠ 0) : p.LightLaws l
  balance {l : Label} {P R : ℝ} (h : Balanced w P R l) :
    InBalance p w P R l
  arc {R : ℝ} {n : K → Note} (hn : Arc n) {g : ℝ} (hg : 0 ≤ g)
    (cond : ∀ z ∈ delta,
      Balanced w 0 R (n z).lab ∧ Member 0 R (n z) ∧
      (n z).level = 0 ∧ (n z).spin = (n 0).spin ∧
      Price g (p.Λ (n z)) ∧ GapOff p 0 (n z).lab (n z).2 g) :
    BalanceArc p R n

end Mode

/-- Spectral analysis and light reduction (for building the mode theory). -/
class LightTheory : Prop where
  hermite [Zoom] : Hermite.Laws
  size [Zoom] : Hermite.SizeLaw
  spectral [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w) : p.SpectralLaws w
  energy [Zoom] : Mode.EnergyLaws
  plane [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w) : Mode.PlaneSolver p w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
