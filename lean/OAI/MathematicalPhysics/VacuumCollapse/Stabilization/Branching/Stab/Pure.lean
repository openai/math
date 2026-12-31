module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Baffle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Contract for the pure-tape solver

See Hc (pure solutions). Use finitely many feedback controls (tape columns),
a square test and probe augmentation at an ordinary reference station.
The test here is solely on genuine linearized solutions. Gives local
solvability including detuning, with variation estimates. In particular,
for certain secants between nearby stations we can identify the coefficients
and fields to first order using the matched ordinary linear solution.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg

/-- The part paired with coefficients for evaluation by probes. -/
def Take.body {θ : Turf} (τ : Take θ) : Body θ := .mk τ.u τ.slots

namespace Pure

open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf} {n m : ℕ}

/-! ## Pins and square test -/

inductive Probe (θ : Turf) (n : ℕ)
| coeff (i : Fin n)
| field (t : ℝ) (x : V 3) (g : Ten ℝ →ₗ[ℝ] ℝ)
| slot (t : ℝ) (g : Cusp.Slots θ →ₗ[ℝ] ℝ)

def Probe.read : Probe θ n → (V n × Body θ) →ₗ[ℝ] ℝ
| .coeff i => LinearMap.proj i ∘ₗ LinearMap.fst ..
| .field t x g => g ∘ₗ LinearMap.proj x ∘ₗ LinearMap.proj t ∘ₗ Body.u ∘ₗ LinearMap.snd ..
| .slot t g => g ∘ₗ LinearMap.proj t ∘ₗ Body.slots ∘ₗ LinearMap.snd ..

def pins (p : Fin m → Probe θ n) : (V n × Body θ) →ₗ[ℝ] V m :=
  LinearMap.pi (fun i => (p i).read)

theorem pins_apply (p : Fin m → Probe θ n) (x : V n × Body θ) (i : Fin m) :
    pins p x i = (p i).read x := rfl

def wind (cs : Fin n → Page) : V n →ₗ[ℝ] Page :=
  ∑ i, (LinearMap.proj i).smulRight (cs i)

theorem wind_apply (cs : Fin n → Page) (a : V n) :
    wind cs a = ∑ i, a i • cs i :=
  LinearMap.sum_apply ..

/-- Square at the reference. The columns must also be admissible. -/
structure Square [Tracks] (τ : Take θ) (r : Gear.Rack) (cs : Fin n → Page)
    (p : Fin m → Probe θ n) : Prop where
  count : r.nodes.card + m = n
  inj (a : V n) (s : Song θ) :
    τ.Loop (wind cs a) s → τ.dtune r s.u = 0 → pins p (a, s.body) = 0 →
    a = 0 ∧ s = 0

/-! ## Solver problem -/

@[ext]
structure Input (r : Gear.Rack) (n m : ℕ) where
  setup : Ha.Setup
  k : ℝ
  rates : Frame.Rates
  tape : Page
  col : Fin n → Page
  gap : r.nodes → ℝ
  test : V m

def center (τ : Take θ) (r : Gear.Rack) (cs : Fin n → Page) (p : Fin m → Probe θ n) :
    Input r n m where
  setup := τ.setup
  k := τ.k
  rates := τ.rates
  tape := τ.tape
  col := cs
  gap := 0
  test := pins p (0, τ.body)

variable {r : Gear.Rack}

def Legal (τ : Take θ) (k : ℝ) (g : r.nodes → ℝ) : Prop :=
  (k = 0 ∧ g = 0) ∨ (1 ≤ k ∧ ‖g‖ * Real.log (max k 2) ≤ θ.Λ * τ.P / 10 ^ 6)

structure Halo (τ : Take θ) (cs : Fin n → Page) (p : Fin m → Probe θ n)
    (x : Hy (Input r n m)) : Prop where
  right : Ev (x.setup.RightI ⊤ τ.P)
  setup : Ha.Setup.Approx (2 * θ.S) τ.setup x.setup
  freq : x.k⁻¹ ≺₀ 1
  rates : ‖x.rates - τ.rates‖ ≺₀ 1
  legal : Ev (Legal τ x.k x.gap)
  baffle : Ev (x.k ≠ 0) → r.Baffled θ τ.P τ.I τ.damp
  tape : ∃ R : ℝ, 0 < R ∧ x.tape - τ.tape ≺₀g[Page.ink (Page.cost θ) R] 1
  col (i : Fin n) : ∃ R : ℝ, 0 < R ∧ x.col i - cs i ≺₀g[Page.ink (Page.cost θ) R] 1
  gap : ‖x.gap‖ ≺₀ 1
  test : ‖x.test - pins p (0, τ.body)‖ ≺₀ 1

structure Solution [Cusp.Engine] (τ : Take θ) (p : Fin m → Probe θ n)
    (x : Input r n m) (a : V n) (σ : Take θ) : Prop where
  period : σ.P = τ.P
  damp : σ.damp = τ.damp
  cut : σ.cut = τ.cut
  setup : σ.setup = x.setup
  freq : σ.k = x.k
  rates : σ.rates = x.rates
  tape : σ.tape = x.tape + wind x.col a
  tune : σ.tune r = fun i => -(x.gap i ^ 2)
  test : pins p (a, σ.body) = x.test
  on : σ.On

/-! ## Variation conditions -/

structure Boxed (τ : Take θ) (cs : Fin n → Page) (p : Fin m → Probe θ n)
    (B : Hy Ultra.Box) (x : HC (Input r n m)) : Prop where
  dim : Ev (B.dim ≤ 8)
  halo (s : Hy (Finset ℕ)) : Ev (s ⊆ B.axes) → Halo τ cs p (vertex s x)
  setup : Ev (∃ u : Ha.Setup, B.At (x.setup = u))
  two : Ev (∃ a b : ℝ, B.At (x.k = a ∨ x.k = b))
  freq : x.k⁻¹ ≲g[Gauge.ofNorm.box B] 1
  rates : x.rates ≲g[Gauge.ofNorm.box B] 1
  tape : x.tape ≲g[(Page.gauge (Page.cost θ)).box B] 1
  col (i : Fin n) : x.col i ≲g[(Page.gauge (Page.cost θ)).box B] 1
  gap : x.gap ≲g[Gauge.ofNorm.box B] 1
  test : x.test ≲g[Gauge.ofNorm.box B] 1

structure Secant [Tracks] (τ : Take θ) (cs : Fin n → Page) (p : Fin m → Probe θ n)
    (x y : Hy (Input r n m)) (δ : Hy ℝ) (u : Page) (b : V n) (s : Song θ) : Prop where
  left : Halo τ cs p x
  right : Halo τ cs p y
  setup : Ev (y.setup = x.setup)
  freq : Ev (y.k = x.k)
  rates : Ev (y.rates = x.rates)
  col : Ev (y.col = x.col)
  step : Ev (0 < δ ∧ δ ≤ 1)
  adm : ∃ R : ℝ, 0 < R ∧ Page.In R u
  loop : τ.Loop (u + wind cs b) s
  tune : τ.dtune r s.u = 0
  tape : δ⁻¹ • (y.tape - x.tape) - u ≺₀g[Page.gauge (Page.cost θ)] 1
  gap : ‖δ⁻¹ • (y.gap - x.gap)‖ ≲ 1
  test : ‖δ⁻¹ • (y.test - x.test) - pins p (b, s.body)‖ ≺₀ 1

/-! ## Local solvability -/

abbrev Deck (θ : Turf) (r : Gear.Rack) (n m : ℕ) :=
  Input r n m → V n × Take θ

structure Law [Cusp.Engine] [Tracks] (τ : Take θ)
    (cs : Fin n → Page) (p : Fin m → Probe θ n) (d : Deck θ r n m) : Prop where
  center : d (center τ r cs p) = (0, τ)
  halo {x : Hy (Input r n m)} :
    Halo τ cs p x →
    Ev (Solution τ p x (d x).1 (d x).2) ∧
    ‖(d x).1‖ ≺₀ 1 ∧ τ.Near (d x).2
  box {B : Hy Ultra.Box} {x : HC (Input r n m)} :
    Boxed τ cs p B x →
    (d x).1 ≲g[Gauge.ofNorm.box B] 1 ∧
    (d x).2.image ≲g[(Take.brightness θ).box B] 1
  secant {x y : Hy (Input r n m)} {δ : Hy ℝ} {u : Page} {b : V n} {s : Song θ} :
    Secant τ cs p x y δ u b s →
    ‖δ⁻¹ • ((d y).1 - (d x).1) - b‖ ≺₀ 1 ∧
    δ⁻¹ • ((d y).2.u - (d x).2.u) - s.u ≺₀g[Ground.Iso θ.sound Set.univ] 1

end Pure

open Stab.Pure

class PureAPI [Cusp.Engine] [Tracks] [Gear.Climate] : Prop where
  solve {θ : Turf} {τ : Take θ} {r : Gear.Rack} {n m : ℕ} {cs : Fin n → Page}
    {p : Fin m → Probe θ n} :
    τ.Tuned r → Square τ r cs p → (∀ i, ∃ R : ℝ, 0 < R ∧ Page.In R (cs i)) →
    ∃ d : Deck θ r n m, Law τ cs p d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
