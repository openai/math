module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Silence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.CenterSlant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Sob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Ops

/-!
# Parametrix engine on weighted cylinders

Cf. PRS I.F–I.G, using also the branching parametrix method
(`Render`). We work throughout on the entire punctured cylinder.
The weights are permitted size: the physical cylinder field is Ω
times our unknown, and all operators are written in this frame.
This includes a way of handling a Minkowski core: there we can use a
rapidly vanishing weight; in particular both ends in this formalism
can be treated with cylinder tools.

* `Pattern` and `L`: system in the weighted frame. Gauge block
  fixed; metric and optionally launch controls. No cap allowed.
* `CompactDense`: low-frequency solvability test in the center; on
  compactly supported forcing. `TwistDense`: corresponding test at
  stationary profiles.
* `Stock`: backgrounds admitted by the engine. Stated at a
  hyper-background (so includes uniformity issues). One can be at a
  centered profile with the compact test; or at a stationary profile,
  and on shifts far from center only stationary profiles are allowed.
  Profiles for the local part of the system use pointwise convergence
  and derivative bounds. The gas part has its own smoothing and
  convergence hypotheses. Each profile must also have the weighted
  damping property needed for high frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Render Ultra Cyl Set
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache

structure Pattern where
  d : Data
  Ω : Weight
  gas : Seed → Tensor

abbrev Body := Tensor × BlockField × VField

def bodyC (n : ℕ) : Gauge Body :=
  (cdGauge n).prod ((cdGauge n).prod (cdGauge n))

namespace Pattern

def vac (g : Tensor) (b : BlockField) (Ω : Weight) : Pattern :=
  ⟨((g, 0), 0, b), Ω, fun _ => 0⟩

variable (P : Pattern)

-- Of d only these slots are used; the larger data type lets users retain
-- other information when working with the same system.

abbrev g : Tensor := P.d.1.1
abbrev b : BlockField := P.d.2.2
abbrev w : VField := P.Ω.omega

abbrev body : Body := (P.g, P.b, P.w)

def L (x : Ctrl) : Force :=
  (P.Ω.val⁻¹ • (gravLin P.g (P.Ω.val • x.1.1) +
    gaugeZ P.b (gaugeC P.b (P.Ω.val • x.1.1) - P.Ω.val • x.2.2)) - P.gas x.1, 0)

def M (j : Tensor) (x : Ctrl) : Force :=
  P.L x + (P.Ω.val⁻¹ •
    (gravPrin (P.g + j) (P.Ω.val • x.1.1) - gravPrin P.g (P.Ω.val • x.1.1)), 0)

attribute [irreducible] L M

lemma M_zero (x : Ctrl) : P.M 0 x = P.L x := by
  rw [M, add_zero, sub_self, smul_zero]
  exact add_zero _

def Coherent (p : ℕ) : Prop :=
  Loops p P.body ∧ ∀ e, (Gas.srcG 1 8).mem e → P.gas (scroll p e) = scroll p (P.gas e)

theorem Coherent.vac {p : ℕ} {g : Tensor} {b : BlockField} {Ω : Weight}
    (hl : Loops p (g, b, Ω.omega)) : (vac g b Ω).Coherent p :=
  ⟨hl, fun _ _ => (map_zero _).symm⟩

end Pattern

def TwistDense (c : Mode) (p : ℕ) (P : Pattern) : Prop :=
  ∀ (z : Circle) (f : Fin 2 → Force), LoopTwist p z f →
    (∀ i m, (forceC c m).mem (f i)) →
    ∀ ε > (0 : ℝ), ∃ x : Fin 2 → Ctrl, LoopTwist p z x ∧
      (∀ i m, (ctrlC c m).mem (x i)) ∧
      ∀ i, forceC c (200 + baseLevel) (P.L (x i) - f i) ε

def CompactDense (c : Mode) (P : Pattern) : Prop :=
  ∀ f : Force, (∀ m, (forceC c m).mem f) → SilentForce f → HushForce f →
    ∀ ε > (0 : ℝ), ∃ x : Ctrl, (∀ m, (ctrlC c m).mem x) ∧
      SilentCtrl x ∧ HushCtrl x ∧ forceC c (200 + baseLevel) (P.L x - f) ε

/-- Gas gains a little over a first-order operator. -/
structure Cool (k : ℕ) (gas : Hy (Seed → Tensor)) : Prop where
  linear : Ev (LinOn (Gas.srcG 1 8) gas)
  smoothing {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (k : ℝ)) {e : Hy Seed} {r : Hy ℝ}
    (hm : Ev ((Gas.srcG 1 12).mem e)) (he : e ≲g[Gas.srcH s] r) :
    gas e ≲g[hLoc (s + 1/1000)] r

/-- A log-growth estimate at stationary profiles, used with twist analysis.
Regularity indices here need not be sharp. -/
def LogReg (gas : Seed → Tensor) : Prop :=
  let j := 50 + baseLevel
  ∃ C > 0, ∀ (e : Seed) (r : ℝ), 0 ≤ r → (Gas.srcG 1 (j + 8)).mem e →
    (∀ x, x ≠ 0 → cnorm (j + 8) e.1 x ≤ r * (1 + |ell x|)) →
    (∀ y p, y ≠ 0 → Gas.pnorm (j + 8) e.2 y p ≤ r * (1 + |ell y|)) →
    ∀ x, x ≠ 0 → cnorm j (gas e) x ≤ C * r * (1 + |ell x|)

/-- Convergence along a profile, tested on regular convergent inputs. -/
def Transfers (gas : Hy (Seed → Tensor)) (i : Hy ℤ) (gas₀ : Seed → Tensor) : Prop :=
  ∀ (e : Hy Seed) (e₀ : Seed),
    (e ≲g[Gas.srcG 1 50] 1) → (Gas.srcG 1 50).mem e₀ →
    Near (𝓝 e₀) (scroll i e) → Near (𝓝 (gas₀ e₀)) (scroll i (gas e))

structure Sample (c : Mode) (k : ℕ) (P : Hy Pattern) (i : Hy ℤ) (Q : Pattern) : Prop where
  proper : Q.Ω.Proper
  reg : (bodyC (baseReg c k)).mem Q.body
  good : Good Q.g
  pos : Q.b.Pos
  slant : Slant k Q.Ω Q.g
  near : Near (𝓝 Q.body) (scroll i P.body)
  transfers : Transfers P.gas i Q.gas

structure Season (c : Mode) (p k : ℕ) (Q : Pattern) : Prop where
  coherent : Q.Coherent p
  dense : TwistDense c p Q
  cool : Cool k Q.gas
  transfers : Transfers Q.gas 0 Q.gas
  growth : LogReg Q.gas

/-- Datacenter and ends tests with one exceptional center `i₀`. -/
structure Stock (c : Mode) (p k : ℕ) (i₀ : Hy ℤ) (P : Hy Pattern) : Prop where
  hα : c.α = 2
  hp : 0 < p
  hk : 100 + densityLevel ≤ k
  reg : P.body ≲g[bodyC (baseReg c k)] 1
  control : ∃ C : ℝ, Ev (P.Ω.Control 3 C)
  cool : Cool k P.gas
  central : ∃ Q, Sample c k P i₀ Q ∧ (CompactDense c Q ∨ Season c p k Q)
  abroad (i : Hy ℤ) (huge : ∀ n : ℕ, Ev (n < i.natAbs)) :
    ∃ Q, Sample c k P (i₀ + i * p) Q ∧ Season c p k Q

theorem Cool.zero {k : ℕ} : Cool k (fun _ => 0) where
  linear := .of_forall (LinOn.linear Gas.srcG_valid 0)
  smoothing _ _ _ _ _ := hLoc_valid.evValid.zero

theorem LogReg.zero : LogReg (fun _ => 0) := by
  refine ⟨1, one_pos, fun _ r hr _ _ _ x _ => ?_⟩
  rw [cnorm_zero_fun]
  positivity

theorem Transfers.zero {i : Hy ℤ} : Transfers (fun _ => 0) i (fun _ => 0) := by
  intros e e₀ _ _ _
  simp only [map_zero]
  exact tendsto_const_nhds

theorem Season.vac {c : Mode} {p k : ℕ} {g : Tensor} {b : BlockField} {Ω : Weight}
    (hl : Loops p (g, b, Ω.omega))
    (hd : TwistDense c p (Pattern.vac g b Ω)) :
    Season c p k (Pattern.vac g b Ω) :=
  ⟨.vac hl, hd, .zero, .zero, .zero⟩

/-! ## Parametrix -/

open Render.High

abbrev Meter := Tensor → Force →ₗ[ℝ] Ctrl

def Meter.err (Q : Meter) (P : Pattern) (j : Tensor) (f : Force) : Force :=
  f - P.M j (Q j f)

/-- Levels in a mixed estimate, with extra small factor in the top slot.
`top` matters especially for high regularity restoration in vacuum. -/
structure Pair (k : ℕ) (P : Hy Pattern) (δ : Hy ℝ) (a s : ℝ) : Prop where
  low : a ∈ Icc (baseLevel : ℝ) (baseLevel + 30 : ℝ)
  high : s ∈ Icc a (k : ℝ)
  pos : Ev (0 < δ)
  tiny : δ ≺ 1
  top : δ • P.body ≺₀g[bodyC (8 + ⌈s⌉₊)] 1

structure MeterLaw (c : Mode) (k : ℕ) (P : Hy Pattern) (S : Finset ℝ)
    (ε : ℝ) (Q : Hy Meter) : Prop where
  silent : Ev (∀ j f, SilentForce f → SilentCtrl (Q j f))
  hush : Ev (∀ j f, HushForce f → HushCtrl (Q j f))
  bound {j : Hy Tensor} (hj : j ≺₀g[metricH baseLevel] 1)
    (l : ℕ) {s : ℝ} (hs : 20 ≤ s)
    {f : Hy Force} {r : Hy ℝ} (hf : f ≲g[forceH c s] r) :
    Q j f ≲g[ctrlH c l s] r
  lip {j j' : Hy Tensor} {η : Hy ℝ}
    (hj : j ≺₀g[metricH baseLevel] 1)
    (hj' : j' ≺₀g[metricH baseLevel] 1)
    (hdiff : j - j' ≲g[metricH baseLevel] η)
    (l : ℕ) {s : ℝ} (hs : 20 ≤ s)
    {f : Hy Force} {r : Hy ℝ} (hf : f ≲g[forceH c (s+1)] r) :
    Q j f - Q j' f ≲g[ctrlH c l s] (η * r)
  contract {δ : Hy ℝ} {a s : ℝ} (hp : Pair k P δ a s)
    (ha : a ∈ S) (hs : s ∈ S)
    {j : Hy Tensor} (hj : j ≺₀g[metricMix δ a s] 1) :
    Ev (∀ ⦃f : Force⦄ ⦃r : ℝ⦄, forceMix c δ a s f r →
      forceMix c δ a s (Q.err P j f) (ε * r))

class MeterAPI : Prop where
  meter {c p k} {i₀ : Hy ℤ} {P : Hy Pattern}
    (h : Stock c p k i₀ P) (S : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Hy Meter, MeterLaw c k P S ε Q
  op_linear {c p k} {i₀ : Hy ℤ} {P : Hy Pattern}
    (h : Stock c p k i₀ P) :
    Ev (∀ j, LinOn (ctrlC c 8) (P.M j))
  op_bound {c p k} {i₀ : Hy ℤ} {P : Hy Pattern}
    (h : Stock c p k i₀ P)
    {δ : Hy ℝ} {a s : ℝ} (hp : Pair k P δ a s)
    {j : Hy Tensor} (hj : j ≺₀g[metricMix δ a s] 1)
    {x : Hy Ctrl} {r : Hy ℝ}
    (hx : x ≲g[ctrlMix c (30 + k) δ (a+1) (s+1)] r) :
    P.M j x ≲g[forceMix c δ a s] r
  op_lip {c p k} {i₀ : Hy ℤ} {P : Hy Pattern}
    (h : Stock c p k i₀ P)
    {δ : Hy ℝ} {a s : ℝ} (hp : Pair k P δ a s)
    {j j' : Hy Tensor} {η : Hy ℝ}
    (hj : j ≺₀g[metricMix δ a s] 1)
    (hj' : j' ≺₀g[metricMix δ a s] 1)
    (hdiff : j - j' ≲g[metricMix δ a s] η)
    {x : Hy Ctrl} {r : Hy ℝ}
    (hx : x ≲g[ctrlMix c (30 + k) δ (a+1) (s+1)] r) :
    P.M j x - P.M j' x ≲g[forceMix c δ a s] (η * r)

/-- For statistical use, also supply the kit for one fixed system. The
patch tests and patches of modified output still use the *unweighted*
operator; it is only the test of the full solution whose operator is
`P.L`. No periodicity request here (kit period set to zero). -/
class TankAPI : Prop where
  tank {c p k} {i₀ : Hy ℤ} {P : Pattern} (h : Stock c p k i₀ P) (hc : c.gas = true)
    (st : Micro.Stencil 4)
    (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Icc (1/2 : ℝ) (k : ℝ)) (h20 : (20 : ℝ) ∈ S)
    (l m : ℕ) (hm : 1000000 ≤ m) (hk : m ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Kit, Q.cfg.stencil = st ∧
      KitLawWith (fun _ => P.L) c 0 k {P.d} S l m ε Q ∧ SilentKit P.d Q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine
