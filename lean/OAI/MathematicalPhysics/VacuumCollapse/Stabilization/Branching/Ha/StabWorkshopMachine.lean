module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWorkshopShop
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp
public import Mathlib.Tactic.IrreducibleDef
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Linear evolution machines

These are used to build the stabilizations, renewal problems and first
variation theory (Ha, He, Hg...). A machine has the coefficients for a
linear wave, a choice whether/how to paraproduct it, and optional terms for
damping (as in Hc8) and for feedback (with a delay). Its admissibility
hypothesis includes the compatibility with the chamber structure of `Shop`.

* `Ha.Machine`: the data. `Machine.Regular` plus alignment with the initial
  time allow running it.
* `Machine.raw`: literally apply the residual operator. Use on classical fields.
* `Machine.op`: a linear extension to everything.
* `Machine.Sol`: predicate of being a classical solution with given source,
  as a canonical representative on the chamber, for a slab in time.
* `Machine.solve`: linear solution operator for the initial value problem (IVP).
* `Machine.cycle`: final trace for the homogeneous problem.
* `Machine.Runs`, `Machine.Estimate`: internal wellposedness and estimate
  predicates. `Runs` for IVP baseline existence/uniqueness; `Estimate` for
  Sobolev level upgrades and estimates, also for estimates low down by
  measuring high data in a low spatial norm.

See (`Shop`) for gauge conventions.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Delay

variable {I : Type}

def off : Delay I := ⟨0, 0, 0, 0⟩

def Aligned (d : Delay I) (a : ℝ) : Prop :=
  d.count ≠ 0 → ∃ n : ℤ, a = n * d.span

structure Periodic (d : Delay I) (P : ℝ) : Prop where
  aligned : d.Aligned P
  sensor : ∀ i < d.count, Function.Periodic (d.sensor i) P
  sender : ∀ i < d.count, Function.Periodic (d.sender i) P

variable [Fintype I]

structure Regular (d : Delay I) (c : Shop) (r : ℝ) (T : Set ℝ) (C : ℝ) : Prop where
  count : d.count ≤ C
  schedule : d.count ≠ 0 → 0 < d.span ∧ ∃ pad > 0, d.Timed pad
  sensor : ∀ i < d.count, WS 0 0 T (d.sensor i) C
  cont : ∀ i < d.count, ContinuousOn (d.sensor i).uncurry {p | p 0 ∈ T}
  sender : ∀ i < d.count, c.force (r + 1) T (d.sender i) C

def readingL (d : Delay I) (n : ℤ) (i : ℕ) : Ground (I → ℝ) →ₗ[ℝ] ℝ :=
  total (fun u => u.Class 1 (first d.span n)) (fun u => d.readings u n i)

def actL (d : Delay I) : Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) :=
  LinearMap.pi fun t =>
    ∑ i ∈ Finset.range d.count, (d.readingL (slabNo d.span t) i).smulRight (d.sender i t)

end Delay

/-- Data of a linear evolution. -/
structure Machine (I : Type) where
  lc : Ground (WJ.LC I ℝ)
  choice : WaveChoice 3
  damp : He.Damp
  k : ℝ
  delay : Delay I
deriving Inhabited

namespace Machine

variable {I : Type} (l : Machine I)

def free : Machine I := { l with delay := Delay.off }

def NoDelay : Prop := l.delay.count = 0

abbrev Aligned := l.delay.Aligned

/-- Pure para machine (no delay). -/
def Para : Prop := l.choice ≠ .actual ∧ l.NoDelay

structure Periodic (P : ℝ) : Prop where
  lc : Function.Periodic l.lc P
  pulse : Function.Periodic l.damp.pulse P
  delay : l.delay.Periodic P

def w : ℝ → WC 3 I :=
  fun t x => (l.lc t x).toComplex

def g : V 4 → Mat 4 4 :=
  fun p => (l.lc.uncurry p).a⁻¹

/-- Is level s available? -/
def Reaches (r s : ℝ) : Prop := s ≤ r + 1 ∨ l.Para

/-- Minimum regularity for machine theory. -/
def threshold : ℝ := 50000

variable [Fintype I]

/-- Regularity and compatibility on a slab.

* Hyperbolic, spatial Sobolev bounds at level r, principal derivative bound
  at a fixed level.
* Chambers are backward-invariant; admissibility of the para choices and
  of damping.
* Delay sensor/sender windows. -/
structure Regular (c : Shop) (r : ℝ) (T : Set ℝ) (C : ℝ) : Prop where
  reg : threshold ≤ r
  path : WC.PathReg T r C l.w
  principal : WC.PrincipalReg T threshold C l.w
  shop : c.Good
  out : Shop.Past l.g T (fun _ => c.out)
  inner : Shop.Past l.g T c.inner
  choice : l.choice.Good
  stencil : ∀ cfg p, l.choice = .para cfg p →
    c.Accepts cfg.stencil ∧ c.Accepts p.stencil
  damp : ∃ P > 0, l.damp.Good P
  k : 0 ≤ l.k
  pad : l.k ≠ 0 → tsupport l.damp.pad ⊆ c.out ∧
    ∀ t ∈ T, Disjoint (tsupport l.damp.pad) (c.inner t)
  delay : l.delay.Regular c r T C

/-- Machine residual, including instantaneous terms and delay. -/
def raw (u : Ground (I → ℝ)) : Ground (I → ℝ) :=
  l.choice.op l.lc u + l.damp.op l.k u + l.delay.act u

/-- Instantaneous part, linear extension. -/
def now : Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) :=
  LinearMap.pi fun t =>
    total (fun u => u.Class 2 {t}) (fun u => l.choice.op l.lc u t)
      + l.damp.pulse t • (l.damp.step (I := I) l.k ∘ₗ Ground.trace (E := I → ℝ) t)

/-- Machine residual, linear extension. -/
irreducible_def op : Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) :=
  l.now + l.delay.actL

def Eqn (c : Shop) (T : Set ℝ) (f u : Ground (I → ℝ)) : Prop :=
  ∀ t ∈ T, EqOn (l.op u t) (f t) c.out

/-- Classical solution with source f, canonically extended. -/
structure Sol (c : Shop) (s : ℝ) (T : Set ℝ) (f u : Ground (I → ℝ)) : Prop where
  wave : (Wave s T).mem u
  fits : c.FitsOn T u
  smooth : u.Class 2 T
  eqn : l.Eqn c T f u

irreducible_def solveAux (c : Shop) (a b : ℝ) :
    Phase (I → ℝ) × Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) :=
  chooseLin fun p u => l.Sol c 20 (Icc a b) p.2 u ∧ u.pair a = p.1

/-- Solver, chosen irrespective of the subchamber constraint at this stage.
Inputs are the phase data and the source. The choice is also independent of
the regularity level. -/
def solve (c : Shop) (a b : ℝ) :
    Phase (I → ℝ) × Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) :=
  l.solveAux c.erase a b

def cycle (c : Shop) (a b : ℝ) : Phase (I → ℝ) →ₗ[ℝ] Phase (I → ℝ) :=
  Ground.trace b ∘ₗ l.solve c a b ∘ₗ LinearMap.inl ℝ _ _

/-- Qualitative baseline IVP. -/
structure Runs (c : Shop) (a b : ℝ) : Prop where
  ex {x : Phase (I → ℝ)} {f} : (c.state 20 a).mem x → (c.force 20 (Icc a b)).mem f →
    ∃ u, l.Sol c 20 (Icc a b) f u ∧ u.pair a = x
  unique {f u v} : l.Sol c 20 (Icc a b) f u → l.Sol c 20 (Icc a b) f v →
    u.pair a = v.pair a → EqOn u v (Icc a b)

/-- Sobolev IVP estimate at level s, with L¹ time majorant. Can also
express a regularity upgrade: the solution itself need not be assumed in
level s. For low s it is an estimate for higher-class solutions measured low. -/
def Estimate (c : Shop) (s a b C : ℝ) : Prop :=
  ∀ ⦃f u⦄ ⦃A : ℝ⦄ ⦃d : ℝ → ℝ⦄, l.Sol c 20 (Icc a b) f u →
    Phase.gauge s (u.pair a) A → (c.force (max s 20) (Icc a b)).mem f →
    ContinuousOn d (Icc a b) → (∀ t ∈ Icc a b, TorBall (sob (s - 1)) (f t) (d t)) →
    Wave s (Icc a b) u (C * (A + ∫ t in a..b, d t))

/-! ## Evaluating without delay -/

variable {t : ℝ} {T : Set ℝ} {u : Ground (I → ℝ)}

theorem now_apply (hu : u.Class 2 T) (ht : t ∈ T) :
    l.now u t = l.choice.op l.lc u t + l.damp.op l.k u t := by
  unfold now
  rw [LinearMap.pi_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    (hu.of_le (by decide : 1 ≤ 2)).trace_eq ht, total_eq]
  · rfl
  · intro x y hx hy
    exact ⟨hx.add hy, l.choice.op_add _ hx hy (Set.mem_singleton t)⟩
  · intro a x hx
    exact ⟨hx.smul a, congrFun (l.choice.op_smul _ x a) t⟩
  · exact hu.mono (singleton_subset_iff.mpr ht)

theorem NoDelay.op_eq_now {l : Machine I} (h : l.NoDelay) : l.op = l.now := by
  have h0 : l.delay.actL = 0 := by
    apply LinearMap.ext
    intro u
    funext t
    rw [Delay.actL, LinearMap.pi_apply]
    rw [show l.delay.count = 0 from h, Finset.range_zero, Finset.sum_empty]
    rfl
  rw [op_def, h0, add_zero]

theorem NoDelay.op_apply {l : Machine I} (h : l.NoDelay)
    (hu : u.Class 2 T) (ht : t ∈ T) :
    l.op u t = l.choice.op l.lc u t + l.damp.op l.k u t := by
  rw [h.op_eq_now, now_apply l hu ht]

end Machine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
