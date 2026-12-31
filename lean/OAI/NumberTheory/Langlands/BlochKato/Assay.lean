module

public import OAI.NumberTheory.Langlands.BlochKato.Energy
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Flat assay of a family of energy engines

An abstract criterion giving P9 sw:E4:dual, sr:25:HS at consumer level.
Inputs include split chart/calibration and derivatives of **thermal**
responses only (`ordinary` and `signal`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Assay

open Filter EN Lab
open scoped Topology RealInnerProductSpace

def small : UFrame ℝ := ⟨Ultrafilter.of (𝓝[>] 0)⟩
theorem small_le : small.f ≤ 𝓝[>] 0 := Ultrafilter.of_le _

/-- First ultra-index limit, then infinitesimal scale. -/
abbrev zoom {I : Type} (U : UFrame I) : UFrame (ℝ × I) := small.prod U

/-- A split chart. `Y` fixed factor, `Z` varied factor, `V` parameter space. -/
structure Chart (X : Geo finiteKit) (A : Lab finiteKit) (V : Type) where
  Y : Lab finiteKit
  Z : Lab finiteKit
  e : Gate (Y.prod Z) A
  y : State X Y
  z : V → State X Z

def Chart.pt {X : Geo finiteKit} {A : Lab finiteKit} {V : Type}
    (c : Chart X A V) (v : V) : State X A :=
  push c.e (c.y ⊗ₑ c.z v)

variable {I V : Type} {G : I → Type}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (U : UFrame I) (E : ∀ i, Engine (B i))
  (P : ∀ i, Plan (E i).remote (A i)) (c : ∀ i, Chart (E i).X (A i) V)

/-- Chart asymptotics: Euclidean and negligible free motion in the varied factor. -/
structure Flat : Prop where
  metric (x y : V) :
    Tendsto (fun ti : ℝ × I =>
      dist ((c ti.2).z (ti.1 • x)) ((c ti.2).z (ti.1 • y)) / ti.1)
      (zoom U).f (𝓝 (dist x y))
  quiet (x : V) :
    ∃ b : I → ℝ,
      (∀ᶠ i in U.f, (((E i).free _).mix 1 1).SlopeLe ((c i).z x) (b i)) ∧
      Tendsto b U.f (𝓝 0) ∧
      Tendsto (fun i => b i * dist ((c i).z x) 0) U.f (𝓝 0)

/-- Optimization setup. -/
structure Loaded (lam rate : ℝ) : Prop where
  sound : ∀ᶠ i in U.f, (E i).Sound
  pos : 0 < lam
  flat : Flat U E c
  valid : ∀ᶠ i in U.f, (P i).Valid
  passive : ∀ᶠ i in U.f,
    ∃ z, (P i).rig = (E i).remote.push (c i).e ((E i).remote.tens z 0)
  slope : ∃ b : I → ℝ, Tendsto b U.f (𝓝 rate) ∧
    ∀ᶠ i in U.f, (((E i).obj (P i)).mix lam 1).SlopeLe ((c i).pt 0) (b i)

def Deriv (U : UFrame I) (f : I → V → ℝ) (g : V) : Prop :=
  ∀ x : V,
    Tendsto (fun ti : ℝ × I => (f ti.2 (ti.1 • x) - f ti.2 0) / ti.1)
      (zoom U).f (𝓝 ⟪g,x⟫)

variable {F : Fan} (T : ∀ i, Tilts (G i) F (P i).both (A i))

/-- Derivatives and tilt conditions. -/
structure Aim (g : Bool → V) (net : ℝ) : Prop where
  lip : ∃ C, ∀ᶠ i in U.f, ∀ j x y,
    |(E i).ordinary (P i) j x - (E i).ordinary (P i) j y| ≤ C * dist x y
  grad (j) : Deriv U (fun i v => (E i).ordinary (P i) j ((c i).pt v)) (g j)
  allows : ∀ᶠ i in U.f, (E i).Allows (P i) (T i)
  lower : ∀ n < net, ∀ᶠ i in U.f, n ≤ (E i).net (P i) (T i)

/-- A derivative column reading, with a charge allowance `q`. -/
structure AimSensor (s : ∀ i, Pickup (G i) F (P i).both) (w : V) (q : ℝ) : Prop where
  valid : ∀ᶠ i in U.f, (s i).Valid (B i) (T i)
  response : Deriv U (fun i v => (E i).signal (P i) (T i) (s i) ((c i).pt v)) w
  bounded : ∃ C, ∀ᶠ i in U.f, ∀ k p z j, |((s i).curve k p z).curv j| ≤ C
  charge : ∀ r, q < r → ∀ᶠ i in U.f, (s i).charge (B i) ≤ r

def prox (lam : ℝ) (t : ℝ) (i) (x : V) : State (E i).X (A i) :=
  (((E i).obj (P i)).mix lam 1).prox t ((c i).pt (t • x))

def cost (lam : ℝ) (t : ℝ) (i : I) : ℝ :=
  (((E i).obj (P i)).h (prox E P c lam t i 0) -
   ((E i).obj (P i)).h ((c i).pt 0)) / t

/-- Tubularity, and the limiting horizontal response at the zero input. -/
structure Tube (lam : ℝ) (g : Bool → V) (r h : ℝ) : Prop where
  cost : Tendsto (fun ti : ℝ × I => cost E P c lam ti.1 ti.2)
    (zoom U).f (𝓝 h)
  tubes (x y : V) : Tendsto (fun ti : ℝ × I =>
      (dist (prox E P c lam ti.1 ti.2 x) ((c ti.2).pt (ti.1 • y)) / ti.1) ^ 2)
    (zoom U).f (𝓝 (r^2 + dist x y ^ 2 - 2 * ⟪lam • g false + g true, y-x⟫))

def budget (lam rate : ℝ) (g : Bool → V) (h : ℝ) : ℝ :=
  min h ((rate ^ 2 - ‖g true - lam • g false‖ ^ 2) / (4 * lam))

/-- Assay inequality. -/
def Bound (lam rate : ℝ) (g : Bool → V) (net : ℝ) : Prop :=
  ∃ r h, Tube U E P c lam g r h ∧
    ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
      {s : ι → _} {w : ι → V} {q : ι → ℝ},
      (∀ j : ι, AimSensor U E P c T (s j) (w j) (q j)) →
      net + ∑ j, (⟪w j, b j⟫ - q j / 2) ≤ budget lam rate g h

class Law : Prop where
  assay {I V : Type} {G : I → Type}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : UFrame I} {E : ∀ i, Engine (B i)}
    {P : ∀ i, Plan (E i).remote (A i)} {c : ∀ i, Chart (E i).X (A i) V}
    {F : Fan} {T : ∀ i, Tilts (G i) F (P i).both (A i)}
    {lam rate : ℝ} {g : Bool → V} {net : ℝ} :
    Loaded U E P c lam rate → Aim U E P c T g net →
    Bound U E P c T lam rate g net

end OAI.NumberTheory.Langlands.BlochKato.Assay
