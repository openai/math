module

public import OAI.NumberTheory.Langlands.BlochKato.Assay

/-!
# Response records for the flat assay

These hold vector-valued response fields on ordinary and tilted patches.
Taking coordinate integrals gives stage proxies for the limiting gradients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Assay

open Analysis.Langlands

open EN Lab _root_.MeasureTheory TimeGroup
open scoped RealInnerProductSpace

abbrev joint (L : Bool → Lottery) := (L false).prod (L true)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {A : Lab finiteKit}
  {R : Remote B X} {L : Bool → Lottery} {V : Type}

/-- Plan builder with lotteries fixed up front. -/
structure Pad (R : Remote B X) (A : Lab finiteKit) (L : Bool → Lottery) where
  rel : Script B.D A
  axis : ∀ i, L i → Script B.D A
  rig : R.Refs A

@[instance_reducible]
def Pad.plan (p : Pad R A L) : Plan R A := ⟨L,p.rel,p.axis,p.rig⟩

def Pad.pure (m : Act R A) : Pad R A (fun _ => .unit) :=
  ⟨m.plan.rel, m.plan.axis, m.plan.rig⟩

@[simp] theorem Pad.plan_pure (m : Act R A) : (Pad.pure m).plan = m.plan := rfl

/-- Ordinary response data. -/
structure Logbook (G : Type) (L : Bool → Lottery) (V : Type) where
  rel : TimeGroup G → V
  axis : ∀ i, L i → (p : Nat.Primes) → Phase G p → V

/-- Tilted response data. -/
abbrev Raybook (G : Type) (L : Bool → Lottery) (F : Fan) (V : Type) :=
  joint L → (p : F.primes) → F.mesh.Index → PhasePair G p → V

namespace Logbook

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (W : Logbook G L V) (B : Surface G)

/-- Gradient proxy for ordinary contribution. -/
def ordinary (i : Bool) (x : V) : ℝ :=
  (∫ z, (if i then Age.u z else 1) * ⟪W.rel z, x⟫ ∂kappa G) +
    (L i).avg (fun k => ∑ᶠ p, ∫ z, ⟪W.axis i k p z, x⟫ ∂phaseMeasure G p)

def spectral (f : Age G) (x : V) : ℝ :=
  ∫ z, Age.rt z * ⟪W.rel z, x⟫ * B.score.K f z ∂kappa G

def pull (x : V) (k : joint L) (p) (r : ℝ) (z : PhasePair G p) : ℝ :=
  ⟪W.axis false k.1 p z.1, x⟫ + r * ⟪W.axis true k.2 p z.2, x⟫ +
  ∑ᶠ n, B.contact z (.leg n) r * ⟪W.rel (phaseLeg (B.phi p) n z), x⟫

/-- Gradient proxy for thermal sensor reading. -/
def signal {F : Fan} (D : Raybook G L F V)
    (v : Pickup G F (joint L)) (x : V) : ℝ :=
  W.spectral B v.f x + v.read (fun k p j z => ⟪D k p j z, x⟫ - W.pull B x k p j z)

end Logbook

/-- Fixed support fixture. -/
structure Scene where
  left : ℝ
  right : ℝ
  primes : Finset Nat.Primes

def Scene.band (S : Scene) (G : Type) : Set (TimeGroup G) :=
  {z | z.1.toAdd ∈ Set.Icc S.left S.right}

/-- Plan and response support and a uniform bound on ordinary tones measured
in the state metric. -/
structure Scene.Fits [Zero V] (S : Scene) (C : ℝ) (p : Pad R A L)
    (W : Logbook G L V) : Prop where
  rel (z) : z ∉ S.band G → p.rel.rel z = 0 ∧ W.rel z = 0
  axis (j k q) : q ∉ S.primes → (p.axis j k).axis j q = 0 ∧ W.axis j k q = 0
  bdd_rel (z) : dist ((p.rel.rel z).state X) 0 ≤ C
  bdd_axis (j k q z) : dist (((p.axis j k).axis j q z).state X) 0 ≤ C

/-- Condition on the spectral sensor (use a uniform `C`). -/
def Scene.KBound (S : Scene) (B : Surface G) (C : ℝ) (f : Age G) : Prop :=
  ∀ z ∈ S.band G, |B.score.K f z| ≤ C

end OAI.NumberTheory.Langlands.BlochKato.Assay
