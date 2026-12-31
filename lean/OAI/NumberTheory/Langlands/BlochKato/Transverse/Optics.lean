module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Fair

/-!
# Zero tilt: finite tests, and rigidity in case of equality

* Paper 9 sw:X:triangle. A patch loss in a triangle jet determines the
  depth up to uniformly bounded error. Includes both step and prefix losses.
  Not only an estimate — the depth in this statement is by *definition*
  the second limit coefficient at each phase (whenever that exists; use
  Awards). The phase gap pinned by R is used throughout.
* Paper 9 sw:B:rigid. If intercepts break even, equality in length gap holds
  even on finite rectangles and triangles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


namespace Shadow

variable (o : Shadow F) (s : ℝ)

abbrev reading (x) := o.depth s (o.still s) x
abbrev tick (C : FlagChain F.Generic n) (i) := o.step s (o.still s) C i

def lossUp (t : ℝ) (x) := o.g (o.M.tip x) (o.still s t)

def loss (t : ℝ) (C : FlagChain F.Generic n) (i) :=
  o.g (o.space C i) (o.fragmentAt (o.still s) C i t)

end Shadow

/-- Triangle jet test for depth e. -/
structure Estimate {X : Type} [MeasurableSpace X] (μ : Measure X) (s t r budget : ℝ)
    (loss : X → ℝ≥0∞) (e : X → ℝ) : Prop where
  finite : ∀ᵐ z ∂μ, loss z ≠ ⊤
  integrable : Integrable (fun z => (loss z).toReal) μ
  depth : Integrable e μ
  test (A : Set X) :
    ((∫ z in A, (loss z).toReal ∂μ) - r*t^2/(2*s)*μ.real A + t/s * ∫ z in A, e z ∂μ)
      ∈ Set.Icc 0 budget

variable (R : Radar F) (M : F.Model) (C : FlagChain F.Generic n)
  (p : Nat.Primes) (s t : ℝ)

structure TriangleTest : Prop where
  step (i) : Estimate (legMeasure G p) s t (C.mass i) (surplus M C)
    (fun z => (shadow R M p z).loss s t C i) (fun z => (shadow R M p z).tick s C i)
  up (i) : Estimate (legMeasure G p) s t (rk (C.cut i)) (surplus M C)
    (fun z => (shadow R M p z).lossUp s t (C.cut i)) (fun z => (shadow R M p z).reading s (C.cut i))

def TriangleTests :=
  ∀ {n} (C : FlagChain F.Generic n), RegularFlag C → ∀ p ∈ B.good, ∀ s, 0 < s →
    ∀ t, 0 < t → TriangleTest R M C p s t

/-- When these readings can be matched with primary depth. -/
def Tracking :=
  M.Tame → F.free ≤ M → ∀ p ∈ B.good, ∀ s, 0 < s → ∀ x, F.Regular x →
    ∀ᵐ z ∂legMeasure G p, R.depth p s z x M = (shadow R M p z).reading s x

/-- Rectangle or triangle jet mask. -/
inductive Etches (F : Fam B.D) (p : Nat.Primes) : (F → F) → Prop where
  | rect (a b) : 0 ≤ a → 0 ≤ b → Etches F p (F.rect p a b)
  | triangle (s t : ℝ) : 0 < s → 0 ≤ t → Etches F p (F.triangle p s t)

variable (V : F → F)

/-- The sequence of three V-jets is exact up to the given loss-zero test.
For jets on x,y,z this means the indicated inclusions give a complex
x/Vx → y/Vy → z/Vz exact with zero terms on the outside. -/
structure JetExact (x y z : F) (zero : F → F → Prop) : Prop where
  kernels : V x ≤ x ∧ V y ≤ y ∧ V z ≤ z
  map : x ≤ y ∧ V x ≤ V y ∧ y ≤ z ∧ V y ≤ V z
  complex : x ≤ V z
  inject : zero (x ⊓ V y) (V x)
  exact : zero (y ⊓ V z) (x ⊔ V y)
  surject : zero z (y ⊔ V z)

structure Sharp (zero : F → F → Prop) : Prop where
  jet (i) : JetExact V (M.tip (C.lo i)) (M.tip (C.hi i)) (M.sect (C.lo i) (C.hi i)) zero
  inherited (i) :
    let induced := fragment M (C.lo i) (C.hi i) (V M.val)
    let intrinsic := V (M.sect (C.lo i) (C.hi i))
    zero induced intrinsic ∧ zero intrinsic induced

def Rigid :=
  ∀ᵐ z ∂legMeasure G p, ∀ V, Etches F p V → Sharp M C V (fun x y => R.j p z x y = 0)

def Rigidity :=
  ∀ {n} (C : FlagChain F.Generic n), RegularFlag C → surplus M C = 0 →
    ∀ p ∈ B.good, Rigid R M C p

variable {R M p s}

def visibleGap (g : Gap F) (p : Nat.Primes) (x y : F) :=
  ⨆ n : ℕ, g x (y ⊔ F.rect p n n x)

def Shadow.visible (o : Shadow F) (s t : ℝ) (C : FlagChain F.Generic n) (i) :=
  visibleGap o.g o.p (o.space C i) (o.fragmentAt (o.still s) C i t)

/-- Triangle test also for the step loss counted in rectangular jets. -/
def VisibleTests (R : Radar F) (M : F.Model) :=
  ∀ {n} (C : FlagChain F.Generic n), RegularFlag C → ∀ p ∈ B.good, ∀ s, 0 < s →
    ∀ t, 0 < t → ∀ i, Estimate (legMeasure G p) s t (C.mass i) (surplus M C)
      (fun z => (shadow R M p z).visible s t C i) (fun z => (shadow R M p z).tick s C i)
