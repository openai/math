module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Cabin

/-!
# Function spaces in the inner region

For work and compatibility we use smooth periodic fields, `Kin.Neat`.
For the actual controls and for pricing we use the following refinement.
We ask for regularity at spatial price w, and temporal price 0 or better,
everywhere; these are always expressed in inner units. This basic width
(`Wide`) behaves well even for spatially nonlinear probes homogenized on
a very thin collar. Finer regularity may be tracked query by query: better
temporal width at a given time (`Scan`) or better azimuthal width (`Yaw`).

We include predicates for pointwise prices (`Cost`), analytic paths
(`PathPair`), etc. These only test on the closed annulus. Analytic continuation
gives the corresponding properties through both boundaries. The same
remarks apply to reflection symmetry and support cutoffs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK
open scoped Matrix

variable [Zoom]

namespace Kin

abbrev Dials := K → Knob

def readK (a : Dials) : K × KS2 → K × K × K := fun p => Knob.point p.2 (a p.1)

/-! ## Periodicity and smoothness -/

variable {A B R S : Type}

def PerF (P : K) (f : KV 4 → A) : Prop :=
  ∀ x ∈ cabin, ∀ j : K, IntK j → f (shiftT (P*j) x) = f x

def PerK (P : K) (a : K → A) : Prop :=
  ∀ T j : K, IntK j → a (T+P*j) = a T

def SymF (g : Inn) : Prop :=
  ∀ x ∈ cabin, (g x).IsSymm

structure NeatF [Reps A R] [Arcs A] (P : K) (f : KV 4 → A) : Prop where
  smooth : SmoothZ f cabin
  per : PerF P f

structure NeatK (P : K) (a : Dials) : Prop where
  smooth : SmoothZ (readK a) Set.univ
  per : PerK P a

structure Neat (P : K) (c : Pair) : Prop where
  bulk : NeatF P c.1
  screen : NeatK P c.2
  sym : SymF c.1

/-! ## Reflection and support -/

def EvenF (g : Inn) : Prop :=
  ∀ x ∈ cabin, EvenAt g x

def EvenV (X : KV 4 → KV 4) : Prop :=
  ∀ x ∈ cabin, X (parity x) = parity (X x)

def EvenK (a : Dials) : Prop :=
  ∀ T n, (a T).1 (-n) = (a T).1 n

structure EvenPair (c : Pair) : Prop where
  bulk : EvenF c.1
  screen : EvenK c.2

def ShortF [Zero A] (r : K) (f : KV 4 → A) : Prop :=
  ∀ x ∈ cabin, r ≤ srad x → f x = 0

/-! ## Families and variation -/

def JointF [Reps A R] [Reps B S] (D : Set B) (f : B → KV 4 → A) : Prop :=
  LiftsOn (Function.uncurry f) (D ×ˢ cabin)

def JointK [Reps B S] (D : Set B) (a : B → Dials) : Prop :=
  LiftsOn (Function.uncurry (readK ∘ a)) (D ×ˢ Set.univ)

structure Joint [Reps B S] (D : Set B) (f : B → Pair) : Prop where
  bulk : JointF D (fun z => (f z).1)
  screen : JointK D (fun z => (f z).2)

def PathF [Arcs A] (f : K → KV 4 → A) : Prop :=
  ∀ x ∈ cabin, Arc (fun z => f z x)

def PathK (a : K → Dials) : Prop :=
  ∀ p, Arc (fun z => readK (a z) p)

structure PathPair (f : K → Pair) : Prop where
  bulk : PathF (fun z => (f z).1)
  screen : PathK (fun z => (f z).2)

def varF [Sub A] [SMul K A] [Prices A] (f : K → KV 4 → A) : KV 4 → A :=
  fun x => difZ (fun z => f z x) 0 1

def varK (a : K → Dials) : Dials :=
  fun T => dTime (fun z => a z T) 0

def vary (f : K → Pair) : Pair :=
  (varF (fun z => (f z).1), varK (fun z => (f z).2))

end Kin

namespace Kiosk

open Kin

section

/-! ## Width -/

variable {A R : Type}

def CostF [Prices A] (v : ℝ) (f : KV 4 → A) : Prop :=
  ∀ x ∈ cabin, Price v (f x)

def CostK (v : ℝ) (a : Dials) : Prop :=
  ∀ p, Price v (readK a p)

structure Cost (v : ℝ) (c : Pair) : Prop where
  bulk : CostF v c.1
  screen : CostK v c.2

variable [Arcs A]

def ScanF (T : K) (q : ℝ) (f : KV 4 → A) : Prop :=
  ∀ y, ktx T y ∈ cabin → Hol (fun t => f (ktx t y)) (disc q T)

def ScanK (T : K) (q : ℝ) (a : Dials) : Prop :=
  ∀ n, Hol (fun t => readK a (t,n)) (disc q T)

structure Scan (T : K) (q : ℝ) (c : Pair) : Prop where
  bulk : ScanF T q c.1
  screen : ScanK T q c.2

def YawF (q : ℝ) (f : KV 4 → A) : Prop :=
  ∀ x ∈ cabin, Hol (fun φ => f (rot φ x)) (disc q 0)

def YawK (q : ℝ) (a : Dials) : Prop :=
  ∀ T (n : KS2), Hol (fun φ => (a T).1 (KSph.toSph (ksp (rot φ (ktx 0 n.1))))) (disc q 0)

structure Yaw (q : ℝ) (c : Pair) : Prop where
  bulk : YawF q c.1
  screen : YawK q c.2

structure WideF [Reps A R] (P : K) (w : ℝ) (f : KV 4 → A) : Prop where
  reg : RegularZ w f cabin
  per : PerF P f
  scan : ∀ T, ScanF T 0 f

structure WideK (P : K) (w : ℝ) (a : Dials) : Prop where
  reg : RegularZ w (readK a) Set.univ
  per : PerK P a
  scan : ∀ T, ScanK T 0 a

structure Wide (P : K) (w : ℝ) (c : Pair) : Prop where
  bulk : WideF P w c.1
  screen : WideK P w c.2
  sym : SymF c.1

variable [Reps A R] {P : K} {w : ℝ} {f : KV 4 → A} {a : Dials} {c : Pair}

theorem WideF.neat (h : WideF P w f) : NeatF P f :=
  ⟨h.reg.smoothZ, h.per⟩

theorem WideK.neat (h : WideK P w a) : NeatK P a :=
  ⟨h.reg.smoothZ, h.per⟩

theorem Wide.neat (h : Wide P w c) : Neat P c :=
  ⟨h.bulk.neat, h.screen.neat, h.sym⟩

theorem Wide.scan (h : Wide P w c) (T : K) : Scan T 0 c :=
  ⟨h.bulk.scan T, h.screen.scan T⟩

end

/-! ## Packet tests

Temporal moments against slow weights. Their width q may be specified
at each time; all prices here are in inner time. This flexibility lets
a single duality test transfer both a band and an exact support window.
-/
structure Roll (P : K) (q : K → ℝ) (h : K → K) : Prop where
  per : PerK P h
  lifts : Lifts h
  hol (T) : Hol h (disc (q T) T)

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def Hollow (P : K) (q : K → ℝ) (f : K → A) : Prop :=
  ∀ h, Roll P q h → (∫ᶻ T in 0..P, h T • f T) = 0

def HollowF (P : K) (q : K → ℝ) (f : KV 4 → A) : Prop :=
  ∀ y, ktx 0 y ∈ cabin → Hollow P q (fun T => f (ktx T y))

def HollowK (P : K) (q : K → ℝ) (a : Dials) : Prop :=
  ∀ n, Hollow P q (fun T => readK a (T,n))

structure HollowPair (P : K) (q : K → ℝ) (c : Pair) : Prop where
  bulk : HollowF P q c.1
  screen : HollowK P q c.2

end Kiosk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
