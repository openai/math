module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test

/-!
# Conditions for ribbon linear estimates

Assumptions on the tube linear operator and on test sizes; classes for the Edge lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Span

/-- Parabolic box scales (before slow cap). -/
def par (s : Span) (x : X 4) : X 4 := ixt 1 (s.ti (x 3)) 1

/-- Frequency weight in parabolic boxes. -/
def V (s : Span) (R : ℝ) (x : X 4) : ℝ :=
  let y : X 2 := fun i ↦ xx x i / s.ti (x 3) i
  max R (1 / (s.ℓ + ‖y‖))

end Span

def Axial (A : ℋ (X 4 → ℝ)) : Prop :=
  Ev (∀ x, 0 < A x ∧ A x = A (axisPt (axisKey x)))

namespace Test

variable {ι : Type} (T : Test ι)

/-- Size factor condition for the Edge lemma. -/
structure EdgeSize (A : ℋ (X 4 → ℝ)) : Prop where
  axial : Axial A
  near {x y : ℋ (X 4)} : T.In x → T.In y →
    Ev (‖x - y‖ ≤ T.s.R0 ^ (-0.5 : ℝ)) → T.K.g.Dom (A x) (A y)

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Size condition for the Edge-Neumann residual. -/
def Rhs (p : ℋ P) (g : Grades E) (f : ℋ (P → X 4 → E)) (A : ℋ (X 4 → ℝ)) : Prop :=
  ∀ i, T.Edg p (fun q x ↦ g.cut i (f q x))
    (fun x ↦ A x * T.R ^ i.val * T.s.V T.R x ^ (2 - i.val))

/-- Alignment conditions on axis coefficients
(required as germs with parameters). -/
def PhaseAligned (a : X 4 → Mat 4) (z : ℝ × ℝ) : Prop :=
  let x := axisPt z
  a x 0 0 = 0 ∧
    (∀ i, pd (tx i) (fun y ↦ a y 0 0) x = 0) ∧
    (∀ i, a x (tx i) 0 = 0)

/-- Transverse principal symbol in parabolic coordinates. -/
def ellipticForm (s : Span) (x : X 4) (g : Mat 4) (v : X 2) : ℝ :=
  let ξ := ixt 0 (fun i ↦ v i / s.ti (x 3) i) 0
  g.bil ξ ξ

/-- Symplectic propagator control on all axis segments (both ways). -/
def RayBound (Q : ℋ Quad) : Prop :=
  ∀ {u r t : ℋ ℝ}, T.In (axisPt (u, r)) → T.In (axisPt (u, t)) →
    T.K.g.Dom (Q.S u r t) 1

/-- No direct linear coupling high transverse frequency Grade 0 → 2. -/
def Tangential (p : ℋ P) (g : Grades E) (L : ℋ (P → Lin E)) : Prop :=
  ∀ x : ℋ (X 4), T.In x → Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x), ∀ i,
    (g.cut 2).comp (((L z.1).b z.2 (tx i)).comp (g.cut 0)) = 0)

def cheap : Test ι := { T with w := fun t i ↦ T.w t i / T.R ^ (0.5 : ℝ) }

/-- Slow-cap coefficient estimate including prederivatives in tube coordinates. -/
def Tame (p : ℋ P) (n : ℕ) (f : ℋ (P → X 4 → E)) (A : ℋ (X 4 → ℝ)) : Prop :=
  ∀ x : ℋ (X 4), T.In x → ∀ w : List (Fin 4), w.length ≤ n →
    T.cheap.J p (fun q ↦ pds w (f q)) x (x 3) (T.s.slow T.R x)
      (T.s.R0 ^ (0.01 : ℝ) * A x)

/-- Principal part of the tube operator: size, ellipticity,
phase alignment and ray control. -/
structure Principal (p : ℋ P) (a : ℋ (P → X 4 → Mat 4)) : Prop where
  tame (i j) : T.Tame p 3 (fun q x ↦ a q x i j)
    (fun x ↦ T.s.par x i * T.s.par x j)
  val (i j) (x : ℋ (X 4)) (hx : T.In x) :
    T.K.g.Dom (a p x i j) (T.s.par x i * T.s.par x j)
  symm (x : ℋ (X 4)) (hx : T.In x) :
    Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x), (a z.1 z.2).Symm)
  elliptic (x : ℋ (X 4)) (hx : T.In x) (v : ℋ (X 2)) :
    T.K.g.Dom (‖v‖ ^ 2) (ellipticForm T.s x (a p x) v)
  aligned (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) :
    Ev (∀ᶠ w : P × (ℝ × ℝ) in 𝓝 (p, z), PhaseAligned (a w.1) w.2)
  lower (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) :
    T.K.g.Dom (1 : ℋ ℝ) (a p (axisPt z) 3 0)
  ray : T.RayBound (Quad.mkOf (a p))

/-- Conditions on full operator, including lower order coefficients. -/
structure Wave (p : ℋ P) (L : ℋ (P → Lin E)) : Prop where
  principal : T.Principal p (fun q ↦ (L q).a)
  first (i) : T.Tame p 1 (fun q x ↦ (L q).b x i) (fun x ↦ T.s.par x i)
  zeroth : T.Tame p 0 (fun q x ↦ (L q).c x) (fun _ ↦ 1)

/-- Axial ODE coefficient jet bound. -/
structure RayJet (p : ℋ P) (f : ℋ (P → ℝ × ℝ → E)) : Prop where
  val (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) :
    T.K.g.Dom (f p z) T.s.R0
  drift (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) :
    T.K.g.Drift ⊤ (fun y : P × (ℝ × ℝ) ↦ f y.1 y.2) (p, z)
      (Sum.elim (T.w z.2) (fun _ ↦ T.R)) (T.R ^ (-0.1 : ℝ)) Mask.simple.left

/-- Conditions on paraxial model. For estimates on actual solve,
typically also ask forward transport or transport both ways. -/
structure Ready (p : ℋ P) (H : ℋ (P → Lead E)) : Prop where
  a : T.RayJet p (fun q ↦ (H q).a)
  M : T.RayJet p (fun q ↦ (H q).M)
  L : T.RayJet p (fun q ↦ (H q).L)
  N : T.RayJet p (fun q ↦ (H q).N)
  D : T.RayJet p (fun q ↦ (H q).D)
  lower (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) :
    T.K.g.Dom (1 : ℋ ℝ) ((H p).a z)
  symm (z : ℋ (ℝ × ℝ)) (hz : T.In (axisPt z)) :
    Ev (∀ᶠ w : P × (ℝ × ℝ) in 𝓝 (p, z),
      ((H w.1).M w.2).Symm ∧ ((H w.1).N w.2).Symm)
  ray : T.RayBound (H p).toQuad

/-- Forward transport bound after removing metaplectic propagation. -/
def Forward (H : ℋ (Lead E)) (A : ℋ (X 4 → ℝ)) : Prop :=
  ∀ {u r t : ℋ ℝ}, T.In (axisPt (u, r)) → T.In (axisPt (u, t)) → Ev (r ≤ t) →
    T.K.g.Dom (H.trans u r t) (A (axisPt (u, t)) / A (axisPt (u, r)))

def BothWays (H : ℋ (Lead E)) (A : ℋ (X 4 → ℝ)) : Prop :=
  ∀ {u r t : ℋ ℝ}, T.In (axisPt (u, r)) → T.In (axisPt (u, t)) →
    T.K.g.Dom (H.trans u r t) (A (axisPt (u, t)) / A (axisPt (u, r)))

/-- D complex linear (orientation-preserving pure infinitesimal similarity action). -/
def Circular (p : ℋ P) (H : ℋ (P → Lead ℂ)) : Prop :=
  ∀ z : ℋ (ℝ × ℝ), T.In (axisPt z) →
    Ev (∀ᶠ w : P × (ℝ × ℝ) in 𝓝 (p, z), ∀ c, (H w.1).D w.2 c = (H w.1).D w.2 1 * c)

def UniformCosts : Prop :=
  ∀ {r t : ℋ ℝ}, T.At r → T.At t → ∀ i, T.K.g.Dom (T.w r i) (T.w t i)

end Test

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
