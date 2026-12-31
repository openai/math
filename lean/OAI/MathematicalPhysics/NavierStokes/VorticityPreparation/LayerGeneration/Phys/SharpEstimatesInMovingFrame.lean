module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.CommonVocabularyForEstimates
public import OAI.Analysis.IncompressibleFlow.Vorticity.Statements
import OAI.Analysis.VectorCalculus.MatrixIdentities


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys

open Filter Set
open scoped Topology ContDiff FastVector

/-- Torus period and reference velocity. -/
structure Arena where
  L : ℝ
  H : ℝ → R3 → R3

namespace Arena

/-- Conditions on the reference drift over the segment. -/
structure Good (r : Arena) (p : TierBudgets) (s : Segment) : Prop where
  lo : 1 ≤ r.L
  hi : r.L ≤ p.tierBudget 280000
  reg : CxRPer ∞ r.L r.H s.I
  bound : ∀ t ∈ s.I, bcNorm 1 (r.H t) ≤ p.tierBudget 111000

end Arena

/-- A reference-transported mask; larger = deeper inside. -/
structure Mask (r : Arena) (s : Segment) (χ : ℝ → R3 → ℝ) : Prop where
  reg : CxPer ∞ r.L χ s.I
  passive : HasDtR χ (fun t x => 0 - advect (r.H t) (χ t) x) s.I
  range : ∀ t ∈ s.I, ∀ x, χ t x ∈ Icc (0 : ℝ) 1

namespace LP

abbrev Field (E : Type) := ℝ → R3 → E

/-- Our crude bound through one spatial derivative. -/
abbrev Small (p : TierBudgets) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Segment) (f : Field E) : Prop :=
  ∀ t ∈ s.I, bcNorm 1 (f t) ≤ p.bond 155000

/-- Moving basis and dual (real), with diagonal rate vector.
See the law in `Good`. We only need duality in the zone of interest. -/
structure Reed where
  B : Field (Mat 3 3)
  C : Field (Mat 3 3)
  ρ : ℝ → R3

def diagonal : R3 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => matDiag v
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp [mul_assoc] }

@[simp] lemma mentry_diagonal (v : R3) (i j) :
    mentry (diagonal v) i j = if i = j then v i else 0 :=
  mentry_matDiag v i j

section
variable {K : Type} [RCLike K]

structure Reed.Good (p : TierBudgets) (r : Arena) (s : Segment) (d : Reed) : Prop where
  regB : CxPer 1 r.L d.B s.I
  regC : CxPer 1 r.L d.C s.I
  regρ : ContinuousOnR d.ρ s.I
  eqB : HasDtR d.B (fun t x =>
    jacobian (r.H t) x * d.B t x - d.B t x * diagonal (d.ρ t) - advect (r.H t) (d.B t) x) s.I
  eqC : HasDtR d.C (fun t x =>
    diagonal (d.ρ t) * d.C t x - d.C t x * jacobian (r.H t) x - advect (r.H t) (d.C t) x) s.I
  smallB : Small p s d.B
  smallC : Small p s d.C
  smallρ : ∀ t ∈ s.I, ‖d.ρ t‖ ≤ p.bond 155000

/-- Stacked transport, with optional coupling from first to second field.
Read `v'`, `ν'` as tangents. σ is the nominal diffusion *length*. -/
structure Air (K : Type) where
  v : Field (V 3 K)
  v' : Field (V 3 K)
  ν : ℝ → K
  ν' : ℝ → K
  σ : ℝ

/-- The drift overlaid on top of the moving frame. -/
def Air.err (r : Arena) (a : Air K) : Field (V 3 K) :=
  fun t x => a.v t x - ofRealVec K (r.H t x)

structure Air.Good (p : TierBudgets) (r : Arena) (s : Segment) (a : Air K) : Prop where
  regv : CxRPer 1 r.L a.v s.I
  regv' : CxRPer 1 r.L a.v' s.I
  regν : ContinuousOnR a.ν s.I
  regν' : ContinuousOnR a.ν' s.I
  divv : ∀ t ∈ s.I, coordDivergence (a.v t) = 0
  divv' : ∀ t ∈ s.I, coordDivergence (a.v' t) = 0
  diff : a.σ ∈ Icc (0 : ℝ) p.V⁻¹
  diffν : ∀ t ∈ s.I, ‖a.ν t - ((a.σ ^ 2 : ℝ) : K)‖ ≤ a.σ ^ 2 / p.tierBudget 159000
  diffν' : ∀ t ∈ s.I, ‖a.ν' t‖ ≤ a.σ ^ 2 / p.tierBudget 159000

/-- Perturbative imaginary transport and coupling transport
(relative to diffusion length). -/
def QuietAt (p : TierBudgets) (a : Air K) (t : ℝ) (x : R3) : Prop :=
  ‖imVec K (a.v t x)‖ ≤ a.σ / p.tierBudget 0 ∧ ‖a.v' t x‖ ≤ a.σ / p.tierBudget 0

/-- A mask carried nearly unchanged by the drift, and varying
slowly on the diffusion scale. Transport must be quiet on this mask. -/
structure Shelter (p : TierBudgets) (r : Arena) (s : Segment) (a : Air K) (χ : Field ℝ) : Prop where
  mask : Mask r s χ
  small : Small p s χ
  grad : ∀ t ∈ s.I, ∀ x,
    ‖fderiv ℝ (χ t) x‖ * (a.σ + ‖a.err r t x‖) ≤ (p.tierBudget 159000)⁻¹
  quiet : ∀ t ∈ s.I, ∀ x, 0 < χ t x → QuietAt p a t x

/-- Pointwise conditions for sharp growth estimates, notably on
**relative** gradients, measured in the frame. -/
structure BalanceAt (p : TierBudgets) (r : Arena) (a : Air K) (d : Reed)
    (t : ℝ) (x : R3) : Prop where
  dual : d.C t x * d.B t x = 1
  grad (i : Fin 3) : ‖d.C t x * partialDeriv i (d.B t) x‖ *
    (a.σ * p.tierBudget 159000 + ‖a.err r t x‖) ≤ (p.tierBudget 0)⁻¹
  strain : ‖ofRealMat K (d.C t x) * jacobian (a.err r t) x * ofRealMat K (d.B t x)‖ ≤
    (p.tierBudget 0)⁻¹
  strain' : ‖ofRealMat K (d.C t x) * jacobian (a.v' t) x * ofRealMat K (d.B t x)‖ ≤
    (p.tierBudget 0)⁻¹

/-! ## Transporting forms -/

/-- Transport of impulse (1-form), vorticity (2-form), or scalar (0-form). -/
inductive Kind where
  | impulse
  | vorts
  | scalar

namespace Kind

abbrev E (k : Kind) (K : Type) : Type :=
  match k with
  | impulse => V 3 K
  | vorts => V 3 K
  | scalar => K

variable (k : Kind)

instance : NormedAddCommGroup (k.E K) := by cases k <;> unfold E <;> dsimp <;> infer_instance
instance : InnerProductSpace ℝ (k.E K) :=
  match k with
  | impulse => (inferInstance : InnerProductSpace ℝ (V 3 K))
  | vorts => (inferInstance : InnerProductSpace ℝ (V 3 K))
  | scalar => (inferInstance : InnerProductSpace ℝ K)
instance : InnerProductSpace K (k.E K) :=
  match k with
  | impulse => (inferInstance : InnerProductSpace K (V 3 K))
  | vorts => (inferInstance : InnerProductSpace K (V 3 K))
  | scalar => (inferInstance : InnerProductSpace K K)

def lie : (R3 → V 3 K) → (R3 → k.E K) → R3 → k.E K :=
  match k with
  | impulse => lieOne
  | vorts => lieTwo
  | scalar => advect

/-- Size measured in the frame. -/
def size (d : Reed) (t : ℝ) (x : R3) : k.E K → ℝ :=
  match k with
  | impulse => fun y => ‖ofRealMat K (transp (d.B t x)) y‖
  | vorts => fun y => ‖ofRealMat K (d.C t x) y‖
  | scalar => fun y => ‖y‖

/-- Action of diagonal stretching. -/
def growth : ℝ → ℝ :=
  match k with
  | impulse => fun x => -x
  | vorts => id
  | scalar => 0

end Kind

variable {k : Kind}

/-- A pair of transported fields and their sources. -/
structure Load (K : Type) (k : Kind) where
  f : Field (k.E K)
  g : Field (k.E K)
  F : Field (k.E K)
  G : Field (k.E K)

/-- For transporting a single field. -/
def Load.one (g G : Field (k.E K)) : Load K k := ⟨0, g, 0, G⟩

/-- Coupled transport. Even in positive viscosity we need no
regularity of the sources: only localized bounds will enter. -/
structure Load.Good (p : TierBudgets) (r : Arena) (s : Segment) (a : Air K)
    (u : Load K k) : Prop where
  regf : CxPer 2 r.L u.f s.I
  regg : CxPer 2 r.L u.g s.I
  smallf : a.σ ≠ 0 → Small p s u.f
  smallg : a.σ ≠ 0 → Small p s u.g
  eqf : TransportEquation k.lie a.ν a.v u.F u.f s.I
  eqg : TransportEquation k.lie a.ν a.v
    (fun t x => u.G t x + a.ν' t • coordLaplacian (u.f t) x - k.lie (a.v' t) (u.f t) x) u.g s.I

def Load.bound (u : Load K k) (t : ℝ) (x : R3) (a : ℝ) : Prop :=
  ‖u.f t x‖ ≤ a ∧ ‖u.g t x‖ ≤ a

def Load.force (u : Load K k) (t : ℝ) (x : R3) (a : ℝ) : Prop :=
  ‖u.F t x‖ ≤ a ∧ ‖u.G t x‖ ≤ a

def Load.boundIn (d : Reed) (u : Load K k) (t : ℝ) (x : R3) (a : ℝ) : Prop :=
  k.size d t x (u.f t x) ≤ a ∧ k.size d t x (u.g t x) ≤ a

def Load.forceIn (d : Reed) (u : Load K k) (t : ℝ) (x : R3) (a : ℝ) : Prop :=
  k.size d t x (u.F t x) ≤ a ∧ k.size d t x (u.G t x) ≤ a

/-- The differential inequality A' ≥ A·(each diagonal stretch rate). -/
def KeepsPace (s : Segment) (k : Kind) (ρ : ℝ → R3) (A : ℝ → ℝ) : Prop :=
  ∃ g, HasDerivR A g s.I ∧ ContinuousOn g s.I ∧
    ∀ t ∈ s.I, ∀ i, A t * k.growth (ρ t i) ≤ g t

/-- Amplitude eligible for the frame estimate. -/
def Gain (p : TierBudgets) (s : Segment) (k : Kind) (ρ : ℝ → R3) (A : ℝ → ℝ) : Prop :=
  (∀ t ∈ s.I, (p.bond 156000)⁻¹ ≤ A t) ∧ KeepsPace s k ρ A

/-! ## Tamer applications -/

/-- A sufficient velocity/strain test for balance in frames of size through t117k. -/
structure MildAt (p : TierBudgets) (r : Arena) (a : Air K) (t : ℝ) (x : R3) : Prop where
  velocity : ‖a.err r t x‖ ≤ (p.tierBudget 117100)⁻¹
  strain : ‖jacobian (a.err r t) x‖ ≤ (p.tierBudget 117100)⁻¹
  strain' : ‖jacobian (a.v' t) x‖ ≤ (p.tierBudget 117100)⁻¹

structure Reed.TameAt (p : TierBudgets) (d : Reed) (t : ℝ) (x : R3) : Prop where
  dual : d.C t x * d.B t x = 1
  B : ‖d.B t x‖ ≤ p.tierBudget 117000
  C : ‖d.C t x‖ ≤ p.tierBudget 117000
  grad (i : Fin 3) : ‖partialDeriv i (d.B t) x‖ ≤ p.tierBudget 117000

/-- Nondecreasing coarse clock. On sub-steps with moderate advance of the clock,
the global reference trajectory map should give a tame frame. -/
structure Ground (p : TierBudgets) (r : Arena) (s : Segment) (Θ : ℝ → ℝ) : Prop where
  range : ∀ t ∈ s.I, Θ t ∈ Icc 1 (p.tierBudget 251000)
  mono : MonotoneOn Θ s.I
  cont : ContinuousOn Θ s.I
  chunk (a b : ℝ) : s.a ≤ a → a ≤ b → b ≤ s.b → Θ b ≤ p.tierBudget 117000 * Θ a →
    ∃ d : Reed, d.ρ = 0 ∧ d.Good p r ⟨a, b⟩ ∧ ∀ t ∈ Icc a b, ∀ x, d.TameAt p t x

/-! ## Packaging localization and transport -/

abbrev Zone := ℝ → R3 → Prop

def WithinZone (s : Segment) (outer inner : Zone) : Prop :=
  ∀ t ∈ s.I, ∀ x, inner t x → outer t x

/-- A mask lies between two zones of interest. -/
def Cuts (s : Segment) (χ : Field ℝ) (outer inner : Zone) : Prop :=
  (∀ t ∈ s.I, ∀ x, 0 < χ t x → outer t x) ∧
  (∀ t ∈ s.I, ∀ x, inner t x → χ t x = 1)

/-- Localization resource. To control in the inner zone, it suffices
to supply inputs in the outer zone. (See Transport.) -/
def Cover (p : TierBudgets) (r : Arena) (s : Segment) (a : Air K) (outer inner : Zone) : Prop :=
  ∃ χ, Shelter p r s a χ ∧ Cuts s χ outer inner

/-- Uniform hypotheses on the drift fields and arena. -/
structure Office (p : TierBudgets) (r : Arena) (s : Segment) (a : Air K) : Prop where
  segment : s.Good
  arena : r.Good p s
  air : a.Good p r s

/-- Common hypotheses for transport estimates. -/
structure Carries (p : TierBudgets) (r : Arena) (s : Segment) (a : Air K) (O I : Zone)
    (χ : Field ℝ) (u : Load K k) : Prop extends Office p r s a where
  cuts : Cuts s χ O I
  shelter : Shelter p r s a χ
  cargo : u.Good p r s a

end

/-! ## Terminal smoothing in physical units -/

section
variable {K : Type} [RCLike K]

/-- Ambient drift. -/
structure Ambient (p : TierBudgets) (k : ℕ) (L : ℝ) (s : Segment)
    (q : Field (V 3 K)) : Prop where
  reg : CxRPer k L q s.I
  div : ∀ t ∈ s.I, coordDivergence (q t) = 0
  bound : ∀ t ∈ s.I, bcNorm k (q t) ≤ p.tierBudget 116000

/-- Provisional bounds through the slab. -/
structure Held (p : TierBudgets) (k : ℕ) (L : ℝ) (s : Segment)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Field E) (M : ℝ) : Prop where
  reg : CxPer k L u s.I
  crude : ∀ t ∈ s.I, bcNorm k (u t) ≤ p.tierBudget 299000
  bound : ∀ t ∈ s.I, ∀ x, ‖u t x‖ ≤ M

/-- Context for smoothing at viscosity scale 1/V. The divergence-free velocity
is the ambient drift plus the velocity induced by w. -/
structure Slab (p : TierBudgets) (k : ℕ) (L : ℝ) (s : Segment)
    (ν : ℝ → K) (v q w : Field (V 3 K)) : Prop where
  seg : s.Good
  len : (p.tierBudget 120000)⁻¹ ≤ s.b - s.a
  period : L ∈ Icc (1 : ℝ) (p.tierBudget 280000)
  ambient : Ambient p (k + 8) L s q
  regν : ContinuousOnR ν s.I
  diff : ∀ t ∈ s.I,
    ‖ν t - ((p.V⁻¹ ^ 2 : ℝ) : K)‖ ≤ p.V⁻¹ ^ 2 / p.tierBudget 159000
  induced : EqOn v (induced L q w) s.I
  small : Held p (k + 8) L s w 1
  vorts : VorticityEquation ν v 0 w s.I

/-- On such slabs, smoothing on the final slice (see proof in Gains). -/
class SmoothingLaw (p : TierBudgets) (k : ℕ) : Prop where
  /-- A tag impulse and vorticity at Fast entrance. -/
  fast {L s ν} {v q w u m w₁ : Field C3} (h : Slab p k L s ν v q w) {A M} :
    A ∈ Icc (p.tierBudget 299000)⁻¹ 1 → M ∈ Icc (p.tierBudget 299000)⁻¹ 1 →
    Held p (k + 8) L s w₁ A → Held p (k + 8) L s m M →
    EqOn u (fun t => biotSavart L (w₁ t)) s.I →
    (∀ t ∈ s.I, ∀ x, ‖imVec ℂ (v t x)‖ ≤ p.V⁻¹ / p.tierBudget 0) →
    (∀ t ∈ s.I, ∀ x, ‖imVec ℂ (u t x)‖ ≤ p.V⁻¹ / p.tierBudget 0) →
    VorticityEquation ν v 0 w₁ s.I → (∀ t ∈ s.I, curl (m t) = w₁ t) →
    Impulses ν (v - u) (fun t x => cross (u t x) (w₁ t x)) m s.I →
    JetBoundOn k 1 p.V⁻¹ (m s.b) univ (p.tierBudget 130000 * M) ∧
      JetBoundOn k 1 p.V⁻¹ (w₁ s.b) univ (p.tierBudget 130000 * A)
  /-- Total fields at end of descent. -/
  terminal {L s ν} {v q w : Field R3} (h : Slab p k L s ν v q w) {m g B}
    {ν' : ℝ → ℝ} {q' v' : Field R3} :
    Ambient p (k + 8) L s q' →
    ContinuousOnR ν' s.I → (∀ t ∈ s.I, |ν' t| ≤ p.V⁻¹ ^ 2) →
    Held p (k + 8) L s m 1 → Held p (k + 8) L s g 1 → Held p (k + 8) L s B 1 →
    EqOn v' (induced L q' (fun t => curl (g t))) s.I →
    Impulses ν v 0 m s.I →
    Impulses ν v (fun t x => cross (v' t x) (w t x) + ν' t • coordLaplacian (m t) x) g s.I →
    Passive ν v (fun t x => dot (v' t x) (m t x)) B s.I →
    JetBoundOn k 1 p.V⁻¹ (w s.b) univ (p.tierBudget 130000) ∧
      JetBoundOn k 1 p.V⁻¹ (m s.b) univ (p.tierBudget 130000) ∧
      JetBoundOn k 1 p.V⁻¹ (g s.b) univ (p.tierBudget 130000) ∧
      JetBoundOn k 1 p.V⁻¹ (B s.b) univ (p.tierBudget 130000)

end

/-! ## Tiny-disk stability

Used for high chord derivatives on a *small* complex disk after Purify,
starting at release.
-/

/-- Successful base chamber with small vorticity. Usually real. -/
structure Stable (p : TierBudgets) (r : Arena) (s : Segment)
    (ν : ℝ → ℂ) (q w : Field C3) (m : R3 → C3) : Prop where
  regν : ContinuousOnR ν s.I
  regq : CxRPer 4 r.L q s.I
  regw : CxPer 4 r.L w s.I
  regm : SpatiallyPeriodic 4 r.L m
  divq : ∀ t ∈ s.I, coordDivergence (q t) = 0
  vorts : VorticityEquation ν (induced r.L q w) 0 w s.I
  init : w s.a = curl m
  small : ∀ t ∈ s.I, ∀ x, ‖w t x‖ ≤ (p.tierBudget 118000)⁻¹
  crude : ∀ t ∈ s.I, bcNorm 1 (w t) ≤ p.tierBudget 263000
  mild : ∀ t ∈ s.I, bcNorm 1 (induced r.L q w t - ofRealVec ℂ ∘ r.H t) ≤ (p.tierBudget 118000)⁻¹
  imag : ∀ t ∈ s.I, ∀ x, ‖imVec ℂ (induced r.L q w t x)‖ ≤ p.V⁻¹ / p.tierBudget 0

/-- Perturbed data. Note: for ambient drift we don't even ask for
smallness of derivative changes, or a sharp condition on divergence. -/
structure Nearby (p : TierBudgets) (r : Arena) (s : Segment)
    (ν : ℝ → ℂ) (q : Field C3) (m : R3 → C3)
    (ζ : ℝ → ℂ) (h : Field C3) (f : R3 → C3) : Prop where
  viscosity : ContinuousOnR ζ s.I
  diff : ∀ t ∈ s.I, ‖ζ t - ((p.V⁻¹ ^ 2 : ℝ) : ℂ)‖ ≤ p.V⁻¹ ^ 2 / p.tierBudget 159000
  nearν : ∀ t ∈ s.I, ‖ζ t - ν t‖ ≤ (p.tierBudget 264000)⁻¹
  nearq : ∀ t ∈ s.I, ∀ x, ‖h t x - q t x‖ ≤ (p.tierBudget 264000)⁻¹
  nearm : bcNorm 1 (f - m) ≤ (p.tierBudget 264000)⁻¹
  reg : SpatiallyPeriodic 4 r.L f
  crudeq : ∀ t ∈ s.I, bcNorm 2 (h t) ≤ p.tierBudget 295000
  crudem : bcNorm 3 f ≤ p.tierBudget 295000

class TinyLaw (p : TierBudgets) : Prop where
  stable {r s ν q w m Θ ζ h f} {k : ℕ} :
    Ground p r s Θ → r.Good p s → s.Good →
    Stable p r s ν q w m → Nearby p r s ν q m ζ h f →
    4 ≤ k → CxRPer k r.L h s.I → SpatiallyPeriodic k r.L (curl f) →
    let u := chamber r.L ζ h 0 s.a (curl f)
    Chamber.Regular k r.L ζ h 0 s.a (curl f) s.b ∧
      (∀ t ∈ s.I, ∀ x, ‖u t x - w t x‖ ≤ (p.tierBudget 252000)⁻¹) ∧
      (∀ t ∈ s.I, bcNorm 1 (biotSavart r.L (u t) - biotSavart r.L (w t)) ≤ (p.tierBudget 252000)⁻¹)

end LP
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
