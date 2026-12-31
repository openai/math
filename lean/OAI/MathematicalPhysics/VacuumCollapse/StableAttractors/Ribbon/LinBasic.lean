module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.TubeSpan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Ribbon linear operators

`Lin` is the wave system obtained in tube coordinates
after multiplication by d. `Lead` is its leading model on oscillatory terms,
comprising axial transport and a transverse Schrödinger operator with real
quadratic Hamiltonian. Both operators can act on fields depending on a phase
variable ψ, differentiating as if evaluated at ψ = u / λ.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Second order system with scalar principal part. -/
structure Lin (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : X 4 → Mat 4
  b : X 4 → Fin 4 → (E →L[ℝ] E)
  c : X 4 → (E →L[ℝ] E)

def Lin.apply (L : Lin E) (f : X 4 → E) (x : X 4) : E :=
  (∑ i, ∑ j, L.a x i j • pd i (pd j f) x) + (∑ i, L.b x i (pd i f x)) + L.c x (f x)

/-- On circle fields: introduce phase derivatives. -/
def Lin.circle (L : Lin E) (s : Span) (f : X 4 × ℝ → E) (p : X 4 × ℝ) : E :=
  L.apply (fun y ↦ f (y, p.2 + (y 0 - p.1 0) / s.lam)) p.1

/-- Scalar coefficients for paraxial propagation, as functions of (u, t).
`a` is the nonzero axial 03 coefficient. `M,L,N` are transverse quadratic
Hamiltonian matrices (expect M and N symmetric). -/
structure Quad where
  a : ℝ × ℝ → ℝ
  M : ℝ × ℝ → Mat 2
  L : ℝ × ℝ → Mat 2
  N : ℝ × ℝ → Mat 2

/-- Also `D` acting on polarizations. -/
structure Lead (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] extends Quad where
  D : ℝ × ℝ → (E →L[ℝ] E)

def Lead.block (H : Lead E) (pr : E →L[ℝ] F) (ι : F →L[ℝ] E) : Lead F :=
  { H with D z := pr.comp ((H.D z).comp ι) }

def axisPt (z : ℝ × ℝ) : X 4 := ixt z.1 0 z.2
def axisKey (x : X 4) : ℝ × ℝ := (x 0, x 3)

/-- Extract quadratic coefficients from aligned principal part. -/
def Quad.mkOf (a : X 4 → Mat 4) : Quad where
  a z := a (axisPt z) 3 0
  M z i j := a (axisPt z) (tx i) (tx j) / a (axisPt z) 3 0
  L z i j := pd (tx j) (fun x ↦ a x (tx i) 0) (axisPt z) / a (axisPt z) 3 0
  N z i j := pd (tx i) (pd (tx j) (fun x ↦ a x 0 0)) (axisPt z) / (2 * a (axisPt z) 3 0)

/-- Extract leading paraxial model. -/
def Lin.lead (L : Lin E) : Lead E where
  toQuad := Quad.mkOf L.a
  D z := (2 * L.a (axisPt z) 3 0)⁻¹ • L.b (axisPt z) 0

/-- Paraxial approximation to `Lin.circle`. -/
def Lead.apply (H : Lead E) (s : Span) (f : X 4 × ℝ → E) (p : X 4 × ℝ) : E :=
  let z := axisKey p.1
  let x := xx p.1
  let u := pd (.inr ()) f
  (2 * H.a z / s.lam) • (pd (.inl 3) u p +
      (∑ i, (H.L z).mv x i • pd (.inl (tx i)) u p) + H.D z (u p))
  + H.a z • (∑ i, ∑ j, H.M z i j • pd (.inl (tx i)) (pd (.inl (tx j)) f) p)
  + (H.a z * (H.N z).bil x x / s.lam ^ 2) • pd (.inr ()) u p

/-- Transverse phase-space variables. -/
abbrev XP := X 2 × X 2

/-- Generator, linear in (L, M, N). -/
def Quad.hamL : (Mat 2 × Mat 2 × Mat 2) →L[ℝ] (XP →L[ℝ] XP) := by
  refine LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ (fun A y ↦
    (A.1.mv y.1 + A.2.1.mv y.2, -(A.2.2.mv y.1 + A.1.tp.mv y.2))) ?_ ?_ ?_ ?_)
  all_goals
    intros
    ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Mat.mv, Mat.tp, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, ← Finset.smul_sum, smul_add, smul_neg,
        Finset.sum_add_distrib] <;> abel

/-- Quadratic Hamiltonian generator. -/
def Quad.ham (H : Quad) (z : ℝ × ℝ) : XP →L[ℝ] XP :=
  Quad.hamL (H.L z, H.M z, H.N z)

lemma Quad.ham_apply (H : Quad) (z : ℝ × ℝ) (y : XP) :
    H.ham z y = ((H.L z).mv y.1 + (H.M z).mv y.2,
      -((H.N z).mv y.1 + (H.L z).tp.mv y.2)) := rfl

/-- Transverse Jacobi (symplectic) transfer at fixed label u. -/
def Quad.S (H : Quad) (u r t : ℝ) : XP →L[ℝ] XP :=
  Ode.prop (fun t ↦ H.ham (u, t)) r t

/-- Generator for transport *after* removing scalar skew-adjoint paraxial flow. -/
def Lead.transGen (H : Lead E) (z : ℝ × ℝ) : E →L[ℝ] E :=
  -H.D z + ((H.L z).tr / 2) • ContinuousLinearMap.id ℝ E

def Lead.trans (H : Lead E) (u r t : ℝ) : E →L[ℝ] E :=
  Ode.prop (fun t ↦ H.transGen (u, t)) r t

/-- Component grade split for the Edge estimate. Grade i=0 for ee, i=2 for nn,
i=1 middle. Also allows trivial split concentrated at 0 (scalar equations). -/
structure Grades (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  cut : Fin 3 → (E →L[ℝ] E)
  sum_eq : ∑ i, cut i = .id ℝ E
  comp_zero (i j) : i ≠ j → (cut i).comp (cut j) = 0

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
