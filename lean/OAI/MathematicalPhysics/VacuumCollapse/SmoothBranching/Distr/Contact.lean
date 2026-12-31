module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Device

/-!
# Contact singularity gains

Interface for V.I4.2. In the kernel pairing for a fixed
receiver, `Z` gives sender coordinates from spacetime; the incoming ray meets a
curve of outgoing rays (exact contacts `z.2 = 0`). With sky-Hessian testing
at each end, one gets unbounded gain of either sign by shooting near the contact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set MeasureTheory WJ Stab.Port.Control
open scoped Topology Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-- Data of a direct contact. Sender variable `z : Desk` with chart turn `turn z`;
receiver variable `y : V 2`.

We only ask about the given spacetime region Ω (a patch at the contact); the
functional `u` there has an incoming wave source along `X` (plus smooth terms).
Applying it to outgoing rays defines, up to smooth terms, the kernel K in an
off-contact region (tested against a sender density).
-/
structure Contact (I : Type) [Fintype I] (K : Desk → V 2 → ℝ)
    (turn : Desk → V 2 → Desk) where
  Ω : Set (V 4)
  u : V 2 → Sq (V 4 → I → ℝ)
  l : V 4 → LC I ℝ
  J : Set ℝ
  t₀ : ℝ
  X : V 2 → ℝ → V 4
  D : V 2 → ℝ → I → ℝ
  b : V 2 → V 4 → I → ℝ
  Z : V 4 → Desk
  C : V 4 → I → ℝ
  err : Desk → V 2 → ℝ
  isOpen : IsOpen Ω
  weak : ∀ᶠ y in 𝓝 0, ∀ x ∈ Ω, Weak (u y) x
  tested : ∀ h, Test h Ω → Sm (fun y => dotPair (u y) h) 0
  sm_l : ∀ x ∈ Ω, Sm l x
  compact : IsCompact J
  mem : J ∈ 𝓝 t₀
  sm_X : ∀ t ∈ J, Sm (Function.uncurry X) (0,t)
  sm_D : ∀ t ∈ J, Sm (Function.uncurry D) (0,t)
  sm_b : ∀ x ∈ Ω, Sm (Function.uncurry b) (0,x)
  wave : ∀ h, Test h Ω → ∀ᶠ y in 𝓝 0,
    dotPair (u y) (lapp l h) =
      (∫ t in J, h (X y t) ⬝ᵥ D y t) + ∫ x, h x ⬝ᵥ b y x
  test_C : Test C Ω
  sm_Z : ∀ x ∈ tsupport C, Sm Z x
  elliptic : ∀ x ∈ tsupport C, ∀ p : V 2, p ≠ 0 →
    let ξ := grad (fun x => p ⬝ᵥ (Z x).2) x
    ξ ⬝ᵥ ((l x).a *ᵥ ξ) ≠ 0
  center : Z (X 0 t₀) = 0
  cross : Function.Surjective (fderiv ℝ (fun y => (Z (X y t₀)).2) 0)
  couples : C (X 0 t₀) ⬝ᵥ D 0 t₀ ≠ 0
  shape : ∀ t ∈ J, X 0 t ∈ tsupport C →
    (Z (X 0 t)).2 = 0 ∧ (Z (X 0 t) = 0 → t = t₀)
  sm_turn : Sm (Function.uncurry turn) (0,0)
  turn_zero : ∀ᶠ z in 𝓝 0, turn z 0 = z
  turn_center : ∀ᶠ p in 𝓝 0, (turn 0 p).2 = p
  sm_err : Sm (Function.uncurry err) (0,0)
  sm_K : ∀ᶠ z in 𝓝 (0 : Desk), z.2 ≠ 0 → Sm (Function.uncurry K) (z,0)
  kernel : ∃ S ∈ 𝓝 (0 : Desk),
    ∀ a : Desk → ℝ, Test a {z ∈ S | z.2 ≠ 0} → ∀ᶠ y in 𝓝 0,
      (∫ z, a z * (K z y - err z y)) = dotPair (u y) (fun x => a (Z x) • C x)

class ContactSigns : Prop where
  /-- Unbounded gain of either sign by choosing the sender near the contact. -/
  signs {I : Type} [Fintype I] {K turn} (c : Contact I K turn)
      {U} (hU : U ∈ 𝓝 (0 : Desk)) {σ : ℝ} (hσ : σ ≠ 0) (M : ℝ) :
    ∃ z ∈ U, z.2 ≠ 0 ∧ M < σ * mixed (fun y => mixed (fun p => K (turn z p) y))

namespace Contact
export ContactSigns (signs)
end Contact

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
