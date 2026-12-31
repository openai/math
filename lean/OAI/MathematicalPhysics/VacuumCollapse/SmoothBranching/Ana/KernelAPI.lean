module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Ball
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffDefs

/-!
# Kernel contract for analytic data correction

For Zd4 (analytic approximation). We need an approximate inverse of the
constant-principal-part operator `Constraint.L`, exact modulo a fixed
finite-rank projection-like term. Bounds are with Gaussian weight, on
holomorphic tubes and also for derivatives on the real slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise
open Constraint

/-- Labels of the finite-rank defect (source component and moment). -/
abbrev Slot := Option (Fin 3) × Option (Fin 3)

set_option genSizeOf false
set_option genInjectivity false

/-- Interface to an explicit integral operator.

`Q` gives a jet: a pair of symmetric matrices and the gradient of the
first one. `b` and `ℓ` are defect profiles and moment functionals.

Tube estimates hold uniformly for radii up to one. The real `C^j` estimate
is only needed for inputs also controlled on some tube; the constant is
independent of the tube radius and bound. -/
structure Kernel where
  Q : Source → V 3 → Change.Jet
  b : Slot → Source
  ℓ : Slot → Source → ℝ
  c : ℝ
  cpos : 0 < c
  cj : ℕ → ℝ
  cjpos : ∀ j, 0 < cj j
  b_tBall : ∀ i, TBall embSrc 4 1 (b i) c
  Q_tBall : ∀ {r f a}, r ≤ 1 → TBall embSrc 1 r f a →
    TBall embJet 1 r (Q f) (c * a)
  Q_cBall : ∀ {f j a}, TBound embSrc 1 f → CBall 1 j f a →
    CBall 1 j (Q f) (cj j * a)
  ℓ_bound : ∀ i {r f a}, TBall embSrc 1 r f a → |ℓ i f| ≤ c * a
  Q_sub : ∀ {f g}, TBound embSrc 1 f → TBound embSrc 1 g →
    Q (f - g) = Q f - Q g
  ℓ_sub : ∀ i {f g}, TBound embSrc 1 f → TBound embSrc 1 g →
    ℓ i (f - g) = ℓ i f - ℓ i g
  Q_symm : ∀ f, IsSymm (fun x => (Q f x).1)
  Q_jet : ∀ {f a}, TBound embSrc 1 f → CBall 1 1 f a →
    Change.jet (fun x => (Q f x).1) = Q f
  Q_inverse : ∀ {f a}, TBound embSrc 1 f → CBall 1 1 f a →
    L (fun x => (Q f x).1) = f - ∑ i, ℓ i f • b i
  b_eff : ∀ i, Eff (b i)
  Q_eff : ∀ r a, Eff (fun f : {f // TBall embSrc 1 r f a} => Q f.val)
  ℓ_eff : ∀ i r a, Eff (fun f : {f // TBall embSrc 1 r f a} => ℓ i f.val)

class KernelAPI : Prop where
  exists_kernel : Nonempty Kernel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
