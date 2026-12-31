module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Short Hamilton passages versus null rays

Elementary tools to convert between the auxiliary Hamilton-time formalism
and the slice-time null flow used for wavefront propagation statements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter Set Topology Bichar
open Laser.Cross (Passage)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Locally C² wave principal matrix defining the given conformal structure. -/
structure Same (A : Principal) (g : Met) (x : V 4) : Prop where
  cd : ContDiffAt ℝ 2 A x
  pos : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, 0 < c ∧ A y = c • (g y)⁻¹

/-- Lies on the indicated scaled null lift. -/
def Lies (g : Met) (s : ℝ) (e : Phase) (r : ℝ) (x p : V 4) : Prop :=
  x = tx (x 0) (ray g s e (x 0)).1 ∧ p = r • cov g (x 0) (ray g s e (x 0))

/-- A step taken near a given point (within δ), lying on the lifted segment. -/
structure Step (A : Principal) (g : Met) (s : ℝ) (e : Phase) (t r : ℝ)
    (x p : V 4) (δ : ℝ) (P : Passage) : Prop where
  good : P.Good
  trajectory : Trajectory A P.σ P.x P.p (Icc 0 P.H)
  short : P.H ≤ δ
  close (u) : u ∈ Icc 0 P.H → dist (P.x u) x < δ ∧ dist (P.p u) p < δ
  lies (u) : u ∈ Icc 0 P.H → P.x u 0 ∈ uIcc s t ∧ Lies g s e r (P.x u) (P.p u)
  towards : (t - s) * r * P.σ < 0

class AlongAPI : Prop where
  /-- To propagate backwards along the ray, propagate along short Hamilton steps. -/
  propagate {A : Principal} {g : Met} {s t : ℝ} {e : Phase} {r : ℝ}
      (hl : Lives g s e t) (hr : r ≠ 0)
      (hA : ∀ u ∈ uIcc s t, Same A g (tx u (ray g s e u).1))
      {M : V 4 → V 4 → Prop}
      (hend : M (tx t (ray g s e t).1) (r • cov g t (ray g s e t)))
      (hstep : ∀ u ∈ uIcc s t, ∃ δ : ℝ, 0 < δ ∧ ∀ P : Passage,
        Step A g s e t r (tx u (ray g s e u).1) (r • cov g u (ray g s e u)) δ P →
        M (P.x P.H) (P.p P.H) → M (P.x 0) (P.p 0)) :
    M (tx s e.1) (r • cov g s e)

  /-- Enough to propagate at a dense set of clean times, including endpoints. -/
  propagateDense {A : Principal} {g : Met} {s t : ℝ} {e : Phase} {r : ℝ}
      (hl : Lives g s e t) (hr : r ≠ 0)
      (hA : ∀ u ∈ uIcc s t, Same A g (tx u (ray g s e u).1))
      {M : V 4 → V 4 → Prop}
      (hend : M (tx t (ray g s e t).1) (r • cov g t (ray g s e t)))
      {Clean : V 4 → Prop}
      (hcs : Clean (tx s e.1)) (hct : Clean (tx t (ray g s e t).1))
      (hd : uIcc s t ⊆ closure {u | Clean (tx u (ray g s e u).1)})
      (hstep : ∀ u ∈ uIcc s t, ∃ δ : ℝ, 0 < δ ∧ ∀ P : Passage,
        Step A g s e t r (tx u (ray g s e u).1) (r • cov g u (ray g s e u)) δ P →
        Clean (P.x 0) → Clean (P.x P.H) →
        M (P.x P.H) (P.p P.H) → M (P.x 0) (P.p 0)) :
    M (tx s e.1) (r • cov g s e)

  /-- A short Hamilton trajectory ending at the endpoint, with the indicated
orientation, starts on the lifted segment. -/
  enter {A : Principal} {g : Met} {s t : ℝ} {e : Phase} {r σ : ℝ}
      (hl : Lives g s e t) (hA : Same A g (tx t (ray g s e t).1))
      (hr : (t - s) * r * σ < 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x p : ℝ → V 4,
      Trajectory A σ x p (Icc 0 h) →
      x h = tx t (ray g s e t).1 → p h = r • cov g t (ray g s e t) →
      x 0 0 ∈ uIoo s t ∧ Lies g s e r (x 0) (p 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ
