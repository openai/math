module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Base

/-!
# Qualitative slab regularity contracts

Regardless of shock costs, periodic-in-space fields on a closed time interval
have the usual inclusions from classical regularity to the Workshop gauges.
Conversely on full space the wave gauge of the solution yields classical
regularity (with loss) on the open time interval.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Set Micro Ground Ultra Ha

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open WJ

class QualAPI : Prop where
  iso {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a b : ℝ} {s : ℕ} {u : Ground E} (h : a < b)
      (hu : u.Class s (Icc a b)) (hp : u.Per (Icc a b)) :
    (Iso s (Icc a b)).mem u

  wave {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {a b : ℝ} {s : ℕ} {u : Ground E} (h : a < b) (hs : 1 ≤ s)
      (hu : u.Class (s+1) (Icc a b)) (hp : u.Per (Icc a b)) :
    (Wave s (Icc a b)).mem u

  force {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {a b : ℝ} {s : ℕ} {c : Shop} {f : Ground E} (h : a < b) (hs : 1 ≤ s)
      (hf : f.Class s (Icc a b)) (hp : f.Per (Icc a b))
      (hsafe : ∀ t ∈ Icc a b, c.Safe t (f t)) :
    (c.force s (Icc a b)).mem f

  fit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {a b r : ℝ} {u : Ground E} (h : a < b)
      (hu : u.Class 7 (Icc a b)) (hp : u.Per (Icc a b)) (hr : InBall r u) :
    (fshop r).FitsOn (Icc a b) u

  sol {I : Type} [Fintype I] {a b r : ℝ} {s : ℕ}
      {u : Ground (I → ℂ)} (h : a < b) (hs : 6 ≤ s)
      (hu : u.Class (s+1) (Icc a b)) (hp : u.Per (Icc a b)) (hr : InBall r u)
      (L : Ground (LC I ℝ)) (d : Delay I) (w : ℂ) :
    (mach L d).Sol (fshop r) s (Icc a b) (pairing (op L d u) w) (pairing u w)

  seam {I : Type} [Fintype I] {P : ℝ} {z : ℂ}
      {u : Ground (I → ℂ)} (hu : Twist P z u) (w : ℂ) :
    (pairing u w).pair P = (pairing u (w*z)).pair 0

  boot {I : Type} [Fintype I] {a b : ℝ} {s : ℕ}
      {L : Ground (LC I ℝ)} {u f : Ground (I → ℝ)} (h : a < b) (hs : 20 ≤ s)
      (hu : u.Class 2 (Icc a b)) (hw : (Wave s (Icc a b)).mem u)
      (hL : L.Class (s+1) (Icc a b)) (hp : L.Per (Icc a b))
      (hn : ∀ t ∈ Icc a b, ∀ x, (L t x).a 0 0 = -1)
      (hf : f.Class (s+1) (Icc a b)) (hfp : f.Per (Icc a b))
      (he : EqOn ((mach L .off).op u) f (Icc a b)) :
    u.Class (s-7) (Ioo a b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
