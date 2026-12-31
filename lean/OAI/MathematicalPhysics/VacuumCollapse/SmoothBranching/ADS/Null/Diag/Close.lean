module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieSource

/-!
# Coarse Lipschitz estimates at exchange frequencies

See ADS Xray (diagonal replacement and low kernel estimates).

Two inputs will occur often:

1. A field localized to the exchange band. For example, the low leg of a
   cubic, which can be an ordinary slot or a correction.
2. The beat response kernel, used as part of a pseudodifferential operator
   on a high leg.

Here are estimates including Lipschitz costs for the first's connection part,
and for source-point and direction dependence of the second. The frequency
*jet* version for the second is internal to the diagonal proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Micro Ultra RM Years Action
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed FastInstances.Elementwise

variable [Request] [Design] [Scene]

/-- Low leg prices, normalized by size `A`. -/
structure Short [RawKit] (k A : Hy ℝ) (v : Hy RawField) : Prop where
  lit : Ev (Lit v)
  phase_lit : Ev (Lit (projectPhase v))
  conn_lit : Ev (Lit (projectConn v))
  point (y : Hy ESU) : ‖toFn v y‖ ≲[faint] k ^ 2 * A
  phase_point (y : Hy ESU) : ‖realizePhase v y‖ ≲[faint] k ^ 2 * A
  conn_point (y : Hy ESU) : ‖toFn (projectConn v) y‖ ≲[faint] k * A
  slice (t : Hy ℝ) : wnorm 1 (atTime v t) ≲[faint] Real.sqrt k * A
  phase_slice (t : Hy ℝ) : wnorm 1 (atTime (projectPhase v) t) ≲[faint] Real.sqrt k * A
  conn_slice (t : Hy ℝ) : wnorm 1 (atTime (projectConn v) t) ≲[faint] A / Real.sqrt k
  conn_lip (y z : Hy ESU) :
    ‖toFn (projectConn v) y - toFn (projectConn v) z‖ ≲[faint] k ^ 2 * A * cdist y z

/-- Tail in units `R`. -/
def dye [Period] (n : ℕ) (R : ℝ) (x y : ESU) : ℝ :=
  ((1 + cdist x y / R) ^ n)⁻¹

class CloseAPI [Kit] [RawKit] [TieSym] : Prop where
  short {x : Hy RunField} (hx : Modest x) {k : Hy ℝ} (hk : Ev (1 ≤ k)) (h : k ≲[coarse] 1) :
    Short k 1 (cut k (injectPair x))
  of_slice {k A : Hy ℝ} (hk : Ev (1 ≤ k)) {v : Hy RawField}
      (hv : Ev (∃ w, cut k w = v))
      (hs : ∀ t : Hy ℝ, wnorm 1 (atTime v t) ≲[faint] Real.sqrt k * A) :
    Short k A v
  of_l2 {k A : Hy ℝ} (hk : Ev (1 ≤ k)) {v : Hy RawField}
      (hv : Ev (∃ w, cut k w = v)) (hs : wnorm 1 v ≲[faint] A) :
    Short k A v

  bridge_price {s : Hy Tile} {k : Hy ℝ} (hk : Ev (1 ≤ k)) (hK : Ev (1 ≤ k * s.R))
      (hr : Ev (s.R ≤ 1)) (n : ℕ) {e : Hy (Mat 4 4)} (he : ‖e - 1‖ ≺ 1)
      {π : Hy (V 4)} (hp : ‖π‖ ≐ 1) (x y : Hy ESU) :
    ‖bridge s k e x y π‖ ≲ k ^ 3 * dye n s.R x y
  bridge_lip {s : Hy Tile} {k : Hy ℝ} (hk : Ev (1 ≤ k)) (hK : Ev (1 ≤ k * s.R))
      (hr : Ev (s.R ≤ 1)) (n : ℕ) {e e' : Hy (Mat 4 4)} (he : ‖e - 1‖ ≺ 1) (he' : ‖e' - 1‖ ≺ 1)
      {π π' : Hy (V 4)} (hp : ‖π‖ ≐ 1) (hp' : ‖π'‖ ≐ 1) (x y y' : Hy ESU) :
    ‖bridge s k e x y π - bridge s k e' x y' π'‖ ≲
      k ^ 3 * (dye n s.R x y + dye n s.R x y') *
        (k * cdist y y' + ‖e - e'‖ + k * s.R * ‖π - π'‖)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
