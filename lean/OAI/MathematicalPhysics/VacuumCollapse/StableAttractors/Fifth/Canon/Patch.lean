module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.PatchDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.ImplPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra

-- internal

/-!
# Base geometry on the print patch, passed to jets

Short API for using `Base` geometry and its chart change as inputs
to `Nil` calculations, notably in the Scene before superposition.
See `Canon.Contract` for the assumptions `Clean`.

* `Lift` bridges calculations on fields and in the jet ring.
* `arc_fields`: given a plotted `Base` arc, `velocity` links the
  family of sheet germs with the paired sheet (germ plus first variation).
* `Clean` geometry: paired sheet before and after `trim` meets
  algebraic requirements on the scale and change of chart.
  We also provide residual costs in the actual gauge. In the
  canonical gauge `trim` kills three of the varied errors by construction;
  the Einstein equation there will be handled separately using covariance.

Proofs (used also by `Canon.Impl.Operator`) in `Canon.Impl.Patch`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false
open scoped Accelerate

open ER DualNumber
open Ep (K)

variable [Epoch] [ladder : Ladder]
include ladder

-- uniform API signatures

set_option linter.unusedSectionVars false

variable {b δ : ℋ Base} {c : ℋ GFix} {x : ℋ (X 4)} {a d : ℝ}

namespace Base

theorem Sized.rj (h : Sized b a) (hx : World x) :
    K.RJ x (b.frozen.sheet b.g) (germ b x) := /-impl-/
  h.state_jet hx

theorem Sized.budget (h : Sized b a) (hx : World x) (hd : Ep.z ≤ d) :
    Sheet.Budget (K.jetWorth d) d a (germ b x) := /-impl-/
  h.budget' hx hd

theorem Ok.lift (h : Ok b) (hx : World x) :
    Frozen.Lift K x b.frozen b.g (germ b x) := /-impl-/
  h.lift' hx

theorem Ok.funded (h : Ok b) (hx : World x) (hd : Ep.z ≤ d) :
    Sheet.Funded (K.jetWorth d) d (germ b x) := /-impl-/
  h.funded' hx hd

theorem Ok.plot_inverse (h : Ok b) (hx : World x) {g : ℋ (ℝ → Ten ℝ)}
    (hp : K.Plot .arc g) (hc : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd (-0.1) (g t - b.g x)) :
    K.Plot .arc (fun t => invTen (g t)) := /-impl-/
  ((h.sound hx).both_plot hp hc).fst

/-- Velocity of base geometry. -/
theorem arc_fields {f : ℋ (ℝ → Base)} {gain reset : ℋ ℝ}
    (hg : K.Modt gain) (hr : K.Modt reset)
    (hb : Ok b) (hs : Sized δ a)
    (reg : ∀ t : ℋ ℝ, K.Bd 0 t → Ok (f t))
    (close : ∀ t : ℋ ℝ, K.Bd 0 t → ∀ x : ℋ (X 4), World x →
      K.Bd (-0.1) ((f t).g x - b.g x))
    (arc : ∀ x : ℋ (X 4), World x → K.Plot .arc (fun t => (f t).pack x))
    (base : ∀ x : ℋ (X 4), World x → K.Negl ((f 0).pack x - b.pack x))
    (var : ∀ x : ℋ (X 4), World x →
      K.Negl (gain • K.pcoeff .arc (fun t => (f t).pack x) 1 - δ.pack x))
    (hx : World x) :
    (K.velocity gain reset).Fields (path f x) (paired b δ x) := /-impl-/
  Arc.fields ⟨hg, hr, hb, hs, reg, close, arc, base, var⟩ hx

end Base

namespace Clean

variable (h : Clean b δ c) (hx : World x)
include h hx

theorem boost : K.Sym Ep.z 0.001 (c.boost b δ) x := /-impl-/
  (h.boost_ok hx).1

/-- The incoming varied scale-form channel is half the derivative
of boost, up to negligible error to all orders. -/
theorem boost_form (j : Fin 4) (d : ℝ) :
    K.Sym Ep.z d (fun y => Raw.z (δ.a y) j - pd j (c.boost b δ) y / 2) x := /-impl-/ by
  have q : K.RealJet x (fun y => pd j (c.boost b δ) y / 2)
      (K.diff4 j (Js x (c.boost b δ)) * half) :=
    ((Scale.RealJet.of_sym (h.boost hx)).pd j).half
  apply ((h.sized.rep_z hx j).sub q).sym_iff.mpr
  rw [mul_comm, (h.boost_ok hx).2, sub_self]
  exact (K.jetWorth Ep.z).zero'

theorem trim_budget (hd : Ep.z ≤ d) {a : ℝ} (hm : K.Sym d a (c.metric b δ) x) :
    Sheet.Budget (K.jetWorth d) d a (Base.germ (c.trim b δ) x) := /-impl-/
  h.trim_budget' hx hd hm

theorem repositions :
    Sheet.Repositions K.diff4 (Base.paired b δ x)
      (Base.paired b (c.trim b δ) x) (Jr x c.v) (Js x (c.boost b δ)) := /-impl-/
  h.repositions' hx

/-- Scaling for actual and canonical sheets. -/
theorem scaled {e : ℋ Base}
    (he : @e = @δ ∨ @e = (fun [Cur] => c.trim b δ)) :
    Sheet.Scaled dualDiff (Base.paired b e x)
      (Base.duoScale b e x) (Ring.inverse (Base.duoScale b e x)) ∧
    (dCost Ep.z).pay 0 (Base.duoScale b e x) ∧
    (dCost Ep.z).pay 0 (Ring.inverse (Base.duoScale b e x)) := /-impl-/
  h.scaled' hx he

/-- Residual costs on the original sheet. -/
theorem actual :
    let s := Base.paired b δ x
    let W := dCost Ep.l
    let r := -1.975 * Ep.b
    W.pay r s.lam ∧ W.vec r s.f ∧ W.vec r (s.C dualDiff) ∧ W.vec r (s.F dualDiff) := /-impl-/
  h.actual' hx

/-- Exact canonical gauge conditions on variation. -/
theorem canonical :
    let s := Base.paired b (c.trim b δ) x
    s.lam.snd = 0 ∧ sndV s.f = 0 ∧ sndV (s.C dualDiff) = 0 := /-impl-/
  h.canonical' hx

end Clean

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
