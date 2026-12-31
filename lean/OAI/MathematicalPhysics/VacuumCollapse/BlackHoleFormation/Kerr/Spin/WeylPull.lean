module
public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrWeylCodec
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanOps

/-!
# Spin Bianchi symbol in a moving frame

If `d i` are (covariant) derivatives of a Weyl spinor in **coordinate**
directions, the cyclic identity for the associated two-forms implies
`Good` upon converting the derivative index to frame components.

We also give the `toTwo`, `ofTwo` maps in bundled form.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spin

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Matrix

noncomputable section
open SmoothBranching
open scoped SmoothBranching.PolyFamily
open SmoothBranching.CEFE

@[expose] public section

def toTwoL : Spin →L[ℝ] Two LorAlg := (lin_toTwo.mk' _).toContinuousLinearMap

def ofTwoL : Two LorAlg →L[ℝ] Spin := (lin_ofTwo.mk' _).toContinuousLinearMap

lemma toTwoL_apply (y) : toTwoL y = toTwo y := rfl
lemma ofTwoL_apply (w) : ofTwoL w = ofTwo w := rfl

end

private def term (d : Fin 4 → Spin) (E : Mat 4 4) (u v w : V 4) : LorAlg :=
  on₂ (toTwo (∑ i, u i • d i)) (E *ᵥ v) (E *ᵥ w)

variable (d : Fin 4 → Spin) (E : Mat 4 4)

/-- Transfer coordinate cyclic identity to the spin Bianchi symbol,
given a coframe matrix `E` with inverse `F`. -/
public theorem good_of_pull (F : Mat 4 4) (he : E * F = 1)
    (hb : ∀ i j k,
      on₂ (toTwo (d i)) (E.col j) (E.col k) +
        on₂ (toTwo (d j)) (E.col k) (E.col i) +
        on₂ (toTwo (d k)) (E.col i) (E.col j) = 0) :
    Good (fun i => ∑ j, F j i • d j) := by
  have cyclic (u v w) : term d E u v w + term d E v w u + term d E w u v = 0 := by
    revert u
    refine eq_of_e4 (by poly_fam) (by poly_fam) fun i => ?_
    revert v
    refine eq_of_e4 (by poly_fam) (by poly_fam) fun j => ?_
    revert w
    refine eq_of_e4 (by poly_fam) (by poly_fam) fun k => ?_
    simp only [term, e4, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.mulVec_single_one]
    exact hb i j k
  have ha (i) : E *ᵥ F.col i = e4 i := by
    change (E * F).col i = e4 i
    rw [he]
    funext k
    exact Matrix.one_apply.trans (Pi.single_apply ..).symm
  have hz : tri (fun _ _ _ => 0) = (0 : Tri LorAlg) := by funext i; fin_cases i <;> rfl
  rw [good_iff, d₂, cyc, ← hz]
  refine congrArg tri ?_
  funext i j k
  have h := cyclic (F.col i) (F.col j) (F.col k)
  simp only [term, ha, on₂_e4] at h
  exact h

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spin
