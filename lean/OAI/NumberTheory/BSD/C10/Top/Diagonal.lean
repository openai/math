module

public import OAI.NumberTheory.BSD.C10.Pair.Core
public import OAI.NumberTheory.BSD.C10.Stage.Rank
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Score transfer

At the root pair seed, rank of any formula along diagonal directions
has an ordinary derivative given by a noise score. Two formulas
representing the same cut give exactly the same derivative, by
taking their intersection.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.PairSeed

open QHerm Filter
open scoped Topology

variable {e : Engine} (d : PairSeed e)
variable {I : Idx} {E : e.External}

def integrand (f : Formula e (d.root.pow I).cfg E)
    (Z : QHerm I) (θ : I → Θ) :=
  (d.root.pow I).p.rank ((d.root.pow I).varX Z θ) f

def SamplesContinuous : Prop :=
  ∀ {I : Idx} [Nonempty I] {E} (f : Formula e (d.root.pow I).cfg E)
    {Z : QHerm I}, (d.root.pow I).Legal Z → Continuous (d.integrand f Z)

def score (f : Formula e (d.root.pow I).cfg E) (i : I) :=
  d.noise.D i (d.integrand f 0)

variable {d}

theorem Core.axis (h : d.Core) {i : I} {t : ℝ} {θ φ : I → Θ}
    (hs : Noise.Shifted i t θ φ) (Z : QHerm I) :
    (d.root.pow I).varX (Z + t • rankOne (QCol.e i)) θ =
      (d.root.pow I).varX Z φ := by
  have q : Pi.single i t = fun j => (φ j : ℝ) - (θ j : ℝ) := by
    ext j
    by_cases hj : j = i
    · subst j; simp [hs.1]
    · simp [hj, hs.2 j hj]
  rw [← diagonal_single, q, h.shift]

variable [Nonempty I]

theorem SamplesContinuous.rho_eq (hc : d.SamplesContinuous)
    (f : Formula e (d.root.pow I).cfg E)
    {Z : QHerm I} (hz : (d.root.pow I).Legal Z) :
    (d.root.pow I).rho Z f = d.noise.E (d.integrand f Z) :=
  d.noise.mean_pow_eq_E (hc f hz)

variable (h : d.Core) (hc : d.SamplesContinuous)
include h hc

theorem hasLineDerivAt_score (f : Formula e (d.root.pow I).cfg E) (i : I) :
    HasLineDerivAt ℝ (fun Z => (d.root.pow I).rho Z f)
      (d.score f i) 0 (rankOne (QCol.e i)) := by
  have hd : HasLineDerivAt ℝ (fun Z => d.noise.E (d.integrand f Z))
      (d.score f i) 0 (rankOne (QCol.e i)) := by
    have m (t : ℝ) (θ φ) (hs : Noise.Shifted i t θ φ) :
        d.integrand f (0 + t • rankOne (QCol.e i)) θ =
          d.integrand f (0 + (0:ℝ) • rankOne (QCol.e i)) φ := by
      rw [integrand, h.axis hs, zero_smul, add_zero]
      rfl
    have hh := d.noise.hasDerivAt_E i (fun t => d.integrand f (0 + t • rankOne (QCol.e i)))
      (hc f (by simp)) (Eventually.of_forall m)
    rw [zero_smul, add_zero] at hh
    exact hh
  exact hd.congr_of_eventuallyEq
    ((d.root.pow I).legal_zero.eventually.mono (fun _ => hc.rho_eq f))

/-- At contact formula ranks, the score is determined. -/
theorem score_eq_of_le {f g : Formula e (d.root.pow I).cfg E}
    (hle : f ≤ g) (he : (d.root.pow I).rho 0 f = (d.root.pow I).rho 0 g) (i : I) :
    d.score f i = d.score g i := by
  apply sub_eq_zero.mp
  let k := fun Z => (d.root.pow I).rho Z f - (d.root.pow I).rho Z g
  have m : IsLocalMax (fun t : ℝ => k (0 + t • rankOne (QCol.e i))) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only [k]
    rw [zero_smul, add_zero, he, sub_self]
    exact sub_nonpos.mpr ((d.root.pow I).rho_mono _ hle)
  exact m.hasDerivAt_eq_zero (HasDerivAt.sub
    (hasLineDerivAt_score h hc f i)
    (hasLineDerivAt_score h hc g i))

end OAI.NumberTheory.BSD.C10.PairSeed
