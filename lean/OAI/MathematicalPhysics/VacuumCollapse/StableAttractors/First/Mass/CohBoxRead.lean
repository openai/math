module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze.Iris -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Mass.CohBox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovPlane

/-!
# Reading a macro mass on short plane tests

Interface to `Coh.Iris`: if an array of hard waves, after rotation,
reads like a list of planes near a point, evaluate the mass operator
there by freezing the symbol (even, so the signs don't matter).
RSS accuracy `N⁻¹` up to subpower loss.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Mass

set_option autoImplicit false

open Stat

/-- Frozen row for an application of M. -/
@[expose] def row {I : Type} [Trial] (m : Box) (s : Spectrum) (x : X 4)
    (q : PlaneList I) (i : Index) (j : I × Bool) : ℂ :=
  ∑ k : Index, m i k (x, freq • s.k x (q.xi j.1)) * q.row s x ⟨[], k.1, k.2⟩ 0 j

variable [Run]
attribute [local instance] Run.curr

variable {m : ℋ Box} {M : ℋ MOp} {s : ℋ Spectrum}
variable {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]

open Coh.Freeze in -- internal
theorem read
    {x : ℋ (X 4)} {a : ℋ (I × Bool → Met)} {q : ℋ (PlaneList I)}
    {U : ℋ (I × Bool → I × Bool → ℂ)}
    (hm : Good m) (hM : Represents m M)
    (hx : Ev (x ≠ 0)) (hs : Spectrum.Regular N s) (hI : Few N I)
    (ha : Price 1 1 .sup 0 (fun (_ : Unit) j (_ : Unit) => a j))
    (ht : PlaneList.Test N s x a U q) (i : Index) :
    N.Bd (-1) (rss ((fun j => ∑ k, U k j * (M (a k) x i.1 i.2 : ℂ)) - row m s x q i)) := /-impl-/ by
  have r := mass_read hm hM hx hs (hI.prod (Few.const _)) ha ht i.1 i.2
  have e : Ev (∀ k ξ, m i k (x, -ξ) = m i k (x, ξ)) := by
    refine Ev.forall_finite.mpr fun k => ?_
    evt [hm.real i k, hx] with h hx
    intro ξ
    simpa [entry] using h x hx ξ
  have er := r.error
  rw [zero_sub] at er
  refine er.congr ?_
  evt [e] with e
  unfold rotate
  congr 1
  funext j
  simp only [apply, row, Prod.mk.eta, row_val, mode_zero, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro k _
  cases hj : j.2 <;> simp [wave, sign, hj, e]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Mass
