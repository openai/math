module
public import OAI.NumberTheory.BSD.C07.OK.Tors
public import OAI.NumberTheory.BSD.AG.Marks.API

/-!
# Nonvanishing of torsion multipliers

At the origin, use nonvanishing of the marker assigned to a nonzero row.
Away from the origin, it follows even without that restriction,
by evaluating at zero and using no common base point.
-/

public section
namespace OAI.NumberTheory.BSD

open RankCircuits.EC
variable [PMarkAPI] [MarkAPI]

theorem pmark_at_origin_ne_zero (E : Geo) {c v P n} (hv : RatRow c v) (hne : P ≠ 0)
    (h : pmarkPeriod P ∣ n) :
    pmark E c v P n 0 ≠ 0 := by
  refine (pmark_noBase E c v h (show pmarkPeriod 0 ∣ 2 by simp) hne 0).resolve_right ?_
  simp [pmark_origin E hv, rowZ_apply_zero]

theorem pmark_ne_zero (E : Geo) {c v P n} (hv : RatRow c v) (hne : v ≠ 0)
    (h : pmarkPeriod P ∣ n) :
    pmark E c v P n ≠ 0 := by
  by_cases hP : P = 0
  · subst P
    rw [pmark_origin E hv (by simpa using h)]
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (rowZ_ne_zero E hv hne)
    exact Function.ne_iff.mpr ⟨x,pow_ne_zero n hx⟩
  exact Function.ne_iff.mpr ⟨_,pmark_at_origin_ne_zero E hv hP h⟩

namespace Horiz

open Lit Filter

theorem eventually_tors_ne_zero (E : Geo) {c v P} {r : ℚ}
    (hv : RatRow c v) (hne : v ≠ 0) (hP : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    ∀ᶠ D in dlarge, tors E c v P r D ≠ 0 := by
  filter_upwards [eventually_pmarkPeriod_dvd hP hr] with D h
  exact pmark_ne_zero E hv hne h

end Horiz
end OAI.NumberTheory.BSD
