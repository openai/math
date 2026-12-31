module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Retina
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.PenaltySection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle

/-!
# Perfect vision on saturated atoms
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

variable {k : KernelSource R G} {F : Filter (Profile G)} {w : ℝ}

variable {A : R.Bundle}

/-- A rank certificate in generic-cut notation. -/
theorem EyeLaws.retina_eq_of_ge (l : k.EyeLaws F w) {S : Sb A.obj}
    {x : ((k.T w).tensor A).Cut} (hx : ((k.T w).tensor A).Rational x)
    (h : k.Obs F w S (((k.T w).tensor A).sat x))
    (hr : k.mult * R.capacity w S.obj ≤ rk x) :
    k.retina F w A S = x := by
  rw [retina, l.eye_eq_of_ge h (by rw [hx.rk_at_sat]; exact hr), hx.fiber_sat]

namespace Good

variable [R.Ambient] [PenaltyAPI] [KernelAPI]
    [T2Space G] [SecondCountableTopology G]
    {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    (hk : k.Good s m) [F.NeBot] (hw : 0 < w) (hF : F ≤ k.focusing w 1)
    {S : A.Cut}

include hk hw

omit [PenaltyAPI] in
private theorem rank_braid_sections (hs : s.Core A S) (hr : A.Rational S) :
    rk ((tBraid _ _).hom.push (k.sections s w A S)) =
      k.mult * R.capacity w (A.sat S).obj :=
  ((len _).sb_push_monic (tBraid ..).hom_monic _).trans
    ((hk.sectionLaws.rk_sections hw.le hs).trans (by rw [hr.capacity_sat]))

include hF

theorem retina_sat (hs : s.Core A S) (hr : A.Rational S) :
    k.retina F w A (A.sat S) = (tBraid _ _).hom.push (k.sections s w A S) := by
  refine (hk.eyeLaws hw hF).retina_eq_of_ge ?_ (hk.obs_sections hw hF hs hr)
    (rank_braid_sections hk hw hs hr).ge
  have h := (hk.sectionLaws.clear_sections hw.le hs).asRat
  rw [← Bundle.map_tBraid_hom A (k.T w)]
  exact h.push _ _

theorem perfect_sat (hs : s.Core A S) (hr : A.Rational S) : k.Perfect F w (A.sat S) := by
  rw [Perfect, ← rk_retina _ _ _ A, hk.retina_sat hw hF hs hr]
  exact rank_braid_sections hk hw hs hr

end Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
