module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Capture.Piece
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.EyeLaws.EyeOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs.ObsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic

/-!
# Horizontal core of observations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Capture

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H}
  {S : Arith}
  {P : PrimePlaces S} {r : ℝ} {a : Tape P r}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : a.Label G} {F : Filter (Profile G)}
  (c : Capture i t l F)

theorem capacity_sub [S.Coherent] (w) {Y} (M : Sb Y) :
    S.capacity w (c.φ.sub M).obj = R.capacity w M.obj := by
  let e := inFrame c.preserves (.refl _) M
  rw [← AF.atSub_refl,S.capacity_iso _ e,c.capacity]

include c
theorem multiplier : l.source.mult = 1 := c.mult

theorem duration {w} (hw : 0 < w) : len H (t.T hw) = w := by
  rw [← c.rankJ]
  refine (S.rk_iso (c.width hw)).trans ((c.optic.rank hw).trans ?_)
  rw [c.multiplier,one_mul]

variable [LengthComplete H]
    {w : ℝ} (hw : 0 < w) {X : H} (M : Sb (i X))

def still : Sb (t.T hw ⊗ₒ X) :=
  sSup {U | c.piece hw U ≤ c.aim w M}

variable [S.Coherent]

theorem le_still (U) :
    U ≤ c.still hw M ↔ c.piece hw U ≤ c.aim w M := by
  obtain ⟨W,h⟩ := c.largest_at (c.slit hw X) (c.aim w M)
    ((c.optic.law hw).neutral (c.uncharged X) _)
  exact ⟨fun hu => (h U).mp (hu.trans (sSup_le fun V hv => (h V).mpr hv)),
    fun hu => le_sSup (s := {U | c.piece hw U ≤ c.aim w M}) hu⟩

theorem obs (U) :
    U ≤ c.still hw M ↔ l.source.Obs F w (c.φ.sub M) (c.piece hw U) := by
  rw [le_still]
  exact ⟨fun h => ((c.optic.law hw).obs (c.uncharged X) _).shrink h
      (c.neutral_at _ U),(c.optic.law hw).le_eye⟩

theorem observed :
    l.source.Obs F w (c.φ.sub M) (c.piece hw (c.still hw M)) :=
  (c.obs ..).mp le_rfl

theorem bound :
    (len H).sb (c.still hw M) ≤ R.capacity w M.obj := by
  rw [← c.piece_rank hw]
  refine (S.rk_mono ((c.le_still hw M _).mp le_rfl)).trans
    (((c.optic.law hw).bound (c.uncharged X) _).trans ?_)
  rw [c.multiplier,one_mul,c.capacity_sub]
end Capture
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
