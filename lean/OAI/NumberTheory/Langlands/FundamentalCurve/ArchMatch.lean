module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.LevelPlace
public import OAI.NumberTheory.Langlands.Base.Sector

/-! # Compatibility with original archimedean data -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

/-- A metric version of tight calibration: a gauge approximating a place
cut directly in degree distance (measured via the common quotient). -/
def Gauge.Approx {R S : Arith} (g : Gauge R)
    (i : TMap R S) (v : S.Place) (d ε : ℝ) : Prop :=
  let X := i.c g.U.quot
  S.deg X + v.weight * d * g.B.rank - 2 * S.deg (v.reduce 0 d X) ≤ ε * g.B.rank

namespace Tower

open Level

/-- Input from the archimedean matrices. Only needed at the Artin level. -/
def ArchGraph {B : Base} [B.Valid] (T : Tower B) : Prop :=
  ∀ (F : GField),
  let L := artin T F
  let i := (L.horiz false).realize.toTMap
  ∀ (v : NumberField.InfinitePlace F) (z : L.Z) {d ε}, 0 < d → 0 < ε →
    ∃ g : Gauge L.H, g.Approx i (B.place F v) d ε ∧
      g.Approx ((L.D.translate false z).toTMap.seq i)
        (B.place F ((L.toArtin le_rfl z.2)⁻¹ • (v : Place F))) (z.scale*d) ε

/-- Output: identification as actual places, and every-sector matching. -/
structure ArchMatch [HaveSpectrum] [HaveStabCompat]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid] : Prop where
  equal (p) : B.compact p = B.rat (Place.ratEquiv.symm p)
  picks {L : T.Level} {F : GField} (h : artin T F ≤ L) (p) (e : (B.compact p).Eval) :
    e.Picks (B.place F ((L.compactPt p e).sector h))

end Tower

class HaveArchMatch : Prop extends HaveSpectrum, HaveStabCompat where
  archMatch {B : Base} [B.Valid] (T : Tower B) [T.Valid] (h : T.ArchGraph) : T.ArchMatch

end OAI.NumberTheory.Langlands.FundamentalCurve
