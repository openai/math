module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Arithmetic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.CalibrationSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HS
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Construct
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Assembler
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Compact
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.UnitSound
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Calibration
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Sha

/-!
# The arithmetic package

Pair a cup with a point on the dual abelian variety:
* the pairing measures a boundary map on compact cohomology, via the
  Poincaré extension;
* lift local conditions through this extension using height calibration;
* move the boundary through cup;
* thus evaluate the trace on a cup in the multiplicative group, of a
  class coming from local elements with valuations recovering the height.
-/

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
open La

attribute [local irreducible] Pocket.bank AbSh.coaugFrom Cx.Hom.H Frame.cup Cx.ShortExact.δ

public instance [HeightCalibration] [ShaOpen] [HS.{0}] [AGp.RigidTheory] [Flat.Theory] :
    Arithmetic where
  obtain_package {p} hp f {h} hh fg D hs hn ht := by
    have hg := (GM p).compact_good
    have hu := (units p).good_of_sound hg (units_sound p)
    have hd := D.good_of_sound f.A.compact_good hs
    obtain ⟨B, hB⟩ := exists_biext f.dual.left f.dual.right f.dual.bi
    obtain ⟨tr, cal, dual⟩ := Flat.Theory.dual p hg
    obtain ⟨high,d,sp,cmp⟩ := dual B (by rw [hB]; exact f.dual)
      (Module.Finite.equiv f.ratD.symm.toIntLinearEquiv)
    obtain ⟨sha⟩ := D.sha f
    refine D.assemble h hd high ht f.ratA f.ratD sha d sp ?_
    intro b y
    obtain ⟨E⟩ := Depot.skein_exists B.flip y
    obtain ⟨c⟩ := HeightCalibration.exists_calibration f h hh D hn hB E
    obtain ⟨x,hx⟩ := HeightCalibration.surjective E (D.low.inc b)
    obtain ⟨u,m,he⟩ := c.local_lifts x ((D.low.exact_inc _).mpr ⟨_,hx.symm⟩)
    rw [hx] at he
    refine ⟨_,he, fun n _ z hz => ?_⟩
    rw [cmp y E, ← map_neg]
    exact (congrArg tr (c.exact.cup_boundary hg hu hd b x u hx m n z hz)).trans (cal n u)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
