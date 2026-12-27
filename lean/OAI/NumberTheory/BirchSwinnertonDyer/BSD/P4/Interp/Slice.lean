module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Site

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Open
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Travel.SliceCurve

/-!
# The curve used to test division pullbacks

Here we do not slice by ample hypersurfaces. See `SliceCurve`. Work over any subfield
of ℂ. Take an affine open through 0 and y. All logarithms of y are attained
by lifting paths in this open, by avoiding a discrete set on a line in Lie.
Take finitely many such paths already seeing lattice generators. By `Journey`,
they are realized already on a curve with prescribed tangent as requested.
Thus this one curve already captures the full periods.

Over an algebraically closed field (here ℚbar), all the division pullbacks
are connected: we can reach any point through path lifting,
since the divided logarithm can attain any logarithm requested upstairs.
(This endpoint computation is used also for Galois compatibility over ℚ.)
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory
namespace BSD.P4.Interp

local notation "K" => DoubledBase

/-- A smooth curve through the origin with prescribed tangent and through any second point,
with all the division pullbacks connected. -/
theorem exists_slice (G : GS K) [G.IsSplitSemiAV] (y : G.pts K) (v : G.Lie) :
    ∃ W : Site, ∃ (f : W.U ⟶ G.space) (p : W.U.pts (DualNumber K)) (z : W.U.pts K),
      f.onPts _ p = v.val ∧ f.onPts _ z = y ∧
      ∀ n : ℕ+, ConnectedSpace (Sch.fiberProd f ((n:ℕ) • 𝟙 G).space).scheme.left := by
    obtain ⟨X,hX,f,a,b,p,-,ha,hb,-,hp,h⟩ := Travel.slice qbarComplex.toRingHom y v
    obtain ⟨B,i,hi⟩ := X.exists_compactification inferInstance inferInstance inferInstance
      (AlgebraicGeometry.GeometricallyConnected.connectedSpace_of_subsingleton X.scheme.hom)
    exact ⟨⟨B,X,i,hi⟩,f,p,b,hp,hb,fun n => Travel.connected f n ha h⟩

end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
