module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GaloisDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Free

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonGraph.GraphCover.Curve

/-!
# Complex affine curves and paths
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

open scoped Analytic

/-- Fundamental group of an affine curve is free of finite rank. -/
theorem complex_exists_loop_iso (X : Sch ℂ) [X.IsAffineCurve] (a : X.pts ℂ) :
    ∃ n : ℕ, Nonempty (FreeGroup (Fin n) ≃* Loop a) := by
  exact BSD.CommonGraph.GraphCover.loop_free X a

variable {K : Type} [Field K] (X : Sch K) [X.IsAffineCurve] (e : K →+* ℂ)

theorem curve_pathConnected : PathConnectedSpace (X.pt e) := by
  exact curve_pathConnected_impl X e

theorem curve_exists_loop_iso (a : X.pt e) :
    ∃ n : ℕ, Nonempty (FreeGroup (Fin n) ≃* Loop a) :=
  complex_exists_loop_iso (X.bc e) a


instance (a : X.pt e) : Group.FG (Loop a) := by
  obtain ⟨n,⟨h⟩⟩ := curve_exists_loop_iso X e a
  exact Group.fg_iff.mpr ⟨_, freeGen h, Set.finite_range _⟩

instance (R : Type*) [CommRing R] (d : ℕ) (a b : X.pt e) :
    Module.Free R (P R d a b) := by
  obtain ⟨_,⟨h⟩⟩ := curve_exists_loop_iso X e a
  exact isFree R d b h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
