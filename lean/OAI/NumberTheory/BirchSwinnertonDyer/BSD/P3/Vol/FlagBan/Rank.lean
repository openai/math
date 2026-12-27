module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank

/-!
# Ranks of restrictions and minors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol.FlagBan

open Probe Probe.RAb

variable {𝕜 : Type} [RCLike 𝕜] {P : Probe} [P.Saturated]
  {X Y Z : FlagBan 𝕜 P}

open Ban

theorem rk_restr_le (f : X ⟶ Y) : rk f.restr ≤ rk f.hom :=
  rk_le_of_ocost_le (ocost_restr_le f)

theorem rk_minor_le (f : X ⟶ Y) : rk f.minor ≤ rk f.hom := by
  have : rk (X.π ≫ f.minor) = rk f.minor := by
    rw [rk, range_comp, range_eq_top_of_epi X.π, Space.push_top, rk]
  rw [← this, ← f.sqπ]
  exact (rk_comp_le_left ..).trans (rk_restr_le f)

theorem A_rank_le (X : FlagBan 𝕜 P) : X.A.rank ≤ X.obj.rank := by
  simpa using rk_restr_le (𝟙 X)

theorem Y_rank_le (X : FlagBan 𝕜 P) : X.Y.rank ≤ X.obj.rank := by
  simpa using rk_minor_le (𝟙 X)

theorem Y_finite (h : X.obj.Finite) : X.Y.Finite :=
  finite_iff.mpr (ne_top_of_le_ne_top (finite_iff.mp h) X.Y_rank_le)

theorem Y_dim_le (h : X.obj.Finite) : X.Y.dim ≤ X.obj.dim := by
  simpa [toReal_rank] using ENNReal.toReal_mono (finite_iff.mp h) X.Y_rank_le

end BSD.P3.Vol.FlagBan

end OAI.NumberTheory.BirchSwinnertonDyer
