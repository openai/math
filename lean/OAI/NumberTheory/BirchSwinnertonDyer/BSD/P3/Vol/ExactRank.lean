module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.ExactRank


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable [P.Saturated]

namespace Ban

variable {X Y Z : Ban 𝕜 P}

theorem rank_ses' {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj} (h : IsSES f g) :
    Y.rank = X.rank + Z.rank := by
  exact Impl.rank_ses' h

theorem rank_nullity (hX : X.Finite) (f : X ⟶ Y) :
    X.rank = (ker f).rank + rk f := by
  exact Impl.rank_nullity hX f

theorem finite_image (hX : X.Finite) (f : X ⟶ Y) :
    FiniteBan (image f.hom) := by
  exact Impl.finite_image hX f

theorem rk_toReal_eq_dim_image (hX : X.Finite) (f : X ⟶ Y) :
    (rk f).toReal = Vol.dim (image f.hom) := by
  exact Impl.rk_toReal_eq_dim_image hX f

theorem finite_ses' {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj} (h : IsSES f g) :
    Y.Finite ↔ X.Finite ∧ Z.Finite := by
  rw [finite_iff, rank_ses' h, ENNReal.add_ne_top, finite_iff, finite_iff]

theorem dim_ses' {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj}
    (hY : Y.Finite) (h : IsSES f g) : Y.dim = X.dim + Z.dim := by
  obtain ⟨hX, hZ⟩ := (finite_ses' h).mp hY
  rw [← toReal_rank, rank_ses' h, ENNReal.toReal_add hX.rank_ne_top hZ.rank_ne_top,
      toReal_rank, toReal_rank]

theorem rank_ses {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f.hom g.hom) :
    Y.rank = X.rank + Z.rank := rank_ses' h

theorem finite_ses {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f.hom g.hom) :
    Y.Finite ↔ X.Finite ∧ Z.Finite := finite_ses' h

theorem dim_ses {f : X ⟶ Y} {g : Y ⟶ Z}
    (hY : Y.Finite) (h : IsSES f.hom g.hom) : Y.dim = X.dim + Z.dim :=
  dim_ses' hY h

theorem dim_nullity (hX : X.Finite) (f : X ⟶ Y) :
    X.dim = (ker f).dim + (range f).dim := by
  rw [← toReal_rank, rank_nullity hX f,
      ENNReal.toReal_add ((ker f).finite hX).rank_ne_top (rk_ne_top hX f), toReal_rk]
  exact congrArg (· + _) ((ker f).toReal_rank)

theorem rk_mono (hX : X.Finite) (f : X ⟶ Y) [Mono f] : rk f = X.rank := by
  conv_rhs => rw [rank_nullity hX f, ker_eq_bot_of_mono f, Space.rank_bot, zero_add]

theorem rk_eq_iff_mono (hX : X.Finite) (f : X ⟶ Y) : rk f = X.rank ↔ Mono f := by
  refine ⟨fun e => ker_eq_bot_iff.mp (((ker f).rank_zero_iff).mp ?_), fun _ => rk_mono hX f⟩
  apply (ENNReal.add_left_inj (rk_ne_top hX f)).mp
  rw [← rank_nullity hX f, zero_add, e]

theorem rank_le_of_mono (hX : X.Finite) (f : X ⟶ Y) [Mono f] : X.rank ≤ Y.rank := by
  rw [← rk_mono hX f]; exact rk_le _

theorem Space.rank_inf_ker_add_rank_push (S : X.Space) (hS : S.Finite) (f : X ⟶ Y) :
    (S ⊓ ker f).rank + (S.push f).rank = S.rank := by
  rw [← S.push_pull_ι, S.rank_push_ι, ← ker_comp, ← S.range_ι_comp, ← rk]
  exact (rank_nullity hS _).symm

theorem rk_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : rk f ≠ ⊤) :
    rk f = (range f ⊓ ker g).rank + rk (f ≫ g) := by
  rw [rk, rk, range_comp]
  exact ((range f).rank_inf_ker_add_rank_push ((range f).finite_iff.mpr hf) g).symm

theorem rk_comp_mono (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] (hf : rk f ≠ ⊤) :
    rk (f ≫ g) = rk f := by simpa [ker_eq_bot_of_mono g] using (rk_comp f g hf).symm

theorem rk_add_le_rank (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0) :
    rk f + rk g ≤ Y.rank := by
  by_cases hY : Y.Finite
  · rw [rank_nullity hY g]
    exact add_le_add (Space.rank_mono (range_le_ker_iff.mpr h)) le_rfl
  rw [finite_iff, not_ne_iff] at hY
  rw [hY]; exact le_top

theorem rk_add_eq_rank (hY : Y.Finite) (f : X ⟶ Y) (g : Y ⟶ Z) (h : range f = ker g) :
    rk f + rk g = Y.rank := by
  rw [rk, h, ← rank_nullity hY]

theorem rk_add_le_rank_add_rk (f : X ⟶ Y) (g : Y ⟶ Z) :
    rk f + rk g ≤ Y.rank + rk (f ≫ g) := by
  by_cases hY : Y.Finite
  · rw [rank_nullity hY g, rk_comp f g (rk_ne_top' hY f), add_right_comm]
    exact add_le_add (add_le_add (Space.rank_mono inf_le_right) le_rfl) le_rfl
  rw [finite_iff, not_ne_iff] at hY
  rw [hY]; simp

end Ban

theorem FiniteBan.dim_ses {X Y Z : P.RAb} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hX : FiniteBan X) (hY : FiniteBan Y) (hZ : FiniteBan Z)
    (h : IsSES f g) : dim Y = dim X + dim Z :=
  Ban.dim_ses' (X := hX.ban) (Z := hZ.ban) hY.finite_ban h

theorem FiniteBan.finite_image {X Y : P.RAb} (hX : FiniteBan X) (hY : FiniteBan Y) (f : X ⟶ Y) :
    FiniteBan (image f) := Ban.finite_image hX.finite_ban (Y := hY.ban) (Ban.homOf f)

theorem FiniteBan.dim_le_of_mono {X Y : P.RAb} (hX : FiniteBan X) (hY : FiniteBan Y)
    (f : X ⟶ Y) [Mono f] : dim X ≤ dim Y := by
  let g : hX.ban ⟶ hY.ban := Ban.homOf f
  have : Mono g := (Ban.mono_hom_iff _).mp (show Mono f by infer_instance)
  rw [← ENNReal.ofReal_le_ofReal_iff (dim_nonneg _)]
  exact ((hX.finite_ban.ofReal_dim).trans_le (Ban.rank_le_of_mono hX.finite_ban g)).trans
    (hY.finite_ban.ofReal_dim).ge

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
