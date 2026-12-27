module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.FiniteRank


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

variable {X Y : Ban 𝕜 P}

theorem Finite.rank_ne_top (hX : X.Finite) : X.rank ≠ ⊤ := by
  exact Impl.finite_rank_ne_top hX

open Real in
theorem isLC_of_rank_ne_top (hX : X.rank ≠ ⊤) : X.gauge.IsLC := by
  intro s hs ε hε
  have h₁ : Tendsto (fun t => 1 + t/s) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hs)
  have h₂ : Tendsto (fun t => log (1 + t/s) / t) atTop (𝓝 0) := by
    refine (((tendsto_pow_log_div_mul_add_atTop s (-s) 1 hs.ne').comp h₁).congr
      (fun t => ?_))
    rw [Function.comp_apply, pow_one, mul_add, mul_one, mul_div_cancel₀ _ hs.ne']
    simp
  have h₃ := h₂.const_mul X.rank.toReal
  rw [mul_zero] at h₃
  filter_upwards [eventually_gt_atTop 0, h₃.eventually (gt_mem_nhds hε)] with t ht h
  have e := (div_lt_iff₀ ht).mp ((mul_div_assoc ..).trans_lt h)
  refine (h_ball_upper X ht hs).trans ?_
  simpa [ENNReal.ofReal_mul, hX] using ENNReal.ofReal_le_ofReal e.le

theorem Finite.isLC (hX : X.Finite) : X.gauge.IsLC :=
  isLC_of_rank_ne_top hX.rank_ne_top

theorem finite_iff_isLC : X.Finite ↔ X.gauge.IsLC :=
  ⟨fun h => h.isLC, fun h => finite_iff_lc.mpr h.lc⟩

theorem finite_iff : X.Finite ↔ X.rank ≠ ⊤ :=
  ⟨fun h => h.rank_ne_top, fun h => finite_iff_isLC.mpr (isLC_of_rank_ne_top h)⟩

theorem finite_iff_of_iso (e : X ≅ Y) : X.Finite ↔ Y.Finite := by
  rw [finite_iff, finite_iff, rank_iso e]

theorem Finite.iso (hX : X.Finite) (e : X ≅ Y) : Y.Finite := (finite_iff_of_iso e).mp hX

theorem finite_of_rank_le (hY : Y.Finite) (h : X.rank ≤ Y.rank) : X.Finite :=
  finite_iff.mpr (ne_top_of_le_ne_top hY.rank_ne_top h)

theorem finite_of_isZero (h : IsZero X) : X.Finite := by
  rw [finite_iff, rank_zero_iff.mpr h]
  exact ENNReal.zero_ne_top

/-- Applies even outside the finite case, with `⊤` giving zero. -/
theorem toReal_rank (X : Ban 𝕜 P) : X.rank.toReal = X.dim := by
  unfold Ban.dim Vol.dim
  split
  next h => exact congrArg _ (rank_iso
    (X := X.real) (Y := h.ban) (isoOf (Iso.refl X.obj)))
  next h =>
    have e : X.rank = ⊤ := not_not.mp (mt finite_iff.mpr h)
    rw [e, ENNReal.toReal_top]

theorem dim_of_isZero (h : IsZero X) : X.dim = 0 := by
  rw [← toReal_rank, rank_zero_iff.mpr h, ENNReal.toReal_zero]

theorem Finite.ofReal_dim (hX : X.Finite) : ENNReal.ofReal X.dim = X.rank := by
  rw [← toReal_rank, ENNReal.ofReal_toReal hX.rank_ne_top]

theorem dim_iso (e : X ≅ Y) : X.dim = Y.dim := by rw [← toReal_rank, ← toReal_rank, rank_iso e]

theorem Finite.dim_eq_zero_iff (hX : X.Finite) : X.dim = 0 ↔ IsZero X :=
  ⟨fun h => rank_zero_iff.mp (by rw [← hX.ofReal_dim, h, ENNReal.ofReal_zero]),
    dim_of_isZero⟩

theorem finite_of_range_eq_top (hX : X.Finite) (f : X ⟶ Y) (hf : range f = ⊤) : Y.Finite :=
  finite_of_rank_le hX (by simpa [rk, hf] using rk_le_source f)

namespace Space

theorem finite_iff (S : X.Space) : S.Finite ↔ S.rank ≠ ⊤ := Ban.finite_iff

theorem finite (S : X.Space) (hX : X.Finite) : S.Finite :=
  finite_of_rank_le hX S.rank_le

theorem finite_mono {S T : X.Space} (h : S ≤ T) (hT : T.Finite) : S.Finite :=
  finite_of_rank_le hT (rank_mono h)

@[simp] theorem finite_bot : (⊥ : X.Space).Finite := by
  rw [finite_iff, rank_bot]; exact ENNReal.zero_ne_top

@[simp] theorem finite_top : (⊤ : X.Space).Finite ↔ X.Finite := by
  rw [finite_iff, rank_top, Ban.finite_iff]

theorem finite_push {S : X.Space} (hS : S.Finite) (f : X ⟶ Y) : (S.push f).Finite :=
  finite_of_rank_le hS (rank_push_le ..)

theorem toReal_rank (S : X.Space) : S.rank.toReal = S.dim := Ban.toReal_rank _

theorem dim_mono_of_finite {S T : X.Space} (h : S ≤ T) (hT : T.Finite) : S.dim ≤ T.dim := by
  rw [← toReal_rank, ← toReal_rank]
  exact ENNReal.toReal_mono hT.rank_ne_top (rank_mono h)

theorem dim_mono (hX : X.Finite) : Monotone (Space.dim (X := X)) :=
  fun _ T h => dim_mono_of_finite h (T.finite hX)

@[simp] theorem dim_top : (⊤ : X.Space).dim = X.dim := by
  rw [← toReal_rank, rank_top, Ban.toReal_rank]

@[simp] theorem dim_bot : (⊥ : X.Space).dim = 0 := by
  rw [← toReal_rank, rank_bot, ENNReal.toReal_zero]

theorem dim_le (S : X.Space) (hX : X.Finite) : S.dim ≤ X.dim := by
  simpa using dim_mono hX (show S ≤ ⊤ from le_top)

end Space

theorem finite_range (hX : X.Finite) (f : X ⟶ Y) : (range f).Finite :=
  finite_of_rank_le hX (rk_le_source f)

theorem rk_ne_top (hX : X.Finite) (f : X ⟶ Y) : rk f ≠ ⊤ :=
  (finite_range hX f).rank_ne_top

theorem rk_ne_top' (hY : Y.Finite) (f : X ⟶ Y) : rk f ≠ ⊤ :=
  ((range f).finite hY).rank_ne_top

theorem toReal_rk (f : X ⟶ Y) : (rk f).toReal = (range f).dim := (range f).toReal_rank

/-- Finite rank implies finite cost at every threshold. -/
theorem ocost_ne_top_of_rk_ne_top {f : X ⟶ Y} (hf : rk f ≠ ⊤) (t : ℝ) :
    ocost f t ≠ ⊤ := by
  obtain ⟨s, hs⟩ := ((ocost_tendsto f).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  apply ne_top_of_le_ne_top _ (ocost_shrink f t (s-t))
  rw [add_sub_cancel t s, ENNReal.add_ne_top]
  exact ⟨hs.ne, ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top⟩

theorem ocost_ne_top (hX : X.Finite) (f : X ⟶ Y) (t : ℝ) : ocost f t ≠ ⊤ :=
  ocost_ne_top_of_rk_ne_top (rk_ne_top hX f) _

theorem ocost_ne_top' (hY : Y.Finite) (f : X ⟶ Y) (t : ℝ) : ocost f t ≠ ⊤ :=
  ocost_ne_top_of_rk_ne_top (rk_ne_top' hY f) _

theorem ocost_limit_toReal {f : X ⟶ Y} (hf : rk f ≠ ⊤) :
    Tendsto (fun t => (ocost f (-t)).toReal / t) atTop (𝓝 (rk f).toReal) := by
  refine (((ENNReal.tendsto_toReal hf).comp (ocost_limit f))).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_ofReal ht]

theorem finite_of_shrink {s t : ℝ} (hs : 0 < s) (ht : s < t)
    (h : Probe.h (X.ball t) (X.ball s) ≠ ⊤) : X.Finite := by
  rw [finite_iff]
  intro hx
  have p := Real.log_pos ((one_lt_div hs).mpr ht)
  have g := h_ball_lower X (hs.trans ht) hs
  rw [hx, ENNReal.top_mul (by positivity)] at g
  exact h (top_unique g)

end Ban

omit [P.Saturated] in
theorem dim_nonneg (X : P.RAb) : 0 ≤ dim X := by unfold dim; split <;> positivity

namespace Banach

variable {X : P.RAb} (B : Banach 𝕜 X)

theorem finiteBan_iff : FiniteBan X ↔ B.rank ≠ ⊤ :=
  Ban.finite_iff (X := ⟨_, B⟩)

theorem lc_iff : LC X ↔ B.rank ≠ ⊤ :=
  (Ban.finite_iff_lc (X := ⟨_, B⟩)).symm.trans B.finiteBan_iff

theorem isLC_iff : B.IsLC ↔ LC X :=
  (Ban.finite_iff_isLC (X := ⟨_, B⟩)).symm.trans Ban.finite_iff_lc

theorem isLC (hX : LC X) : B.IsLC := B.isLC_iff.mpr hX

theorem rank_ne_top (hX : FiniteBan X) : B.rank ≠ ⊤ := B.finiteBan_iff.mp hX

theorem rank_iso {Y : P.RAb} {𝕜' : Type} [RCLike 𝕜'] (C : Banach 𝕜' Y) (e : X ≅ Y) :
    B.rank = C.rank :=
  Ban.rank_iso_hom (X := ⟨_, B.real⟩) (Y := ⟨_, C.real⟩) e

theorem toReal_rank : B.rank.toReal = dim X := Ban.toReal_rank ⟨_, B⟩

theorem rank_eq (hX : FiniteBan X) : B.rank = ENNReal.ofReal (dim X) := by
  rw [← B.toReal_rank, ENNReal.ofReal_toReal (B.rank_ne_top hX)]

theorem rank_zero_iff : B.rank = 0 ↔ IsZero X :=
  (Ban.rank_zero_iff (X := ⟨_, B⟩)).trans (Ban.isZero_iff _)

end Banach

namespace FiniteBan

variable {X Y : P.RAb}

theorem dim_iso (hX : FiniteBan X) (hY : FiniteBan Y) (e : X ≅ Y) : dim X = dim Y := by
  rw [← hX.banach.toReal_rank, ← hY.banach.toReal_rank, hX.banach.rank_iso hY.banach e]

theorem dim_eq_zero_iff (hX : FiniteBan X) : dim X = 0 ↔ IsZero X :=
  hX.finite_ban.dim_eq_zero_iff.trans (Ban.isZero_iff _)

end FiniteBan
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
