module

public import OAI.NumberTheory.BSD.Cat.Tensor
public import OAI.NumberTheory.BSD.Cat.Link

/-!
# Length scale of additive functors

For `F` an additive functor between stages,
`F.Scales c` means it multiplies volumes by `c`, and `F.Scaling`
(the class) means there is such a nonnegative multiplier.

If the functor is scaling and left (or right) exact, the multiplier
also controls the ranks of arrows. Consequently it is **exact**
if the target has strict length; and faithful if the source has
strict length and the multiplier is nonzero.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

namespace AddFun

variable {C D E : Stage} (F : AddFun C D)

structure Scales (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  vol_obj (X : C.Obj) : (F.obj X).vol = c * X.vol

class Scaling : Prop where
  exists_scales : ∃ c, F.Scales c

export Scaling (exists_scales)

variable {F} {G : AddFun D E} {X Y Z : C.Obj} {c d : ℝ}

theorem Scales.scaling (h : F.Scales c) : F.Scaling := ⟨⟨_, h⟩⟩

theorem scales_id (C : Stage) : (id C).Scales 1 :=
  ⟨zero_le_one, fun _ => (one_mul _).symm⟩

theorem Scales.comp (hg : G.Scales d) (hf : F.Scales c) :
    (G.comp F).Scales (d * c) := by
  refine ⟨mul_nonneg hg.nonneg hf.nonneg, fun X => ?_⟩
  exact (hg.vol_obj _).trans (by rw [hf.vol_obj, mul_assoc])

instance : (id C).Scaling := (scales_id C).scaling

instance [F.Scaling] [G.Scaling] : (G.comp F).Scaling := by
  obtain ⟨_,hf⟩ := F.exists_scales
  obtain ⟨_,hg⟩ := G.exists_scales
  exact (hg.comp hf).scaling

theorem Link.vol_of_scales {x : D.Obj} (l : F.Link X x) (h : F.Scales c) :
    x.vol = c * X.vol :=
  l.iso.vol_eq.symm.trans (h.vol_obj X)

theorem Scales.of_iso (h : F.Scales c) {H : AddFun C D} (e : F.NatIso H) :
    H.Scales c :=
  ⟨h.nonneg, fun X => (e.app X).vol_eq.symm.trans (h.vol_obj X)⟩

private theorem dim (f : X ⟶ₒ Y) : len f.range + len f.ker = X.vol := by
  simpa using f.rank ⊤

theorem Scales.rank_iff (h : F.Scales c) (f : X ⟶ₒ Y) :
    len (F.map f).range = c * len f.range ↔
      len (F.map f).ker = c * len f.ker := by
  have ha := dim (F.map f)
  rw [h.vol_obj, ← dim f, mul_add] at ha
  constructor <;> intro h <;> rw [h] at ha
  · exact add_left_cancel ha
  · exact add_right_cancel ha

theorem Scales.rank (h : F.Scales c) [F.RExact] (f : X ⟶ₒ Y) :
    len (F.map f).range = c * len f.range := by
  have he := map_rexact (F := F) f.rexact_range
  have hd := dim (F.map f.range.proj)
  rw [← he.exact.range, Hom.range_eq_top.mpr he.surjective] at hd
  change (F.obj _).vol + _ = _ at hd
  rw [h.vol_obj, h.vol_obj, Cut.vol_quot] at hd
  rw [mul_sub] at hd
  exact add_left_cancel (hd.trans (sub_add_cancel _ _).symm)

theorem Scales.rank_of_lexact (h : F.Scales c) [F.LExact] (f : X ⟶ₒ Y) :
    len (F.map f).range = c * len f.range := by
  have he := map_lexact (F := F) f.lexact_ker
  rw [h.rank_iff, ← he.exact.range]
  exact (Hom.len_map_of_injective he.injective ⊤).trans
    ((h.vol_obj _).trans (by rw [Cut.vol_sub]))

theorem Scales.len_cut (h : F.Scales c) [F.RExact] (U : X.Cut) :
    len (F.cut U) = c * len U := by
  simpa [cut] using h.rank U.incl

theorem Link.len_cut_of_scales {x : D.Obj} (l : F.Link X x) (h : F.Scales c) [F.RExact]
    (U : X.Cut) : len (l.cut U) = c * len U :=
  (Hom.len_map_of_injective l.iso.injective _).trans (h.len_cut _)

theorem Scales.exact_of_rank [D.Strict] (h : F.Scales c)
    (hr : ∀ {X Y : C.Obj} (f : X ⟶ₒ Y), len (F.map f).range = c * len f.range) :
    F.Exact := by
  have hk {X Y : C.Obj} (f : X ⟶ₒ Y) := (h.rank_iff f).mp (hr f)
  have ex {X Y Z} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (he : f.Exact g) : (F.map f).Exact (F.map g) := by
    apply eq_of_len_eq
    · rw [Hom.range_le_ker, ← F.map_comp, he.comp_zero, F.map_zero]
    · rw [hr, hk, he.range]
  refine { map_lexact := ?_, map_rexact := ?_ }
  · rintro X Y Z f g ⟨hf, he⟩
    refine ⟨Hom.ker_eq_bot.mp (eq_of_len_eq bot_le ?_).symm, ex he⟩
    rw [hk, Hom.ker_eq_bot.mpr hf, Cut.len_bot, Cut.len_bot, mul_zero]
  · rintro X Y Z f g ⟨he, hg⟩
    refine ⟨ex he, Hom.range_eq_top.mp (eq_of_len_eq le_top ?_)⟩
    rw [hr, Hom.range_eq_top.mpr hg]
    exact (h.vol_obj _).symm

theorem exact_of_scaling (F : AddFun C D) [D.Strict] [F.Scaling] [F.RExact] :
    F.Exact := by
  obtain ⟨_, h⟩ := F.exists_scales
  exact h.exact_of_rank h.rank

theorem exact_of_scaling_left (F : AddFun C D) [D.Strict] [F.Scaling] [F.LExact] :
    F.Exact := by
  obtain ⟨_, h⟩ := F.exists_scales
  exact h.exact_of_rank h.rank_of_lexact

private theorem faithful_aux [C.Strict]
    (hr : ∀ {X Y : C.Obj} (f : X ⟶ₒ Y), len (F.map f).range = c * len f.range)
    (hc : c ≠ 0) : F.Faithful := by
  refine ⟨fun {X Y} => ?_⟩
  change Function.Injective (F.mapAdd X Y)
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  change F.map f = 0 at hf
  apply (Hom.range_bot_iff _).mp
  refine (eq_of_len_eq bot_le ?_).symm
  rw [Cut.len_bot]
  have := hr f
  rw [hf, Hom.range_zero, Cut.len_bot] at this
  exact ((mul_eq_zero.mp this.symm).resolve_left hc).symm

theorem Scales.faithful [C.Strict] (h : F.Scales c) [F.RExact] (hc : c ≠ 0) :
    F.Faithful := faithful_aux h.rank hc

theorem Scales.faithful_of_lexact [C.Strict] (h : F.Scales c) [F.LExact] (hc : c ≠ 0) :
    F.Faithful := faithful_aux h.rank_of_lexact hc

section
variable (F) [F.Vol]

theorem scales_one : F.Scales 1 :=
  ⟨zero_le_one, fun X => (F.vol_obj X).trans (one_mul _).symm⟩

instance (priority := low) scaling_of_vol : F.Scaling := F.scales_one.scaling

theorem faithful_of_vol [C.Strict] [F.RExact] : F.Faithful :=
  F.scales_one.faithful one_ne_zero

theorem faithful_of_vol_left [C.Strict] [F.LExact] : F.Faithful :=
  F.scales_one.faithful_of_lexact one_ne_zero

end

end AddFun

variable {C : Stage} [C.Tensor] [C.TensorVol]

theorem Obj.scales_tensLeft (X : C.Obj) : X.tensLeft.Scales X.vol :=
  ⟨X.vol_nonneg, fun _ => TensorVol.vol_tens ..⟩

theorem Obj.scales_tensRight (X : C.Obj) : X.tensRight.Scales X.vol :=
  ⟨X.vol_nonneg, fun Y => (TensorVol.vol_tens Y X).trans (mul_comm ..)⟩

instance (X : C.Obj) : X.tensLeft.Scaling := X.scales_tensLeft.scaling
instance (X : C.Obj) : X.tensRight.Scaling := X.scales_tensRight.scaling

variable (C)

theorem tensorFlat_of_vol [C.Strict] : C.TensorFlat :=
  ⟨fun X => X.tensLeft.exact_of_scaling⟩

end OAI.NumberTheory.ShaFiniteness.Stage
