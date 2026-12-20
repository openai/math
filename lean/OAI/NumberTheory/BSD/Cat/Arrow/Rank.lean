module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Sub

/-!
# Arrow rank calculus for Stage

`Hom.rk` is a nonnegative real-valued rank on Stage arrows: the length of the range.
Distinguish `Hom.rank`, a theorem about length on mapping a cut.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open HeckeWeil.AR Function

variable {C : Stage} {W X Y Z : C.Obj}

namespace Hom

/-- Length of the range of an arrow. -/
def rk (f : X ⟶ₒ Y) : ℝ := len f.range

theorem rk_eq (f : X ⟶ₒ Y) : f.rk = len f.range := rfl

theorem rk_add_len_ker (f : X ⟶ₒ Y) : f.rk + len f.ker = X.vol := by
  simpa [rk_eq] using f.rank ⊤

theorem rk_eq_sub (f : X ⟶ₒ Y) : f.rk = X.vol - len f.ker :=
  eq_sub_iff_add_eq.mpr f.rk_add_len_ker

theorem len_ker_eq_sub (f : X ⟶ₒ Y) : len f.ker = X.vol - f.rk :=
  eq_sub_iff_add_eq.mpr ((add_comm ..).trans f.rk_add_len_ker)

theorem rk_nonneg (f : X ⟶ₒ Y) : 0 ≤ f.rk := Cut.len_nonneg _

theorem rk_le_src (f : X ⟶ₒ Y) : f.rk ≤ X.vol :=
  f.len_map_le ⊤

theorem rk_le_tgt (f : X ⟶ₒ Y) : f.rk ≤ Y.vol :=
  Cut.len_le_vol _

theorem len_map_le_rk (f : X ⟶ₒ Y) (U : X.Cut) : len (f.map U) ≤ f.rk :=
  len_mono (f.map_le_range U)

variable {f : X ⟶ₒ Y}

theorem rk_of_injective (h : Injective f) : f.rk = X.vol :=
  len_map_of_injective h ⊤

theorem rk_of_surjective (h : Surjective f) : f.rk = Y.vol := by
  rw [rk_eq, range_eq_top.mpr h, len_top]

theorem rk_eq_src [C.Strict] : f.rk = X.vol ↔ Injective f := by
  refine ⟨fun h => ker_eq_bot.mp (eq_of_len_eq bot_le ?_).symm, rk_of_injective⟩
  rw [len_ker_eq_sub, h, sub_self, Cut.len_bot]

theorem rk_eq_tgt [C.Strict] : f.rk = Y.vol ↔ Surjective f :=
  ⟨fun h => range_eq_top.mp (eq_of_len_eq le_top h), rk_of_surjective⟩

@[simp] theorem rk_zero : (0 : X ⟶ₒ Y).rk = 0 :=
  show len ((0 : X ⟶ₒ Y).map ⊤) = _ from by rw [zero_map, Cut.len_bot]

theorem rk_eq_zero [C.Strict] : f.rk = 0 ↔ f = 0 := by
  constructor
  · intro h
    have e : (⊥ : Y.Cut) = f.range := eq_of_len_eq bot_le ((Cut.len_bot).trans h.symm)
    exact Hom.ext fun x => Cut.mem_bot.mp (e.symm ▸ f.range_mem x)
  · rintro rfl; exact rk_zero

@[simp] theorem rk_id : X.id.rk = X.vol :=
  rk_of_injective injective_id

@[simp] theorem rk_one : (1 : X ⟶ₒ X).rk = X.vol :=
  rk_id

@[simp] theorem rk_neg (f : X ⟶ₒ Y) : (-f).rk = f.rk :=
  congrArg len (neg_map f ⊤)

theorem rk_comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    (g.comp f).rk = len (g.map f.range) :=
  congrArg len (comp_map g f ⊤)

theorem rk_comp_gap (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    (g.comp f).rk = gap f.range g.ker :=
  (g.rk_comp f).trans (g.len_map _)

theorem rk_comp_le_left (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    (g.comp f).rk ≤ g.rk :=
  (g.rk_comp f).trans_le (g.len_map_le_rk _)

theorem rk_comp_le_right (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    (g.comp f).rk ≤ f.rk :=
  (g.rk_comp f).trans_le (g.len_map_le _)

theorem rk_mul_le_left (g f : X ⟶ₒ X) : (g * f).rk ≤ g.rk :=
  g.rk_comp_le_left f

theorem rk_mul_le_right (g f : X ⟶ₒ X) : (g * f).rk ≤ f.rk :=
  g.rk_comp_le_right f

theorem rk_comp_of_surjective (g : Y ⟶ₒ Z) (h : Surjective f) :
    (g.comp f).rk = g.rk := by
  rw [rk_comp, range_eq_top.mpr h, map_top, rk_eq]

theorem rk_comp_of_injective {g : Y ⟶ₒ Z} (h : Injective g) (f : X ⟶ₒ Y) :
    (g.comp f).rk = f.rk :=
  (g.rk_comp f).trans (len_map_of_injective h _)

/-- Sylvester's rank inequality. -/
theorem le_rk_comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    g.rk + f.rk - Y.vol ≤ (g.comp f).rk := by
  rw [rk_comp_gap, gap, add_comm, add_sub_assoc,
    ← neg_sub Y.vol, ← sub_eq_add_neg, ← len_ker_eq_sub]
  exact sub_le_sub le_rfl (len_mono inf_le_right)

/-- Frobenius rank inequality. -/
theorem rk_frobenius (h : Y ⟶ₒ Z) (g : X ⟶ₒ Y) (f : W ⟶ₒ X) :
    (h.comp g).rk + (g.comp f).rk ≤ g.rk + (h.comp (g.comp f)).rk := by
  rw [rk_comp_gap, gap_eq, rk_comp_gap (f := g.comp f), gap_eq,
    rk_eq g, rk_eq (g.comp f), sub_add_eq_add_sub, ← add_sub_assoc]
  apply sub_le_sub le_rfl
  exact len_mono (inf_le_inf (show (g.comp f).range ≤ g.range from
      (g.comp_map f ⊤).trans_le (g.map_le_range _)) le_rfl)

theorem rk_add_le (f g : X ⟶ₒ Y) : (f + g).rk ≤ f.rk + g.rk := by
  refine (len_mono (show (f + g).range ≤ f.range ⊔ g.range from
    add_map_le le_sup_left le_sup_right)).trans ?_
  rw [rk_eq, rk_eq, ← len_val]
  exact le_add_of_nonneg_left (Cut.len_nonneg _)

theorem rk_sub_le (f g : X ⟶ₒ Y) : (f - g).rk ≤ f.rk + g.rk := by
  simpa [sub_eq_add_neg] using rk_add_le f (-g)

theorem rk_sum_le {ι : Type*} (s : Finset ι) (f : ι → X ⟶ₒ Y) :
    (∑ i ∈ s, f i).rk ≤ ∑ i ∈ s, (f i).rk := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rk_add_le ..).trans (add_le_add le_rfl ih)

@[simp] theorem rk_prodMap (f : W ⟶ₒ X) (g : Y ⟶ₒ Z) :
    (f.prodMap g).rk = f.rk + g.rk := by
  have e : (f.prodMap g).ker = f.ker.prod g.ker := by
    ext p
    rw [mem_ker, prodMap_apply, Cut.mem_prod, mem_ker, mem_ker]
    exact Prod.ext_iff
  rw [rk_eq_sub, rk_eq_sub f, rk_eq_sub g, e, vol_prod, Cut.len_prod, add_sub_add_comm]

theorem rk_prod_le (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) :
    (f.prod g).rk ≤ f.rk + g.rk :=
  ((f.prodMap g).rk_comp_le_left (X.id.prod X.id)).trans_eq (f.rk_prodMap g)

theorem rk_prod (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) :
    (f.prod g).rk = f.rk + len (g.map f.ker) := by
  have e : (f.prod g).ker = f.ker ⊓ g.ker := by
    ext
    exact Prod.ext_iff
  rw [rk_eq_sub, rk_eq_sub f, len_map, gap_eq, e, ← add_sub_assoc, sub_add_cancel]

end Hom

@[simp] theorem Iso.rk_hom (e : X ≅ₒ Y) : e.hom.rk = X.vol :=
  Hom.rk_of_injective e.injective

theorem Iso.rk_post (e : Y ≅ₒ Z) (f : X ⟶ₒ Y) : (e.hom.comp f).rk = f.rk :=
  Hom.rk_comp_of_injective e.injective _

theorem Iso.rk_pre (e : X ≅ₒ Y) (g : Y ⟶ₒ Z) : (g.comp e.hom).rk = g.rk :=
  Hom.rk_comp_of_surjective _ e.surjective

@[simp] theorem Cut.rk_incl (U : X.Cut) : U.incl.rk = len U := by
  rw [Hom.rk_eq, range_incl]

@[simp] theorem Cut.rk_proj (U : X.Cut) : U.proj.rk = X.vol - len U := by
  rw [Hom.rk_eq_sub, ker_proj]

theorem Hom.rk_comp_incl (f : X ⟶ₒ Y) (U : X.Cut) :
    (f.comp U.incl).rk = len (f.map U) := by
  rw [rk_comp, Cut.range_incl]

theorem Hom.rk_proj_comp (f : X ⟶ₒ Y) (V : Y.Cut) :
    (V.proj.comp f).rk = gap f.range V := by
  rw [rk_comp_gap, Cut.ker_proj]

theorem Hom.gap_map_eq_rk (f : X ⟶ₒ Y) (U : X.Cut) (V : Y.Cut) :
    gap (f.map U) V = (V.proj.comp (f.comp U.incl)).rk := by
  rw [← assoc, rk_comp_incl, comp_map, Cut.len_proj_map]

theorem Hom.rk_subMap (f : X ⟶ₒ Y) (U : X.Cut) (V : Y.Cut)
    (h : f.map U ≤ V) : (f.subMap U V h).rk = len (f.map U) :=
  (rk_comp_of_injective V.incl_injective (f.subMap U V h)).symm.trans (rk_comp_incl f U)

theorem Hom.rk_quotMap (f : X ⟶ₒ Y) (U : X.Cut) (V : Y.Cut)
    (h : f.map U ≤ V) : (f.quotMap U V h).rk = gap f.range V :=
  (rk_comp_of_surjective (f.quotMap U V h) U.proj_surjective).symm.trans (rk_proj_comp f V)

theorem Hom.rk_intervalMap (f : X ⟶ₒ Y) (D U : X.Cut) (E V : Y.Cut)
    (hd : f.map D ≤ E) (hu : f.map U ≤ V) :
    (f.intervalMap D U E V hd hu).rk = gap (f.map U) E := by
  rw [intervalMap, rk_subMap, ← comp_map]
  change len ((E.proj.comp f).map U) = _
  rw [comp_map, Cut.len_proj_map]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
