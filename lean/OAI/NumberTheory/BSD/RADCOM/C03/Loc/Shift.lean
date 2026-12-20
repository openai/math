module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Additive group action of shifts

The functor `v.shiftMap t` with definitional action `shift`, `shiftArr`,
`shiftCut`. Comparison to generic fibers, strictness and step arrows are
developed separately.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob

variable {W : Coh} (v : W.Place) (s t : ℝ)
variable {A B : W.C.Ob} {f g : W.C.Arr} {U V : W.C.Cut}

@[simp] theorem shift_one : v.shift t 1 = v.line t := mul_one _

@[simp] theorem shift_line : v.shift s (v.line t) = v.line (s+t) :=
  (v.add ..).symm

@[simp] theorem bundle_line : W.Bundle (v.line t) := (v.isLine _).bundle

@[simp] theorem eta_line : W.η.ob (v.line t) = 1 := (v.isLine _).eta

/-! ## Action laws -/

@[simp, wt] theorem shift_zero (A) : v.shift 0 A = A := by
  rw [shift, v.zero, one_mul]

theorem shift_add (A) :
    v.shift (s+t) A = v.shift s (v.shift t A) := by
  rw [shift, v.add, mul_assoc]; rfl

@[simp, wt] theorem shift_neg_shift (A) :
    v.shift (-t) (v.shift t A) = A := by
  rw [← shift_add, neg_add_cancel, shift_zero]

@[simp, wt] theorem shift_shift_neg (A) :
    v.shift t (v.shift (-t) A) = A := by
  rw [← shift_add, add_neg_cancel, shift_zero]

theorem shift_injective : Function.Injective (v.shift t) :=
  Function.LeftInverse.injective (v.shift_neg_shift t)

@[simp] theorem shift_inj : v.shift t A = v.shift t B ↔ A = B :=
  (v.shift_injective _).eq_iff

theorem shift_mul (A B : W.C.Ob) :
    v.shift t (A * B) = v.shift t A * B :=
  (mul_assoc ..).symm

@[simp, wt] theorem shiftArr_zero (f) : v.shiftArr 0 f = f := by
  rw [shiftArr, v.zero, id_one, one_mul]

theorem shiftArr_add (f) :
    v.shiftArr (s+t) f = v.shiftArr s (v.shiftArr t f) := by
  rw [shiftArr, v.add, id_mul, mul_assoc]; rfl

@[simp, wt] theorem shiftArr_neg_shift (f) :
    v.shiftArr (-t) (v.shiftArr t f) = f := by
  rw [← shiftArr_add, neg_add_cancel, shiftArr_zero]

@[simp, wt] theorem shiftArr_shift_neg (f) :
    v.shiftArr t (v.shiftArr (-t) f) = f := by
  rw [← shiftArr_add, add_neg_cancel, shiftArr_zero]

theorem shiftArr_injective : Function.Injective (v.shiftArr t) :=
  Function.LeftInverse.injective (v.shiftArr_neg_shift t)

@[simp] theorem shiftArr_inj : v.shiftArr t f = v.shiftArr t g ↔ f = g :=
  (v.shiftArr_injective _).eq_iff

theorem shiftArr_mul (f g : W.C.Arr) :
    v.shiftArr t (f * g) = v.shiftArr t f * g :=
  (mul_assoc ..).symm

@[simp, wt] theorem shiftCut_zero (U) : v.shiftCut 0 U = U := by
  rw [shiftCut, v.zero, full_one, one_mul]

theorem shiftCut_add (U) :
    v.shiftCut (s+t) U = v.shiftCut s (v.shiftCut t U) := by
  rw [shiftCut, v.add, full_mul, mul_assoc]; rfl

@[simp, wt] theorem shiftCut_neg_shift (U) :
    v.shiftCut (-t) (v.shiftCut t U) = U := by
  rw [← shiftCut_add, neg_add_cancel, shiftCut_zero]

@[simp, wt] theorem shiftCut_shift_neg (U) :
    v.shiftCut t (v.shiftCut (-t) U) = U := by
  rw [← shiftCut_add, add_neg_cancel, shiftCut_zero]

theorem shiftCut_injective : Function.Injective (v.shiftCut t) :=
  Function.LeftInverse.injective (v.shiftCut_neg_shift t)

@[simp] theorem shiftCut_inj : v.shiftCut t U = v.shiftCut t V ↔ U = V :=
  (v.shiftCut_injective _).eq_iff

theorem shiftCut_mul (U V : W.C.Cut) :
    v.shiftCut t (U * V) = v.shiftCut t U * V :=
  (mul_assoc ..).symm

/-! ## Typing -/

@[simp, wt] theorem src_shiftArr (f) : (v.shiftArr t f).src = v.shift t f.src :=
  src_mul ..

@[simp, wt] theorem tgt_shiftArr (f) : (v.shiftArr t f).tgt = v.shift t f.tgt :=
  tgt_mul ..

theorem shiftArr_on (hf : f :ₒ A ⟶ B) :
    v.shiftArr t f :ₒ v.shift t A ⟶ v.shift t B := by wt

theorem shiftCut_full (A : W.C.Ob) :
    v.shiftCut t A.full = (v.shift t A).full :=
  (full_mul ..).symm

@[wt] theorem shiftCut_le_full (h : U ≤ A.full) :
    v.shiftCut t U ≤ (v.shift t A).full :=
  Cut.mul_le_full le_rfl h

@[simp] theorem bundle_shift :
    W.Bundle (v.shift t A) ↔ W.Bundle A := by
  refine ⟨fun h => ?_, fun h => (v.bundle_line t).mul h⟩
  rw [← v.shift_neg_shift t A]
  exact (v.bundle_line _).mul h

@[simp, wt] theorem shift_zero_ob [W.Strict] : v.shift t 0 = 0 :=
  mul_zero _

/-! ## Arrows and cuts -/

@[simp] theorem shiftArr_id (A : W.C.Ob) :
    v.shiftArr t A.id = (v.shift t A).id :=
  (id_mul ..).symm

@[simp] theorem shiftArr_zero_arr (A B : W.C.Ob) :
    v.shiftArr t (A.zero B) = (v.shift t A).zero (v.shift t B) :=
  mul_zero_arr ..

theorem shiftArr_add_arr (e : f.Par g) :
    v.shiftArr t (f + g) = v.shiftArr t f + v.shiftArr t g :=
  mul_add_arr _ e

@[simp] theorem shiftArr_neg (f) :
    v.shiftArr t (-f) = -v.shiftArr t f :=
  mul_neg_arr ..

theorem shiftArr_comp (e : f.tgt = g.src) :
    v.shiftArr t (g ⊚ f) = v.shiftArr t g ⊚ v.shiftArr t f :=
  id_mul_comp _ e

theorem shiftCut_mono : Monotone (v.shiftCut t) :=
  fun _ _ h => mul_le_mul_right h _

@[simp] theorem shiftCut_le_shiftCut :
    v.shiftCut t U ≤ v.shiftCut t V ↔ U ≤ V := by
  refine ⟨fun h => ?_, fun h => v.shiftCut_mono _ h⟩
  simpa only [shiftCut_neg_shift] using v.shiftCut_mono (-t) h

@[simp] theorem shiftCut_bot : v.shiftCut t ⊥ = ⊥ :=
  Cut.mul_bot_cut _

theorem shiftCut_sup (U V : W.C.Cut) :
    v.shiftCut t (U ⊔ V) = v.shiftCut t U ⊔ v.shiftCut t V :=
  Cut.mul_sup_cut ..

theorem shiftCut_inf (U V : W.C.Cut) :
    v.shiftCut t (U ⊓ V) = v.shiftCut t U ⊓ v.shiftCut t V := by
  apply le_antisymm
  · rw [le_inf_iff, shiftCut_le_shiftCut, shiftCut_le_shiftCut]
    exact ⟨inf_le_left, inf_le_right⟩
  rw [← v.shiftCut_le_shiftCut (-t), shiftCut_neg_shift, le_inf_iff,
    ← v.shiftCut_le_shiftCut t, shiftCut_shift_neg]
  refine ⟨inf_le_left, ?_⟩
  rw [← v.shiftCut_le_shiftCut t, shiftCut_shift_neg]
  exact inf_le_right

theorem shiftCut_map (f : W.C.Arr) (U : W.C.Cut) :
    v.shiftCut t (f.map U) = (v.shiftArr t f).map (v.shiftCut t U) := by
  rw [← map_inf_src (v.shiftArr ..), src_shiftArr, ← shiftCut_full, ← shiftCut_inf,
    ← map_inf_src f]
  exact (map_id_mul le_rfl inf_le_right).symm

private theorem shiftCut_comap_le (f : W.C.Arr) (U : W.C.Cut) :
    v.shiftCut t (f.comap U) ≤ (v.shiftArr t f).comap (v.shiftCut t U) := by
  rwₒ [← map_le_iff_le_comap, ← shiftCut_map, shiftCut_le_shiftCut, map_comap]
  exact inf_le_right

theorem shiftCut_comap (f : W.C.Arr) (U : W.C.Cut) :
    v.shiftCut t (f.comap U) = (v.shiftArr t f).comap (v.shiftCut t U) := by
  apply le_antisymm (v.shiftCut_comap_le ..)
  rw [← v.shiftCut_le_shiftCut (-t), shiftCut_neg_shift]
  refine le_trans (v.shiftCut_comap_le ..) ?_
  rw [shiftArr_neg_shift, shiftCut_neg_shift]

theorem shiftCut_ker (f : W.C.Arr) :
    v.shiftCut t f.ker = (v.shiftArr t f).ker := by
  rw [← comap_bot, shiftCut_comap, shiftCut_bot, comap_bot]

theorem shiftCut_im (f : W.C.Arr) :
    v.shiftCut t f.im = (v.shiftArr t f).im := by
  rw [im, shiftCut_map, shiftCut_full, ← src_shiftArr]
  rfl

@[simp] theorem mono_shiftArr : (v.shiftArr t f).Mono ↔ f.Mono := by
  rw [Mono, ← shiftCut_ker, ← v.shiftCut_bot t, shiftCut_inj]
  rfl

@[simp] theorem epi_shiftArr : (v.shiftArr t f).Epi ↔ f.Epi := by
  rw [Epi, ← shiftCut_im, tgt_shiftArr, ← shiftCut_full, shiftCut_inj]
  rfl

@[simp] theorem iso_shiftArr : (v.shiftArr t f).Iso ↔ f.Iso :=
  ⟨fun h => ⟨(v.mono_shiftArr t).mp h.mono, (v.epi_shiftArr t).mp h.epi⟩,
    fun h => ⟨(v.mono_shiftArr t).mpr h.mono, (v.epi_shiftArr t).mpr h.epi⟩⟩

@[simp] theorem exact_shiftArr :
    Exact (v.shiftArr t f) (v.shiftArr t g) ↔ Exact f g := by
  constructor <;> rintro ⟨e, h⟩
  · rw [src_shiftArr, tgt_shiftArr, shift_inj] at e
    rw [← shiftCut_im, ← shiftCut_ker, shiftCut_inj] at h
    exact ⟨e, h⟩
  · refine ⟨by wt, ?_⟩
    rw [← shiftCut_im, ← shiftCut_ker, h]

@[simp] theorem shortExact_shiftArr :
    ShortExact (v.shiftArr t f) (v.shiftArr t g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(v.exact_shiftArr t).mp h.toExact, (v.mono_shiftArr t).mp h.mono,
      (v.epi_shiftArr t).mp h.epi⟩,
    fun h => ⟨(v.exact_shiftArr t).mpr h.toExact, (v.mono_shiftArr t).mpr h.mono,
      (v.epi_shiftArr t).mpr h.epi⟩⟩

/-! ## Functor -/

@[expose] section
noncomputable section

/-- Shift as a functor. -/
def shiftMap : W.C.Map W.C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := v.shift t
  arr := v.shiftArr t
  src_arr := v.src_shiftArr t
  tgt_arr := v.tgt_shiftArr t
  arr_id' _ _ := shiftArr_id ..
  arr_add' _ _ e _ _ := v.shiftArr_add_arr t e
  arr_comp' _ _ e _ _ _ := v.shiftArr_comp t e

instance : (v.shiftMap t).Total := ⟨fun _ => trivial⟩

instance : (v.shiftMap t).PP where
  cut := v.shiftCut t
  bot := shiftCut_bot ..
  sup := v.shiftCut_sup t
  full _ _ := shiftCut_full ..
  inf _ _ _ _ _ _ := shiftCut_inf ..
  map _ _ _ _ _ := shiftCut_map ..
  comap _ _ _ _ _ := shiftCut_comap ..

end
end

theorem shiftMap_ob (A) : (v.shiftMap t).ob A = v.shift t A := rfl

theorem shiftMap_arr (f) : (v.shiftMap t).arr f = v.shiftArr t f := rfl

theorem shiftMap_cut (U) : (v.shiftMap t).cut U = v.shiftCut t U := rfl

instance : (v.shiftMap t).IsEquiv where
  le_of _ _ _ _ _ h := (v.shiftCut_le_shiftCut t).mp h
  cut_surj _ _ U h := by
    rw [shiftMap_ob] at h
    refine ⟨v.shiftCut (-t) U, ?_, shiftCut_shift_neg ..⟩
    simpa only [shift_neg_shift] using v.shiftCut_le_full (-t) h
  ess_surj A := by
    have e : (v.shiftMap t).ob (v.shift (-t) A) = A := shift_shift_neg ..
    exact ⟨⟨v.shift (-t) A, A, trivial, A.id, by wt, iso_id _⟩, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
