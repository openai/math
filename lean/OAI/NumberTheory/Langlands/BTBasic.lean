module

public import OAI.NumberTheory.Langlands.BTDefs
import Mathlib.Tactic.Linarith

/-!
# Shifts and gaps
-/

@[expose] public section

noncomputable section

open MeasureTheory
namespace OAI.NumberTheory.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o x y z : X} {s t : ℝ}

theorem shift_mono_left (t : ℝ) : Monotone (fun x : X => shift x t) :=
  fun _ _ h => shift_mono h le_rfl

theorem shift_mono_right (x : X) : Monotone (shift x) :=
  fun _ _ h => shift_mono le_rfl h

theorem le_shift (x : X) (h : 0 ≤ t) : x ≤ shift x t := by
  simpa using shift_mono_right x h

theorem shift_le (x : X) (h : t ≤ 0) : shift x t ≤ x := by
  simpa using shift_mono_right x h

theorem shift_le_iff : shift x t ≤ y ↔ x ≤ shift y (-t) :=
  ⟨fun h => by simpa using shift_mono_left (-t) h, fun h => by simpa using shift_mono_left t h⟩

theorem le_shift_iff : x ≤ shift y t ↔ shift x (-t) ≤ y := by
  rw [shift_le_iff, neg_neg]

@[simp] theorem shift_le_shift_iff : shift x t ≤ shift y t ↔ x ≤ y := by
  rw [shift_le_iff]; simp

variable (X) in
/-- Shifts act by order automorphisms. -/
def shiftIso (t : ℝ) : X ≃o X where
  toFun x := shift x t
  invFun x := shift x (-t)
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := shift_le_shift_iff

@[simp] theorem shiftIso_apply (x : X) (t : ℝ) : shiftIso X t x = shift x t := rfl
@[simp] theorem shiftIso_symm_apply (x : X) (t : ℝ) :
    (shiftIso X t).symm x = shift x (-t) := rfl

theorem shift_sup (x y : X) (t : ℝ) : shift (x ⊔ y) t = shift x t ⊔ shift y t :=
  (shiftIso X t).map_sup x y

theorem shift_inf (x y : X) (t : ℝ) : shift (x ⊓ y) t = shift x t ⊓ shift y t :=
  (shiftIso X t).map_inf x y

omit [BT X] in
theorem gap_sub_gap_swap (x y : X) : gap x y - gap y x = rk x - rk y := by
  rw [gap, gap, inf_comm]
  abel

@[simp] theorem gap_shift_shift (x y : X) (t : ℝ) :
    gap (shift x t) (shift y t) = gap x y := by
  rw [gap, gap, ← shift_inf, rk_shift, rk_shift, add_sub_add_right_eq_sub]

@[simp] theorem rdist_shift_shift (x y : X) (t : ℝ) :
    rdist (shift x t) (shift y t) = rdist x y := by
  simp [rdist]

theorem gap_shift_left (x y : X) (t : ℝ) :
    gap (shift x t) y = gap x (shift y (-t)) := by
  rw [← gap_shift_shift _ _ (-t)]
  simp

theorem gap_shift_right (x y : X) (t : ℝ) :
    gap x (shift y t) = gap (shift x (-t)) y := by
  rw [gap_shift_left, neg_neg]

theorem gap_shift_self (x : X) (t : ℝ) :
    gap (shift x t) x = BT.mass X * max t 0 := by
  rcases le_total t 0 with h | h
  · rw [gap_eq_zero.mpr (shift_le x h), max_eq_right h, mul_zero]
  · rw [gap, inf_eq_right.mpr (le_shift x h), rk_shift, add_sub_cancel_left, max_eq_left h]

theorem gap_self_shift (x : X) (t : ℝ) :
    gap x (shift x t) = BT.mass X * max (-t) 0 := by
  rw [gap_shift_right, gap_shift_self]

theorem rdist_shift_self (x : X) (t : ℝ) :
    rdist (shift x t) x = BT.mass X * |t| := by
  rw [rdist, gap_shift_self, gap_self_shift, ← mul_add, max_zero_add_max_neg_zero_eq_abs_self]

theorem rdist_shift_shift_self (x : X) (s t : ℝ) :
    rdist (shift x s) (shift x t) = BT.mass X * |s - t| := by
  rw [← rdist_shift_shift _ _ (-t)]
  simp [rdist_shift_self, sub_eq_add_neg]

theorem gap_shift_antitone (x y : X) : Antitone (fun s => gap x (shift y s)) :=
  fun _ _ h => gap_anti_right (shift_mono_right y h) _

theorem lipschitz_gap_shift (x y : X) :
    LipschitzWith (NNReal.mk (BT.mass X) BT.mass_nonneg) (fun s => gap x (shift y s)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mk, ← rdist_shift_shift_self y, abs_sub_le_iff]
  have aux (u v : X) : gap x v - gap x u ≤ rdist u v :=
    (sub_le_iff_le_add'.mpr (gap_triangle ..)).trans (gap_le_rdist ..)
  exact ⟨(aux ..).trans_eq (rdist_comm ..), aux ..⟩

theorem continuous_gap_shift (x y : X) : Continuous (fun s => gap x (shift y s)) :=
  (lipschitz_gap_shift x y).continuous

omit [BT X] in
/-- Constructor proving integrability using the bound. -/
@[instance_reducible] def BT.ofBounded (mass : ℝ) (mass_nonneg : 0 ≤ mass)
    (shift : X → ℝ → X) (shift_zero : ∀ x, shift x 0 = x)
    (shift_shift : ∀ x s t, shift (shift x s) t = shift x (s + t))
    (shift_mono : ∀ {x y s t}, x ≤ y → s ≤ t → shift x s ≤ shift y t)
    (rk_shift : ∀ x t, rk (shift x t) = rk x + mass * t)
    (bounded : ∀ x y, ∃ t, x ≤ shift y t) : BT X where
  mass := mass
  mass_nonneg := mass_nonneg
  shift := shift
  shift_zero := shift_zero
  shift_shift := shift_shift
  shift_mono := shift_mono
  rk_shift := rk_shift
  integrable_gap x y := by
    obtain ⟨t, ht⟩ := bounded y x
    rw [← Set.Icc_union_Ici_eq_Ici (le_max_left 0 t)]
    apply IntegrableOn.union
    · apply AntitoneOn.integrableOn_isCompact isCompact_Icc
      exact fun _ _ _ _ h => gap_anti_right (shift_mono le_rfl h) _
    · refine integrableOn_zero.congr_fun (fun r hr => ?_) measurableSet_Ici
      exact (gap_eq_zero.mpr (ht.trans (shift_mono le_rfl ((le_max_right ..).trans hr)))).symm

namespace IsScalarBound

@[refl, simp] theorem refl (x : X) : IsScalarBound x x := ⟨0, by simp⟩

@[symm] theorem symm (h : IsScalarBound x y) : IsScalarBound y x := by
  obtain ⟨t, hlo, hhi⟩ := h
  exact ⟨t, le_shift_iff.mp hhi, le_shift_iff.mpr hlo⟩

@[trans] theorem trans (h : IsScalarBound x y) (g : IsScalarBound y z) :
    IsScalarBound x z := by
  obtain ⟨s, hlo, hhi⟩ := h
  obtain ⟨t, glo, ghi⟩ := g
  use s + t
  rw [neg_add, ← shift_shift, ← shift_shift]
  exact ⟨(shift_mono_left _ hlo).trans glo, ghi.trans (shift_mono_left _ hhi)⟩

protected theorem upper (h : IsScalarBound x y) : ∃ t, y ≤ shift x t :=
  ⟨_, h.choose_spec.2⟩

protected theorem lower (h : IsScalarBound x y) : ∃ t, shift x t ≤ y :=
  ⟨_, h.choose_spec.1⟩

theorem of_le (h : shift x s ≤ y) (g : y ≤ shift x t) : IsScalarBound x y :=
  ⟨max (-s) t, (shift_mono_right x (neg_le.mp (le_max_left ..))).trans h,
    g.trans (shift_mono_right x (le_max_right ..))⟩

theorem of_mem (h : IsScalarBound o x) (g : IsScalarBound o y) (l : x ≤ z) (u : z ≤ y) :
    IsScalarBound o z :=
  of_le (h.choose_spec.1.trans l) (u.trans g.choose_spec.2)

protected theorem sup (h : IsScalarBound o x) (g : IsScalarBound o y) :
    IsScalarBound o (x ⊔ y) := by
  obtain ⟨s, hlo, hhi⟩ := h
  obtain ⟨t, ghi⟩ := g.upper
  exact of_le (t := max s t) (hlo.trans le_sup_left) (sup_le
    (hhi.trans (shift_mono_right o (le_max_left ..)))
    (ghi.trans (shift_mono_right o (le_max_right ..))))

protected theorem inf (h : IsScalarBound o x) (g : IsScalarBound o y) :
    IsScalarBound o (x ⊓ y) := by
  obtain ⟨s, hlo, hhi⟩ := h
  obtain ⟨t, glo⟩ := g.lower
  refine of_le (s := min (-s) t) ?_ (inf_le_left.trans hhi)
  exact le_inf ((shift_mono_right o (min_le_left ..)).trans hlo)
    ((shift_mono_right o (min_le_right ..)).trans glo)

protected theorem shift (h : IsScalarBound x y) (t : ℝ) : IsScalarBound x (shift y t) :=
  h.trans (of_le le_rfl le_rfl)

end IsScalarBound

/-- Symmetric clipping at radius t about o (t ≥ 0). -/
def chop (o x : X) (t : ℝ) : X :=
  (x ⊓ shift o t) ⊔ shift o (-t)

theorem le_chop (o x : X) (t : ℝ) : shift o (-t) ≤ chop o x t :=
  le_sup_right

theorem chop_le (o x : X) (ht : 0 ≤ t) : chop o x t ≤ shift o t :=
  sup_le inf_le_right (shift_mono_right _ (neg_le_self ht))

theorem chop_eq_self (hlo : shift o (-t) ≤ x) (hhi : x ≤ shift o t) :
    chop o x t = x := by
  rw [chop, inf_eq_left.mpr hhi, sup_eq_left.mpr hlo]

theorem isScalarBound_chop (o x : X) (t : ℝ) : IsScalarBound o (chop o x t) := by
  refine .of_le (t := |t|) (le_chop ..) (sup_le ?_ ?_)
  · exact inf_le_right.trans (shift_mono_right _ (le_abs_self _))
  · exact shift_mono_right _ (neg_le_abs _)

theorem chop_mono (o : X) (t : ℝ) : Monotone (fun x => chop o x t) :=
  fun _ _ h => sup_le_sup (inf_le_inf h le_rfl) le_rfl

end OAI.NumberTheory.Langlands
