module

public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Image

/-!
# Local length: estimates and image formulas

Most statements about `ℓ.gap U V` only need locality on the first cut.
-/

public section
noncomputable section
open Set OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.LocLen

variable {C : Sheet} (ℓ : C.LocLen) {U V W : C.Cut}

theorem gap_eq (U V : C.Cut) : ℓ.gap U V = ℓ U - ℓ (U ⊓ V) := rfl

theorem gap_nonneg (hu : ℓ.Local U) (V : C.Cut) : 0 ≤ ℓ.gap U V :=
  sub_nonneg.mpr (ℓ.mono hu inf_le_left)

theorem gap_of_le (h : U ≤ V) : ℓ.gap U V = 0 := by
  rw [gap_eq, inf_eq_left.mpr h, sub_self]

theorem gap_of_ge (h : V ≤ U) : ℓ.gap U V = ℓ U - ℓ V := by
  rw [gap_eq, inf_eq_right.mpr h]

@[simp] theorem gap_self (U : C.Cut) : ℓ.gap U U = 0 := ℓ.gap_of_le le_rfl
@[simp] theorem gap_bot (U : C.Cut) : ℓ.gap U ⊥ = ℓ U := by simp [gap]
@[simp] theorem gap_bot_left (U : C.Cut) : ℓ.gap ⊥ U = 0 := ℓ.gap_of_le bot_le

@[simp] theorem gap_inf (U V : C.Cut) : ℓ.gap U (U ⊓ V) = ℓ.gap U V := ℓ.gap_of_ge inf_le_left

theorem gap_eq_sup (hu : ℓ.Local U) (hv : ℓ.Local V) :
    ℓ.gap U V = ℓ (U ⊔ V) - ℓ V :=
  OAI.NumberTheory.HeckeWeil.AR.gap_eq_sup (L := ℓ.Dom) ⟨_,hu⟩ ⟨_,hv⟩

theorem sub_le_gap (U : C.Cut) (hv : ℓ.Local V) :
    ℓ U - ℓ V ≤ ℓ.gap U V :=
  sub_le_sub le_rfl (ℓ.mono hv inf_le_right)

theorem gap_le (hu : ℓ.Local U) (V : C.Cut) : ℓ.gap U V ≤ ℓ U :=
  sub_le_self _ (ℓ.nonneg hu.inf_left)

theorem gap_anti_right (hu : ℓ.Local U) (h : V ≤ W) : ℓ.gap U W ≤ ℓ.gap U V :=
  sub_le_sub le_rfl (ℓ.mono hu.inf_left (inf_le_inf le_rfl h))

theorem gap_mono_left (hv : ℓ.Local V) (h : U ≤ V) (W : C.Cut) : ℓ.gap U W ≤ ℓ.gap V W := by
  calc
    _ ≤ ℓ.gap U (V ⊓ W) := ℓ.gap_anti_right (hv.of_le h) inf_le_right
    _ ≤ ℓ.gap V (V ⊓ W) :=
      OAI.NumberTheory.HeckeWeil.AR.gap_mono_left (x := (⟨_,hv.of_le h⟩ : ℓ.Dom)) (y := ⟨_,hv⟩) h ⟨_,hv.inf_left⟩
    _ = _ := ℓ.gap_inf ..

theorem gap_triangle (hu : ℓ.Local U) (hv : ℓ.Local V) (W : C.Cut) :
    ℓ.gap U W ≤ ℓ.gap U V + ℓ.gap V W := by
  calc
    _ ≤ ℓ.gap U (U ⊓ V ⊓ W) := ℓ.gap_anti_right hu inf_le_right
    _ = ℓ.gap U V + ℓ.gap (U ⊓ V) W := by
      rw [ℓ.gap_of_ge (inf_le_left.trans inf_le_left), gap_eq, gap_eq, sub_add_sub_cancel]
    _ ≤ _ := add_le_add le_rfl (ℓ.gap_mono_left hv inf_le_right W)

theorem gap_sort (hu : ℓ.Local U) (hv : ℓ.Local V) (U' V' : C.Cut) :
    ℓ.gap (U ⊓ V) (U' ⊓ V') + ℓ.gap (U ⊔ V) (U' ⊔ V') ≤ ℓ.gap U U' + ℓ.gap V V' := by
  rw [← ℓ.gap_inf U U', ← ℓ.gap_inf V V']
  refine (add_le_add (ℓ.gap_anti_right hu.inf_left
    (inf_le_inf (show U ⊓ U' ≤ _ from inf_le_right)
      (show V ⊓ V' ≤ _ from inf_le_right)))
    (ℓ.gap_anti_right (hu.sup hv) (sup_le_sup
      (show U ⊓ U' ≤ _ from inf_le_right)
      (show V ⊓ V' ≤ _ from inf_le_right)))).trans ?_
  exact OAI.NumberTheory.HeckeWeil.AR.gap_sort (⟨_,hu⟩ : ℓ.Dom) ⟨_,hv⟩
    ⟨U ⊓ U',hu.inf_left⟩ ⟨V ⊓ V',hv.inf_left⟩

theorem gap_inf_le (hu : ℓ.Local U) (hv : ℓ.Local V) (U' V' : C.Cut) :
    ℓ.gap (U ⊓ V) (U' ⊓ V') ≤ ℓ.gap U U' + ℓ.gap V V' :=
  (le_add_of_nonneg_right (ℓ.gap_nonneg (hu.sup hv) _)).trans (ℓ.gap_sort hu hv ..)

theorem gap_sup_le (hu : ℓ.Local U) (hv : ℓ.Local V) (U' V' : C.Cut) :
    ℓ.gap (U ⊔ V) (U' ⊔ V') ≤ ℓ.gap U U' + ℓ.gap V V' :=
  (le_add_of_nonneg_left (ℓ.gap_nonneg hu.inf_left _)).trans (ℓ.gap_sort hu hv ..)

theorem gap_inf_right_le (hu : ℓ.Local U) (V W : C.Cut) : ℓ.gap (U ⊓ W) (V ⊓ W) ≤ ℓ.gap U V := by
  calc
    _ = ℓ.gap (U ⊓ W) V := by rw [gap_eq, inf_comm V, ← inf_assoc, inf_right_idem, gap_eq]
    _ ≤ _ := ℓ.gap_mono_left hu inf_le_left V

theorem gap_inf_left_le (hu : ℓ.Local U) (V W : C.Cut) : ℓ.gap (V ⊓ U) (V ⊓ W) ≤ ℓ.gap U W := by
  rw [inf_comm V U, inf_comm V W]
  exact ℓ.gap_inf_right_le hu ..

theorem gap_sup_right_le (hu : ℓ.Local U) (hw : ℓ.Local W) (V : C.Cut) :
    ℓ.gap (U ⊔ W) (V ⊔ W) ≤ ℓ.gap U V := by
  simpa only [gap_self, add_zero] using ℓ.gap_sup_le hu hw V W

theorem gap_sup_left_le (hu : ℓ.Local U) (hv : ℓ.Local V) (W : C.Cut) :
    ℓ.gap (U ⊔ V) (U ⊔ W) ≤ ℓ.gap V W := by
  simpa only [gap_self, zero_add] using ℓ.gap_sup_le hu hv U W

theorem d1_comm (U V : C.Cut) : ℓ.d1 U V = ℓ.d1 V U := add_comm ..

@[simp] theorem d1_self (U : C.Cut) : ℓ.d1 U U = 0 := by simp [d1]
@[simp] theorem d1_bot (U : C.Cut) : ℓ.d1 U ⊥ = ℓ U := by simp [d1]

theorem d1_of_le (h : U ≤ V) : ℓ.d1 U V = ℓ V - ℓ U := by
  rw [d1, ℓ.gap_of_le h, ℓ.gap_of_ge h, zero_add]

theorem gap_le_d1 (U : C.Cut) (hv : ℓ.Local V) : ℓ.gap U V ≤ ℓ.d1 U V :=
  le_add_of_nonneg_right (ℓ.gap_nonneg hv _)

theorem d1_nonneg (hu : ℓ.Local U) (hv : ℓ.Local V) : 0 ≤ ℓ.d1 U V :=
  add_nonneg (ℓ.gap_nonneg hu _) (ℓ.gap_nonneg hv _)

theorem abs_sub_le_d1 (hu : ℓ.Local U) (hv : ℓ.Local V) : |ℓ U - ℓ V| ≤ ℓ.d1 U V :=
  OAI.NumberTheory.HeckeWeil.AR.abs_sub_le_d1 (⟨_,hu⟩ : ℓ.Dom) ⟨_,hv⟩

theorem d1_triangle (hu : ℓ.Local U) (hv : ℓ.Local V) (hw : ℓ.Local W) :
    ℓ.d1 U W ≤ ℓ.d1 U V + ℓ.d1 V W :=
  OAI.NumberTheory.HeckeWeil.AR.d1_triangle (⟨_,hu⟩ : ℓ.Dom) ⟨_,hv⟩ ⟨_,hw⟩

theorem d1_inf_le {U' V' : C.Cut} (hu : ℓ.Local U) (hv : ℓ.Local V)
    (hu' : ℓ.Local U') (hv' : ℓ.Local V') :
    ℓ.d1 (U ⊓ V) (U' ⊓ V') ≤ ℓ.d1 U U' + ℓ.d1 V V' :=
  OAI.NumberTheory.HeckeWeil.AR.d1_inf_le (⟨_,hu⟩ : ℓ.Dom) ⟨_,hv⟩ ⟨_,hu'⟩ ⟨_,hv'⟩

theorem d1_inf_right_le (hu : ℓ.Local U) (hv : ℓ.Local V) (W : C.Cut) :
    ℓ.d1 (U ⊓ W) (V ⊓ W) ≤ ℓ.d1 U V :=
  add_le_add (ℓ.gap_inf_right_le hu _ _) (ℓ.gap_inf_right_le hv _ _)

theorem d1_inf_left_le (U : C.Cut) (hv : ℓ.Local V) (hw : ℓ.Local W) :
    ℓ.d1 (U ⊓ V) (U ⊓ W) ≤ ℓ.d1 V W :=
  add_le_add (ℓ.gap_inf_left_le hv _ _) (ℓ.gap_inf_left_le hw _ _)

theorem d1_sup_le {U' V' : C.Cut} (hu : ℓ.Local U) (hv : ℓ.Local V)
    (hu' : ℓ.Local U') (hv' : ℓ.Local V') :
    ℓ.d1 (U ⊔ V) (U' ⊔ V') ≤ ℓ.d1 U U' + ℓ.d1 V V' :=
  OAI.NumberTheory.HeckeWeil.AR.d1_sup_le (⟨_,hu⟩ : ℓ.Dom) ⟨_,hv⟩ ⟨_,hu'⟩ ⟨_,hv'⟩

theorem d1_sup_right_le (hu : ℓ.Local U) (hv : ℓ.Local V) (hw : ℓ.Local W) :
    ℓ.d1 (U ⊔ W) (V ⊔ W) ≤ ℓ.d1 U V :=
  add_le_add (ℓ.gap_sup_right_le hu hw _) (ℓ.gap_sup_right_le hv hw _)

theorem d1_sup_left_le (hu : ℓ.Local U) (hv : ℓ.Local V) (hw : ℓ.Local W) :
    ℓ.d1 (U ⊔ V) (U ⊔ W) ≤ ℓ.d1 V W :=
  add_le_add (ℓ.gap_sup_left_le hu hv _) (ℓ.gap_sup_left_le hu hw _)

section strict
variable [ℓ.Strict]

theorem lt (hv : ℓ.Local V) (h : U < V) : ℓ U < ℓ V := Strict.strict hv h

theorem eq_of_le (hv : ℓ.Local V) (h : U ≤ V) (h' : ℓ V ≤ ℓ U) : U = V := by
  by_contra hn
  exact (ℓ.lt hv (lt_of_le_of_ne h hn)).not_ge h'

theorem gap_eq_zero (hu : ℓ.Local U) : ℓ.gap U V = 0 ↔ U ≤ V :=
  ⟨fun h => inf_eq_left.mp (ℓ.eq_of_le hu inf_le_left (by rw [gap_eq] at h; exact (sub_eq_zero.mp h).le)),
   ℓ.gap_of_le⟩

theorem d1_eq_zero (hu : ℓ.Local U) (hv : ℓ.Local V) : ℓ.d1 U V = 0 ↔ U = V := by
  rw [d1, add_eq_zero_iff_of_nonneg (ℓ.gap_nonneg hu _) (ℓ.gap_nonneg hv _),
    ℓ.gap_eq_zero hu, ℓ.gap_eq_zero hv]
  exact le_antisymm_iff.symm
end strict

section arrow

theorem gap_map (f : C.Arr) (hu : ℓ.Local U) (hu' : U ≤ f.src.full) (V : C.Cut) :
    ℓ.gap (f.map U) V = ℓ.gap U (f.comap V) := by
  rw [gap_eq, gap_eq,
    ← ℓ.map f hu.inf_left (inf_le_left.trans hu' : U ⊓ f.comap V ≤ _),
    ← ℓ.map f hu hu', f.map_inf_comap, inf_assoc,
    inf_eq_right.mpr (f.ker_le_comap _), add_sub_add_right_eq_sub]

theorem gap_map_le (f : C.Arr) (hu : ℓ.Local U) (V : C.Cut) :
    ℓ.gap (f.map U) (f.map V) ≤ ℓ.gap U V := by
  rw [← f.map_inf_src U, ℓ.gap_map f hu.inf_left inf_le_right]
  exact (ℓ.gap_anti_right hu.inf_left (Arr.map_le_iff_inf_le_comap.mp le_rfl)).trans
    (ℓ.gap_inf_right_le hu V _)

theorem map_le (f : C.Arr) (hu : ℓ.Local U) : ℓ (f.map U) ≤ ℓ U := by
  simpa only [Arr.map_bot, gap_bot] using ℓ.gap_map_le f hu ⊥

theorem gap_comap (f : C.Arr) (hc : ℓ.Local (f.comap U)) (V : C.Cut) :
    ℓ.gap (f.comap U) (f.comap V) = ℓ.gap (f.im ⊓ U) V := by
  rw [← ℓ.gap_map f hc (f.comap_le_full _), f.map_comap]

theorem gap_comap_le (f : C.Arr) (hu : ℓ.Local U) (hc : ℓ.Local (f.comap U)) (V : C.Cut) :
    ℓ.gap (f.comap U) (f.comap V) ≤ ℓ.gap U V := by
  rw [ℓ.gap_comap f hc]
  exact ℓ.gap_mono_left hu inf_le_right _

theorem d1_map_le (f : C.Arr) (hu : ℓ.Local U) (hv : ℓ.Local V) :
    ℓ.d1 (f.map U) (f.map V) ≤ ℓ.d1 U V :=
  add_le_add (ℓ.gap_map_le f hu _) (ℓ.gap_map_le f hv _)

theorem d1_comap_le (f : C.Arr) (hu : ℓ.Local U) (hv : ℓ.Local V)
    (hcu : ℓ.Local (f.comap U)) (hcv : ℓ.Local (f.comap V)) :
    ℓ.d1 (f.comap U) (f.comap V) ≤ ℓ.d1 U V :=
  add_le_add (ℓ.gap_comap_le f hu hcu _) (ℓ.gap_comap_le f hv hcv _)

variable {f g : C.Arr}

theorem local_map_iff (hf : f.Mono) (hu : U ≤ f.src.full) :
    ℓ.Local (f.map U) ↔ ℓ.Local U := by
  refine ⟨fun h => (h.comap hf).of_le ((Arr.map_le_iff_le_comap hu).mp le_rfl), fun h => h.map _⟩

theorem map_eq (hf : f.Mono) (hu : ℓ.Local U) (hu' : U ≤ f.src.full) :
    ℓ (f.map U) = ℓ U := by
  rw [← ℓ.map f hu hu', hf, inf_bot_eq, ℓ.zero, add_zero]

theorem gap_map_map (hf : f.Mono) (hu : ℓ.Local U)
    (hu' : U ≤ f.src.full) (hv : V ≤ f.src.full) :
    ℓ.gap (f.map U) (f.map V) = ℓ.gap U V := by
  rw [ℓ.gap_map f hu hu', Arr.comap_map_of_le (hf.trans_le bot_le) hv]

theorem local_im_iff (hf : f.Mono) : ℓ.Local f.im ↔ ℓ.Local f.src.full :=
  ℓ.local_map_iff hf le_rfl

theorem Local.im {ℓ : C.LocLen} (h : ℓ.Local f.src.full) : ℓ.Local f.im := h.map _

theorem Local.ker {ℓ : C.LocLen} (h : ℓ.Local f.src.full) : ℓ.Local f.ker :=
  h.of_le f.ker_le_full

theorem local_of_mono (hf : f.Mono) (ht : ℓ.Local f.tgt.full) : ℓ.Local f.src.full :=
  (ℓ.local_im_iff hf).mp (ht.of_le f.im_le_full)

theorem local_of_epi (hf : f.Epi) (hs : ℓ.Local f.src.full) : ℓ.Local f.tgt.full := by
  rw [← hf]
  exact hs.im

theorem arr_of_mono (hf : f.Mono) (hs : ℓ.Local f.src.full) : ℓ.arr f = ℓ.obj f.src :=
  ℓ.map_eq hf hs le_rfl

theorem arr_of_epi (hf : f.Epi) : ℓ.arr f = ℓ.obj f.tgt :=
  congrArg ℓ hf

theorem arr_le_src (hs : ℓ.Local f.src.full) : ℓ.arr f ≤ ℓ.obj f.src := ℓ.map_le f hs
theorem arr_le_tgt (ht : ℓ.Local f.tgt.full) : ℓ.arr f ≤ ℓ.obj f.tgt :=
  ℓ.mono ht f.im_le_full

theorem obj_le_of_mono (hf : f.Mono) (ht : ℓ.Local f.tgt.full) :
    ℓ.obj f.src ≤ ℓ.obj f.tgt := by
  rw [← ℓ.arr_of_mono hf (ℓ.local_of_mono hf ht)]
  exact ℓ.arr_le_tgt ht

theorem obj_le_of_epi (hf : f.Epi) (hs : ℓ.Local f.src.full) :
    ℓ.obj f.tgt ≤ ℓ.obj f.src := by
  rw [← ℓ.arr_of_epi hf]
  exact ℓ.arr_le_src hs

theorem obj_of_iso (hf : f.Iso) (hs : ℓ.Local f.src.full) :
    ℓ.obj f.src = ℓ.obj f.tgt := by
  rw [← ℓ.arr_of_mono hf.1 hs, ℓ.arr_of_epi hf.2]

theorem ker_add_im (f : C.Arr) (hs : ℓ.Local f.src.full) :
    ℓ f.ker + ℓ f.im = ℓ f.src.full := by
  rw [add_comm]
  simpa only [inf_eq_right.mpr f.ker_le_full, Arr.im] using ℓ.map f hs le_rfl

theorem exact (h : Exact f g) (hs : ℓ.Local g.src.full) :
    ℓ.arr f + ℓ.arr g = ℓ.obj g.src := by
  rw [arr, h.eq]
  exact ℓ.ker_add_im g hs

theorem shortExact (h : ShortExact f g) (hs : ℓ.Local g.src.full) :
    ℓ.obj f.src + ℓ.obj g.tgt = ℓ.obj g.src := by
  rw [← ℓ.arr_of_mono h.mono (ℓ.local_of_mono h.mono (h.mid.symm ▸ hs)), ← ℓ.arr_of_epi h.epi]
  exact ℓ.exact h.toExact hs

end arrow
end OAI.NumberTheory.BSD.RADCOM.Sheet.LocLen
