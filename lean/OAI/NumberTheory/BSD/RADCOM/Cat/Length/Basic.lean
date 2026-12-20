module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Box
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub

/-! # Charge and length formulas, additivity, contractivity -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} {f g : C.Arr} {U V : C.Cut} {X Y : C.Ob}

namespace Charge
variable (q : C.Charge)
open Arr

theorem full (X : C.Ob) : q X.full = q.obj X := rfl
theorem im (f : C.Arr) : q f.im = q.arr f := rfl

@[simp] theorem obj_zero : q.obj 0 = 0 := by simp [obj]
@[simp] theorem arr_zero (X Y : C.Ob) : q.arr (X.zero Y) = 0 := by simp [arr]
@[simp] theorem arr_id (X : C.Ob) : q.arr X.id = q.obj X := by simp [arr, obj]

theorem sup (h : Disjoint U V) : q (U ⊔ V) = q U + q V := by
  simpa [h.eq_bot] using q.val U V

theorem arr_add_ker (f : C.Arr) : q.arr f + q f.ker = q.obj f.src := by
  simpa [arr, obj, inf_eq_right.mpr f.ker_le_full] using q.map f le_rfl

theorem map_eq_gap (h : U ≤ f.src.full) : q (f.map U) = q.gap U f.ker :=
  eq_sub_of_add_eq (q.map f h)

theorem gap_eq_sup (U V : C.Cut) : q.gap U V = q (U ⊔ V) - q V := by
  unfold gap; linarith [q.val U V]

theorem gap_map (f : C.Arr) (h : U ≤ f.src.full) (V : C.Cut) :
    q.gap (f.map U) V = q.gap U (f.comap V) := by
  rw [gap, ← map_inf_comap, q.map_eq_gap h, q.map_eq_gap (inf_le_left.trans h)]
  unfold gap
  rw [inf_assoc, inf_eq_right.mpr (f.ker_le_comap V)]
  abel

theorem comap (f : C.Arr) (V : C.Cut) :
    q (f.comap V) = q (f.im ⊓ V) + q f.ker := by
  simpa [map_comap, inf_eq_right.mpr (f.ker_le_comap V)] using
    (q.map f (f.comap_le_full V)).symm

theorem map_mono_arr (m : f.Mono) (h : U ≤ f.src.full) : q (f.map U) = q U := by
  simpa [m.ker] using q.map f h

theorem comap_mono_arr (m : f.Mono) (V : C.Cut) :
    q (f.comap V) = q (f.im ⊓ V) := by
  rw [q.comap, m.ker, q.zero, add_zero]

theorem arr_mono (m : f.Mono) : q.arr f = q.obj f.src :=
  q.map_mono_arr m le_rfl

theorem arr_epi (e : f.Epi) : q.arr f = q.obj f.tgt := by
  rw [arr, e.im, q.full]

theorem obj_iso (i : f.Iso) : q.obj f.src = q.obj f.tgt :=
  (q.arr_mono i.mono).symm.trans (q.arr_epi i.epi)

theorem arr_comp_mono (m : g.Mono) (h : f.tgt = g.src) : q.arr (g ⊚ f) = q.arr f := by
  rw [arr, im_comp, q.map_mono_arr m (h ▸ f.im_le_full), q.im]

theorem arr_comp_epi (e : f.Epi) (h : f.tgt = g.src) : q.arr (g ⊚ f) = q.arr g := by
  rw [arr, e.im_comp h, q.im]

theorem exact (h : Exact f g) : q.obj f.tgt = q.arr f + q.arr g := by
  rw [h.mid, add_comm, ← q.arr_add_ker, ← h.eq, q.im]

theorem shortExact (h : ShortExact f g) : q.obj f.tgt = q.obj f.src + q.obj g.tgt := by
  rw [q.exact h.toExact, q.arr_mono h.mono, q.arr_epi h.epi]

@[simp] theorem obj_plus (X Y : C.Ob) : q.obj (X ⊞ Y) = q.obj X + q.obj Y :=
  q.shortExact (X.shortExact_inl_snd Y)

theorem box (hu : U ≤ X.full) (hv : V ≤ Y.full) : q (X.box Y U V) = q U + q V := by
  rw [Ob.box, q.sup ((X.disjoint_im_inl_inr Y).mono (map_le_im ..) (map_le_im ..)),
    q.map_mono_arr (X.mono_inl Y) hu, q.map_mono_arr (X.mono_inr Y) hv]

@[simp] theorem arr_plus (f g : C.Arr) : q.arr (f ⊞ g) = q.arr f + q.arr g := by
  rw [arr, im_plus, q.box f.im_le_full g.im_le_full, q.im, q.im]

@[simp] theorem graph (f : C.Arr) : q f.graph = q.obj f.src :=
  q.arr_mono (f.src.mono_id.pair_left f)

theorem obj_sub [C.Reg] (hu : U ≤ X.full) : q.obj (X.sub U) = q U := by
  simpa [arr, Ob.im_incl hu] using (q.arr_mono (X.mono_incl U)).symm

theorem comap_incl [C.Reg] (hu : U ≤ X.full) (V : C.Cut) :
    q ((X.incl U).comap V) = q (U ⊓ V) := by
  rw [q.comap_mono_arr (X.mono_incl U), Ob.im_incl hu]

theorem obj_quot [C.Coker] (hu : U ≤ X.full) :
    q.obj (X.quot U) = q.obj X - q U := by
  simpa [q.arr_epi (X.epi_proj U), Ob.ker_proj hu]
    using eq_sub_of_add_eq (q.arr_add_ker (X.proj U))

theorem map_proj [C.Coker] (hu : U ≤ X.full) (hv : V ≤ X.full) :
    q ((X.proj U).map V) = q.gap V U := by
  rw [q.map_eq_gap (by simpa using hv), Ob.ker_proj hu]

theorem cell_gap [C.Ab] (U : C.Cut) (hv : V ≤ X.full) :
    q.obj (X.cell U V) = q.gap V U := by
  rw [Ob.cell, q.obj_quot (X := X.sub V) ((X.incl V).comap_le_full U), q.obj_sub hv, q.comap_incl hv, gap]

theorem obj_cell [C.Ab] (h : U ≤ V) (hv : V ≤ X.full) :
    q.obj (X.cell U V) = q V - q U := by
  rw [q.cell_gap U hv, gap, inf_eq_right.mpr h]

end Charge

variable [C.Length]

@[simp] theorem Ob.rk_zero : (0 : C.Ob).rk = 0 :=
  (Length.charge C).obj_zero

@[simp] theorem Ob.len_zero (X Y : C.Ob) : len (X.zero Y) = 0 :=
  (Length.charge C).arr_zero X Y

@[simp] theorem Ob.len_id (X : C.Ob) : len X.id = Ob.rk X :=
  (Length.charge C).arr_id X

theorem Cut.len_sup (h : Disjoint U V) : len (U ⊔ V) = len U + len V :=
  (Length.charge C).sup h

theorem Arr.len_add_ker (f : C.Arr) : len f + len f.ker = Ob.rk f.src :=
  (Length.charge C).arr_add_ker f

theorem Arr.len_map (h : U ≤ f.src.full) : len (f.map U) = gap U f.ker :=
  (Length.charge C).map_eq_gap h

theorem Arr.gap_map (f : C.Arr) (h : U ≤ f.src.full) (V : C.Cut) :
    gap (f.map U) V = gap U (f.comap V) :=
  (Length.charge C).gap_map f h V

theorem Arr.len_comap (f : C.Arr) (V : C.Cut) :
    len (f.comap V) = len (f.im ⊓ V) + len f.ker :=
  (Length.charge C).comap f V

theorem Arr.Mono.len_map (m : f.Mono) (h : U ≤ f.src.full) : len (f.map U) = len U :=
  (Length.charge C).map_mono_arr m h

theorem Arr.Mono.len_comap (m : f.Mono) (V : C.Cut) :
    len (f.comap V) = len (f.im ⊓ V) :=
  (Length.charge C).comap_mono_arr m V

theorem Arr.Mono.len_eq (m : f.Mono) : len f = Ob.rk f.src :=
  (Length.charge C).arr_mono m

theorem Arr.Epi.len_eq (e : f.Epi) : len f = Ob.rk f.tgt :=
  (Length.charge C).arr_epi e

theorem Arr.Iso.rk_eq (i : f.Iso) : Ob.rk f.src = Ob.rk f.tgt :=
  (Length.charge C).obj_iso i

theorem Arr.Mono.len_comp (m : g.Mono) (h : f.tgt = g.src) : len (g ⊚ f) = len f :=
  (Length.charge C).arr_comp_mono m h

theorem Arr.Epi.len_comp (e : f.Epi) (h : f.tgt = g.src) : len (g ⊚ f) = len g :=
  (Length.charge C).arr_comp_epi e h

theorem Exact.rk_eq (h : Exact f g) : Ob.rk f.tgt = len f + len g :=
  (Length.charge C).exact h

theorem ShortExact.rk_eq (h : ShortExact f g) : Ob.rk f.tgt = Ob.rk f.src + Ob.rk g.tgt :=
  (Length.charge C).shortExact h

@[simp] theorem Ob.rk_plus (X Y : C.Ob) : Ob.rk (X ⊞ Y) = Ob.rk X + Ob.rk Y :=
  (Length.charge C).obj_plus X Y

theorem Ob.len_box (hu : U ≤ X.full) (hv : V ≤ Y.full) : len (X.box Y U V) = len U + len V :=
  (Length.charge C).box hu hv

@[simp] theorem Arr.len_plus (f g : C.Arr) : len (f ⊞ g) = len f + len g :=
  (Length.charge C).arr_plus f g

@[simp] theorem Arr.len_graph (f : C.Arr) : len f.graph = Ob.rk f.src :=
  (Length.charge C).graph f

theorem Ob.rk_sub [C.Reg] (hu : U ≤ X.full) : Ob.rk (X.sub U) = len U :=
  (Length.charge C).obj_sub hu

theorem Ob.len_comap_incl [C.Reg] (hu : U ≤ X.full) (V : C.Cut) :
    len ((X.incl U).comap V) = len (U ⊓ V) :=
  (Length.charge C).comap_incl hu V

theorem Ob.rk_quot [C.Coker] (hu : U ≤ X.full) :
    Ob.rk (X.quot U) = Ob.rk X - len U :=
  (Length.charge C).obj_quot hu

theorem Ob.len_map_proj [C.Coker] (hu : U ≤ X.full) (hv : V ≤ X.full) :
    len ((X.proj U).map V) = gap V U :=
  (Length.charge C).map_proj hu hv

theorem Ob.rk_cell_gap [C.Ab] (U : C.Cut) (hv : V ≤ X.full) :
    Ob.rk (X.cell U V) = gap V U :=
  (Length.charge C).cell_gap U hv

theorem Ob.rk_cell [C.Ab] (h : U ≤ V) (hv : V ≤ X.full) :
    Ob.rk (X.cell U V) = len V - len U :=
  (Length.charge C).obj_cell h hv

theorem Cut.len_sup_le (U V : C.Cut) : len (U ⊔ V) ≤ len U + len V := by
  rw [← len_val]
  exact le_add_of_nonneg_left (Cut.len_nonneg _)

namespace Arr

theorem len_map_le (f : C.Arr) (U : C.Cut) : len (f.map U) ≤ len U := by
  rw [← map_inf_src, len_map inf_le_right, gap_eq]
  exact (sub_le_self _ (Cut.len_nonneg _)).trans (len_mono inf_le_left)

theorem len_le_src (f : C.Arr) : len f ≤ f.src.rk := f.len_map_le _

theorem len_le_tgt (f : C.Arr) : len f ≤ f.tgt.rk := len_mono f.im_le_full

theorem Mono.rk_le (m : f.Mono) : f.src.rk ≤ f.tgt.rk :=
  m.len_eq ▸ f.len_le_tgt

theorem Epi.rk_le (e : f.Epi) : f.tgt.rk ≤ f.src.rk :=
  e.len_eq ▸ f.len_le_src

theorem len_comp_le_left (g f : C.Arr) : len (g ⊚ f) ≤ len g :=
  len_mono (g.im_comp_le_im f)

theorem len_comp_le_right (g f : C.Arr) : len (g ⊚ f) ≤ len f := by
  rw [← len_im, im_comp]
  exact g.len_map_le _

theorem gap_map_le (f : C.Arr) (U V : C.Cut) :
    gap (f.map U) (f.map V) ≤ gap U V := by
  rw [← f.map_inf_src U, f.gap_map inf_le_right]
  apply le_trans _ (gap_inf_right_le U V f.src.full)
  exact gap_anti_right _ (map_le_iff_inf_le_comap.mp le_rfl)

theorem gap_comap_le (f : C.Arr) (U V : C.Cut) :
    gap (f.comap U) (f.comap V) ≤ gap U V := by
  rw [← f.gap_map (comap_le_full ..), map_comap]
  exact gap_mono_left inf_le_right _

theorem dist_map_le (f : C.Arr) (U V : C.Cut) :
    dist (f.map U) (f.map V) ≤ dist U V :=
  add_le_add (f.gap_map_le U V) (f.gap_map_le V U)

theorem dist_comap_le (f : C.Arr) (U V : C.Cut) :
    dist (f.comap U) (f.comap V) ≤ dist U V :=
  add_le_add (f.gap_comap_le U V) (f.gap_comap_le V U)

theorem lipschitz_map (f : C.Arr) : LipschitzWith 1 f.map :=
  .of_dist_le_mul fun U V => by simpa using f.dist_map_le U V

theorem lipschitz_comap (f : C.Arr) : LipschitzWith 1 f.comap :=
  .of_dist_le_mul fun U V => by simpa using f.dist_comap_le U V

theorem continuous_map (f : C.Arr) : Continuous f.map :=
  f.lipschitz_map.continuous

theorem continuous_comap (f : C.Arr) : Continuous f.comap :=
  f.lipschitz_comap.continuous

end Arr

variable [C.Ranked]

theorem Cut.len_eq_zero : len U = 0 ↔ U = ⊥ := by
  rw [← Cut.len_bot (C := C)]
  exact ⟨fun h => (eq_of_len_eq bot_le h.symm).symm, congrArg len⟩

theorem Ob.rk_eq_zero : X.rk = 0 ↔ X.full = ⊥ := Cut.len_eq_zero

namespace Arr

theorem len_eq_zero : len f = 0 ↔ f = f.src.zero f.tgt :=
  Cut.len_eq_zero.trans (eq_zero_iff_im f.on_self).symm

theorem mono_of_le (h : f.src.rk ≤ len f) : f.Mono := by
  rw [← f.len_add_ker, add_le_iff_nonpos_right] at h
  exact Cut.len_eq_zero.mp (le_antisymm h f.ker.len_nonneg)

theorem epi_of_le (h : f.tgt.rk ≤ len f) : f.Epi :=
  eq_of_len f.im_le_full h

theorem mono_iff_len : f.Mono ↔ len f = f.src.rk :=
  ⟨Mono.len_eq, fun h => mono_of_le h.ge⟩

theorem epi_iff_len : f.Epi ↔ len f = f.tgt.rk :=
  ⟨Epi.len_eq, fun h => epi_of_le h.ge⟩

theorem Mono.iso_of_le (m : f.Mono) (h : f.tgt.rk ≤ f.src.rk) : f.Iso :=
  ⟨m, epi_of_le (m.len_eq.symm ▸ h)⟩

theorem Epi.iso_of_le (e : f.Epi) (h : f.src.rk ≤ f.tgt.rk) : f.Iso :=
  ⟨mono_of_le (e.len_eq.symm ▸ h), e⟩

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
