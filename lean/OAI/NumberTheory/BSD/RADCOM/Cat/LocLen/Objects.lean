module
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Box
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.LocLen

variable {C : Sheet} (ℓ : C.LocLen) {U V : C.Cut} {X Y : C.Ob} {f g : C.Arr}

theorem local_zero : ℓ.Local (0 : C.Ob).full := by simp

theorem obj_zero : ℓ.obj 0 = 0 := by simp [obj]

theorem obj_nonneg (h : ℓ.Local X.full) : 0 ≤ ℓ.obj X := ℓ.nonneg h

theorem arr_add_ker (f : C.Arr) (h : ℓ.Local f.src.full) : ℓ.arr f + ℓ f.ker = ℓ.obj f.src :=
  (add_comm _ _).trans (ℓ.ker_add_im f h)

theorem local_tgt_iff (hf : f.Iso) : ℓ.Local f.tgt.full ↔ ℓ.Local f.src.full :=
  ⟨ℓ.local_of_mono hf.mono, ℓ.local_of_epi hf.epi⟩

theorem sup (hu : ℓ.Local U) (hv : ℓ.Local V) (hd : Disjoint U V) :
    ℓ (U ⊔ V) = ℓ U + ℓ V := by
  rw [← ℓ.val hu hv, hd.eq_bot, zero, zero_add]

theorem map_eq_gap (f : C.Arr) (hu : ℓ.Local U) (hu' : U ≤ f.src.full) :
    ℓ (f.map U) = ℓ.gap U f.ker :=
  eq_sub_iff_add_eq.mpr (ℓ.map f hu hu')


section Strict

variable [ℓ.Strict]

theorem eq_bot (hu : ℓ.Local U) (h : ℓ U ≤ 0) : U = ⊥ :=
  (ℓ.eq_of_le hu bot_le (h.trans ℓ.zero.ge)).symm

theorem eq_zero_iff (hu : ℓ.Local U) : ℓ U = 0 ↔ U = ⊥ :=
  ⟨fun h => ℓ.eq_bot hu h.le, fun h => h.symm ▸ ℓ.zero⟩

theorem mono_of_le (hs : ℓ.Local f.src.full) (h : ℓ.obj f.src ≤ ℓ.arr f) : f.Mono := by
  apply ℓ.eq_bot hs.ker
  rw [← add_le_add_iff_left (ℓ.arr f), ℓ.arr_add_ker _ hs, add_zero]
  exact h

theorem epi_of_le (ht : ℓ.Local f.tgt.full) (h : ℓ.obj f.tgt ≤ ℓ.arr f) : f.Epi :=
  ℓ.eq_of_le ht f.im_le_full h

theorem mono_iff_arr (hs : ℓ.Local f.src.full) : f.Mono ↔ ℓ.arr f = ℓ.obj f.src :=
  ⟨fun h => ℓ.arr_of_mono h hs, fun h => ℓ.mono_of_le hs h.ge⟩

theorem epi_iff_arr (ht : ℓ.Local f.tgt.full) : f.Epi ↔ ℓ.arr f = ℓ.obj f.tgt :=
  ⟨fun h => ℓ.arr_of_epi h, fun h => ℓ.epi_of_le ht h.ge⟩

end Strict

theorem Local.box {ℓ : C.LocLen} (hu : ℓ.Local U) (hv : ℓ.Local V) (X Y : C.Ob) :
    ℓ.Local (X.box Y U V) :=
  (hu.map (X.inl Y)).sup (hv.map (X.inr Y))

theorem Local.plus {ℓ : C.LocLen} (hx : ℓ.Local X.full) (hy : ℓ.Local Y.full) :
    ℓ.Local (X ⊞ Y).full := by
  simpa using hx.box hy X Y

theorem local_plus_iff :
    ℓ.Local (X ⊞ Y).full ↔ ℓ.Local X.full ∧ ℓ.Local Y.full :=
  ⟨fun h => ⟨ℓ.local_of_mono (X.mono_inl Y) h, ℓ.local_of_mono (X.mono_inr Y) h⟩,
    fun h => h.1.plus h.2⟩

theorem obj_plus (hx : ℓ.Local X.full) (hy : ℓ.Local Y.full) :
    ℓ.obj (X ⊞ Y) = ℓ.obj X + ℓ.obj Y :=
  (ℓ.shortExact (X.shortExact_inl_snd Y) (hx.plus hy)).symm

theorem box (hu : ℓ.Local U) (hu' : U ≤ X.full) (hv : ℓ.Local V) (hv' : V ≤ Y.full) :
    ℓ (X.box Y U V) = ℓ U + ℓ V := by
  rw [Ob.box, ℓ.sup (hu.map _) (hv.map _),
    ℓ.map_eq (X.mono_inl Y) hu hu', ℓ.map_eq (X.mono_inr Y) hv hv']
  exact (X.disjoint_im_inl_inr Y).mono (Arr.map_le_im ..) (Arr.map_le_im ..)

theorem arr_plus (hf : ℓ.Local f.im) (hg : ℓ.Local g.im) :
    ℓ.arr (f ⊞ g) = ℓ.arr f + ℓ.arr g := by
  rw [arr, Arr.im_plus, ℓ.box hf f.im_le_full hg g.im_le_full]; rfl

theorem local_graph_iff : ℓ.Local f.graph ↔ ℓ.Local f.src.full :=
  ℓ.local_im_iff (f.src.mono_id.pair_left f)

theorem graph (hs : ℓ.Local f.src.full) : ℓ f.graph = ℓ.obj f.src :=
  ℓ.arr_of_mono (f.src.mono_id.pair_left f) hs

section Sub

variable [C.Reg]

theorem Local.sub {ℓ : C.LocLen} (hx : ℓ.Local X.full) (U) : ℓ.Local (X.sub U).full := by
  simpa using ℓ.local_of_mono (X.mono_incl U) (by simpa using hx)

theorem local_sub_iff (hu : U ≤ X.full) : ℓ.Local (X.sub U).full ↔ ℓ.Local U := by
  simpa [Ob.im_incl hu] using (ℓ.local_im_iff (X.mono_incl U)).symm

theorem obj_sub (hu : ℓ.Local U) (hu' : U ≤ X.full) : ℓ.obj (X.sub U) = ℓ U := by
  simpa [arr, Ob.im_incl hu'] using
    (ℓ.arr_of_mono (X.mono_incl U) (by simpa using (ℓ.local_sub_iff hu').mpr hu)).symm

theorem comap_incl (hu : ℓ.Local U) (hu' : U ≤ X.full) (V) :
    ℓ ((X.incl U).comap V) = ℓ (U ⊓ V) := by
  rw [← ℓ.map_eq (X.mono_incl U) _ (Arr.comap_le_full _ _), Arr.map_comap,
    Ob.im_incl hu']
  exact ((ℓ.local_sub_iff hu').mpr hu).of_le (by simpa using (X.incl U).comap_le_full V)

end Sub

section Quot

variable [C.Coker]

theorem Local.quot {ℓ : C.LocLen} (hx : ℓ.Local X.full) (U) : ℓ.Local (X.quot U).full := by
  simpa using ℓ.local_of_epi (X.epi_proj U) (by simpa using hx)

theorem obj_quot (hx : ℓ.Local X.full) (hu : U ≤ X.full) :
    ℓ.obj (X.quot U) = ℓ.obj X - ℓ U := by
  simpa [ℓ.arr_of_epi (X.epi_proj U), Ob.ker_proj hu] using
    eq_sub_of_add_eq (ℓ.arr_add_ker (X.proj U) (by simpa using hx))

theorem map_proj (hu : U ≤ X.full) (hv : ℓ.Local V) (hv' : V ≤ X.full) :
    ℓ ((X.proj U).map V) = ℓ.gap V U := by
  rw [ℓ.map_eq_gap _ hv (by simpa using hv'), Ob.ker_proj hu]

end Quot

section Cell

variable [C.Ab]

theorem Local.cell {ℓ : C.LocLen} (hx : ℓ.Local X.full) (U V) : ℓ.Local (X.cell U V).full :=
  (hx.sub V).quot _

theorem cell_gap (U) (hv : ℓ.Local V) (hv' : V ≤ X.full) :
    ℓ.obj (X.cell U V) = ℓ.gap V U := by
  rw [Ob.cell, ℓ.obj_quot ((ℓ.local_sub_iff hv').mpr hv)
    ((X.incl V).comap_le_full U), ℓ.obj_sub hv hv', ℓ.comap_incl hv hv', gap]

theorem obj_cell (h : U ≤ V) (hv : ℓ.Local V) (hv' : V ≤ X.full) :
    ℓ.obj (X.cell U V) = ℓ V - ℓ U := by
  rw [ℓ.cell_gap U hv hv', gap, inf_eq_right.mpr h]

end Cell

end OAI.NumberTheory.BSD.RADCOM.Sheet.LocLen
