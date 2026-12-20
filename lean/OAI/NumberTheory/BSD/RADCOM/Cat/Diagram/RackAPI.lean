module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Rack
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-!
# Racks: cuts and operations

* `table_zero`, `table_plus`, `table_sub`, `table_quot`: the rack
  presentation preserves strict choices.
* `isCut`, `exists_cut`: cuts correspond to stable families
  whose subobject table satisfies the rack predicate.
* Testing cut inequalities and exactness vertexwise.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Rack
open Ob Arr

variable {C : Sheet} [C.Ab] {N : Net} {P : C.Table N → Prop} (R : Rack P)
    {X : R.cat.Ob} {U V : R.cat.Cut}

attribute [wt] src_liftArr tgt_liftArr

theorem table_zero : R.table 0 = 0 := by
  apply Table.ext_obj (fun i => (R.pt i).ob_zero)
  intro e
  have t := R.valid 0 e
  rw [obj_table, obj_table, Map.ob_zero, Map.ob_zero] at t
  rw [Table.arr_zero]
  apply Arr.ext t.src t.tgt
  intro x
  have a := ((R.table 0).arr e).apply_mem x
  have b := (0 : C.Ob).id.apply_mem x
  rw [t.tgt, full_zero, Cut.mem_bot] at a
  rw [tgt_id, full_zero, Cut.mem_bot] at b
  exact a.trans b.symm

theorem table_plus (X Y : R.cat.Ob) : R.table (X ⊞ Y) = R.table X ⊞ R.table Y := by
  have hv := (R.valid X).plus (R.valid Y)
  have ho i : (R.table (X ⊞ Y)).obj i = (R.table X).obj i ⊞ (R.table Y).obj i :=
    (R.pt i).ob_plus (by wt) (by wt)
  apply Table.ext_obj ho
  intro e
  apply src_plus_ext (((R.valid _).src e).trans (ho _)) (hv.src e)
  · rw [← ((R.valid X).isHom_inl (R.valid Y)).comm]
    have h := R.isHom_raw_of_on (show X.inl Y :ₒ X ⟶ X ⊞ Y by wt)
    have hc := h.comm e
    rwₒ [raw_apply, raw_apply, Map.arr_inl, Map.arr_inl] at hc
    exact hc.symm
  · rw [← ((R.valid X).isHom_inr (R.valid Y)).comm]
    have h := R.isHom_raw_of_on (show X.inr Y :ₒ Y ⟶ X ⊞ Y by wt)
    have hc := h.comm e
    rwₒ [raw_apply, raw_apply, Map.arr_inr, Map.arr_inr] at hc
    exact hc.symm

def slice (U : R.cat.Cut) (i : N.V) : C.Cut :=
  (R.pt i).cut U

@[simp] theorem slice_apply (U : R.cat.Cut) (i) : R.slice U i = (R.pt i).cut U := rfl

theorem raw_incl (hu : U ≤ X.full) :
    R.raw (X.incl U) = (R.table X).incl (R.slice U) := by
  funext i
  exact Map.StrictSub.incl _ _ ((R.pt i).dom_all _) (by wt) hu

theorem raw_proj (hu : U ≤ X.full) :
    R.raw (X.proj U) = (R.table X).proj (R.slice U) := by
  funext i
  exact Map.StrictQuot.proj _ _ ((R.pt i).dom_all _) (by wt) hu

theorem isCut (hu : U ≤ X.full) : (R.table X).IsCut (R.slice U) := by
  have he : R.slice U = fun i => (R.raw (X.incl U) i).im := by
    funext i
    rwₒ [slice_apply, raw_apply, ← Map.cut_im, im_incl hu]
  rw [he]
  exact (R.isHom_raw_of_on (X.incl_on U)).isCut_im

theorem table_sub (hu : U ≤ X.full) :
    R.table (X.sub U) = (R.table X).sub (R.slice U) := by
  have h := R.isHom_raw_of_on (X.incl_on U)
  rw [R.raw_incl hu] at h
  exact h.ext_mono ((R.isCut hu).isHom_incl (R.valid X)) (R.valid _) ((R.valid X).sub _)
    (fun _ => mono_incl ..)

theorem table_quot (hu : U ≤ X.full) :
    R.table (X.quot U) = (R.table X).quot (R.slice U) := by
  have h := R.isHom_raw_of_on (X.proj_on U)
  rw [R.raw_proj hu] at h
  exact h.ext_epi ((R.isCut hu).isHom_proj (R.valid X)) (R.valid _) ((R.valid X).quot _)
    (fun _ => epi_proj ..)

theorem ext_cut (hu : U ≤ X.full) (hv : V ≤ X.full)
    (h : ∀ i, (R.pt i).cut U = (R.pt i).cut V) : U = V := by
  have hs : R.slice U = R.slice V := funext h
  have he : X.sub U = X.sub V :=
    R.table_injective (by rw [R.table_sub hu, R.table_sub hv, hs])
  have hg : X.incl U = X.incl V := by
    have hr : R.raw (X.incl U) = R.raw (X.incl V) := by
      rw [R.raw_incl hu, R.raw_incl hv, hs]
    exact R.faithful (by wt) (congrFun hr)
  exact (im_incl hu).symm.trans ((congrArg Arr.im hg).trans (im_incl hv))

theorem le_cut (hu : U ≤ X.full) (hv : V ≤ X.full)
    (h : ∀ i, (R.pt i).cut U ≤ (R.pt i).cut V) : U ≤ V := by
  rw [← inf_eq_left]
  refine R.ext_cut (inf_le_left.trans hu) hu (fun i => ?_)
  rw [(R.pt i).cut_inf (by wt) hu hv, inf_eq_left.mpr (h i)]

theorem le_iff (hu : U ≤ X.full) (hv : V ≤ X.full) :
    U ≤ V ↔ ∀ i, (R.pt i).cut U ≤ (R.pt i).cut V :=
  ⟨fun h i => (R.pt i).cut_mono h, R.le_cut hu hv⟩

theorem bot_iff (hu : U ≤ X.full) : U = ⊥ ↔ ∀ i, (R.pt i).cut U = ⊥ := by
  simp only [← le_bot_iff, R.le_iff hu bot_le, Map.cut_bot]

theorem full_iff (hu : U ≤ X.full) :
    U = X.full ↔ ∀ i, (R.pt i).cut U = ((R.pt i).ob X).full := by
  constructor
  · rintro rfl i
    exact (R.pt i).cut_full (by wt)
  · intro h
    exact R.ext_cut hu le_rfl (fun i => (h i).trans ((R.pt i).cut_full (by wt)).symm)

theorem mono_iff (f : R.cat.Arr) : f.Mono ↔ ∀ i, ((R.pt i).arr f).Mono := by
  unfold Mono
  rw [R.bot_iff f.ker_le_full]
  apply forall_congr'
  intro i
  rwₒ [Map.cut_ker]

theorem epi_iff (f : R.cat.Arr) : f.Epi ↔ ∀ i, ((R.pt i).arr f).Epi := by
  unfold Epi
  rw [R.full_iff f.im_le_full]
  apply forall_congr'
  intro i
  rwₒ [Map.cut_im, Map.tgt_arr]

theorem iso_iff (f : R.cat.Arr) : f.Iso ↔ ∀ i, ((R.pt i).arr f).Iso := by
  unfold Iso
  rw [R.mono_iff, R.epi_iff, forall_and]

theorem exact_iff {f g : R.cat.Arr} (m : f.tgt = g.src) :
    Exact f g ↔ ∀ i, Exact ((R.pt i).arr f) ((R.pt i).arr g) := by
  refine ⟨fun h i => (R.pt i).exact_arr h (by wt) (by wt) (by wt), fun h => ⟨m, ?_⟩⟩
  refine R.ext_cut f.im_le_full (by wt) (fun i => ?_)
  rwₒ [Map.cut_im, Map.cut_ker, (h i).eq]

theorem shortExact_iff {f g : R.cat.Arr} (m : f.tgt = g.src) :
    ShortExact f g ↔ ∀ i, ShortExact ((R.pt i).arr f) ((R.pt i).arr g) :=
  ⟨fun h i => (R.pt i).shortExact_arr h (by wt) (by wt) (by wt), fun h =>
    ⟨(R.exact_iff m).mpr (fun i => (h i).toExact),
     (R.mono_iff _).mpr (fun i => (h i).mono),
     (R.epi_iff _).mpr (fun i => (h i).epi)⟩⟩

theorem exists_cut {S : N.V → C.Cut} (hs : (R.table X).IsCut S)
    (hp : P ((R.table X).sub S)) : ∃ U, U ≤ X.full ∧ R.slice U = S := by
  have h := hs.isHom_incl (R.valid X)
  obtain ⟨Y, hy⟩ := R.exists_ob hp
  rw [← hy] at h
  obtain ⟨f, hf, hf'⟩ := R.full h
  refine ⟨f.im, by wt, ?_⟩
  funext i
  rwₒ [slice_apply, Map.cut_im, hf', Table.incl_apply, im_incl (hs.le i)]

theorem sub_property (hu : U ≤ X.full) : P ((R.table X).sub (R.slice U)) := by
  rw [← R.table_sub hu]
  exact R.property _

theorem exists_cut_quot {S : N.V → C.Cut} (hs : (R.table X).IsCut S)
    (hp : P ((R.table X).quot S)) : ∃ U, U ≤ X.full ∧ R.slice U = S := by
  have h := hs.isHom_proj (R.valid X)
  obtain ⟨Y, hy⟩ := R.exists_ob hp
  rw [← hy] at h
  obtain ⟨f, hf, hf'⟩ := R.full h
  refine ⟨f.ker, by wt, ?_⟩
  funext i
  rwₒ [slice_apply, Map.cut_ker, hf', Table.proj_apply, ker_proj (hs.le i)]

theorem quot_property (hu : U ≤ X.full) : P ((R.table X).quot (R.slice U)) := by
  rw [← R.table_quot hu]
  exact R.property _

theorem eq_id {f : R.cat.Arr} (h : ∀ i, (R.pt i).arr f = ((R.pt i).ob X).id)
    (hx : f.src = X ∨ f.tgt = X) : f = X.id := by
  have hs i : (R.table f.src).obj i = (R.pt i).ob X := by
    simpa using congrArg Arr.src (h i)
  have he : f.src = f.tgt :=
    R.table_injective (Table.ext_of_id (R.valid _) (R.valid _) (by
      simp only [hs, ← h]
      exact R.isHom_raw f))
  have ht : f.tgt = X := hx.elim (fun e => he.symm.trans e) id
  exact R.faithful ⟨he.trans ht, ht⟩ (fun i => by rwₒ [h i, Map.arr_id])

instance [C.StrictZero] : R.cat.StrictZero where
  eq_zero X hx := by
    apply R.table_injective
    rw [R.table_zero]
    have e := (R.bot_iff le_rfl).mp hx
    have ho i : (R.table X).obj i = 0 := StrictZero.eq_zero _ (by
      rwₒ [obj_table, ← Map.cut_full]
      exact e i)
    apply Table.ext_obj ho
    intro t
    have ht := R.valid X t
    rw [ho, ho] at ht
    apply Arr.ext ht.src ht.tgt
    intro x
    have a := ((R.table X).arr t).apply_mem x
    have b := (0 : C.Ob).id.apply_mem x
    rw [ht.tgt, full_zero, Cut.mem_bot] at a
    rw [tgt_id, full_zero, Cut.mem_bot] at b
    exact a.trans b.symm
  incl_full X := R.eq_id (fun i => by
    rw [Map.StrictSub.incl X _ ((R.pt i).dom_all _) (by wt) le_rfl,
      Map.cut_full _ (by wt), StrictZero.incl_full])
    (.inr (by wt))
  proj_bot X := R.eq_id (fun i => by
    rw [Map.StrictQuot.proj X _ ((R.pt i).dom_all _) (by wt) bot_le,
      Map.cut_bot, StrictZero.proj_bot])
    (.inl (by wt))

end OAI.NumberTheory.BSD.RADCOM.Sheet.Rack
