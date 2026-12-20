module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Ops
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Diagrams: morphisms and cuts
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open OAI.NumberTheory.BSD.RADCOM.Sheet.Arr OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

variable {C : Sheet} {N : Net} {X Y Z : C.Table N} {f g : N.V → C.Arr}
  {U V : N.V → C.Cut}

@[wt] theorem Valid.src (h : X.Valid) (e) : (X.arr e).src = X.obj (N.src e) := (h e).src
@[wt] theorem Valid.tgt (h : X.Valid) (e) : (X.arr e).tgt = X.obj (N.tgt e) := (h e).tgt

theorem ext_obj (ho : ∀ i, X.obj i = Y.obj i) (ha : ∀ e, X.arr e = Y.arr e) : X = Y :=
  Table.ext (funext ho) (funext ha)

theorem ext_of_id (hx : X.Valid) (hy : Y.Valid)
    (h : X.IsHom Y fun i => (X.obj i).id) : X = Y := by
  have ho i : X.obj i = Y.obj i := (h.on i).tgt
  apply ext_obj ho
  intro e
  have hc := h.comm e
  rwa [id_comp (hx.tgt e), ho, comp_id (hy.src e)] at hc

theorem Valid.isHom_id (hx : X.Valid) : X.IsHom X fun i => (X.obj i).id where
  on i := by wt
  comm e := by rwₒ [id_comp, comp_id]

theorem Valid.isHom_zero (hx : X.Valid) (hy : Y.Valid) :
    X.IsHom Y fun i => (X.obj i).zero (Y.obj i) where
  on i := by wt
  comm e := by rw [zero_comp, comp_zero, hx.src, hy.tgt]

theorem IsHom.comp (hg : Y.IsHom Z g) (hf : X.IsHom Y f) :
    X.IsHom Z fun i => g i ⊚ f i where
  on i := ⟨(hf.on i).src, (hg.on i).tgt⟩
  comm e := by rw [comp_assoc, hf.comm, ← comp_assoc, hg.comm, comp_assoc]

theorem IsHom.neg (hf : X.IsHom Y f) : X.IsHom Y fun i => -f i where
  on i := ⟨(hf.on i).src, (hf.on i).tgt⟩
  comm e := by rw [neg_comp, comp_neg, hf.comm]

theorem IsHom.par (hf : X.IsHom Y f) (hg : X.IsHom Y g) (i) : (f i).Par (g i) := by
  have := hf.on i
  have := hg.on i
  wt

theorem IsHom.add (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y fun i => f i + g i where
  on i := ⟨(hf.on i).src, (hf.on i).tgt⟩
  comm e := by rw [add_comp (hf.par hg _), comp_add _ (hf.par hg _), hf.comm, hg.comm]

theorem IsHom.sub (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y fun i => f i - g i :=
  hf.add hg.neg

theorem Valid.plus (hx : X.Valid) (hy : Y.Valid) : (X ⊞ Y).Valid :=
  fun e => (hx e).plus (hy e)

theorem Valid.isHom_inl (hx : X.Valid) (hy : Y.Valid) :
    X.IsHom (X ⊞ Y) fun i => (X.obj i).inl (Y.obj i) where
  on i := ⟨rfl, rfl⟩
  comm e := by rwₒ [arr_plus, plus_inl, hx.tgt, hy.tgt]

theorem Valid.isHom_inr (hx : X.Valid) (hy : Y.Valid) :
    Y.IsHom (X ⊞ Y) fun i => (X.obj i).inr (Y.obj i) where
  on i := ⟨rfl, rfl⟩
  comm e := by rwₒ [arr_plus, plus_inr, hx.tgt, hy.tgt]

theorem Valid.isHom_fst (hx : X.Valid) (hy : Y.Valid) :
    (X ⊞ Y).IsHom X fun i => (X.obj i).fst (Y.obj i) where
  on i := ⟨rfl, rfl⟩
  comm e := by rwₒ [arr_plus, fst_plus, hx.src, hy.src]

theorem Valid.isHom_snd (hx : X.Valid) (hy : Y.Valid) :
    (X ⊞ Y).IsHom Y fun i => (X.obj i).snd (Y.obj i) where
  on i := ⟨rfl, rfl⟩
  comm e := by rwₒ [arr_plus, snd_plus, hx.src, hy.src]

theorem IsHom.pair (hf : Z.IsHom X f) (hg : Z.IsHom Y g)
    (hx : X.Valid) (hy : Y.Valid) : Z.IsHom (X ⊞ Y) fun i => (f i).pair (g i) := by
  simp only [Arr.pair, fun i => (hf.on i).tgt, fun i => (hg.on i).tgt]
  exact ((hx.isHom_inl hy).comp hf).add ((hx.isHom_inr hy).comp hg)

theorem IsHom.copair (hf : X.IsHom Z f) (hg : Y.IsHom Z g)
    (hx : X.Valid) (hy : Y.Valid) : (X ⊞ Y).IsHom Z fun i => (f i).copair (g i) := by
  simp only [Arr.copair, fun i => (hf.on i).src, fun i => (hg.on i).src]
  exact (hf.comp (hx.isHom_fst hy)).add (hg.comp (hx.isHom_snd hy))

theorem IsHom.cancel_mono (hg : Y.IsHom Z g) (hy : Y.Valid) (m : ∀ i, (g i).Mono)
    (t : ∀ i, f i :ₒ X.obj i ⟶ Y.obj i) (h : X.IsHom Z fun i => g i ⊚ f i) :
    X.IsHom Y f where
  on := t
  comm e := by
    have := hg.on
    refine (m (N.tgt e)).cancel (by wt) (by wt) ?_
    rw [← comp_assoc, h.comm, ← comp_assoc, ← hg.comm, comp_assoc]

theorem IsHom.cancel_epi (hf : X.IsHom Y f) (hy : Y.Valid) (m : ∀ i, (f i).Epi)
    (t : ∀ i, g i :ₒ Y.obj i ⟶ Z.obj i) (h : X.IsHom Z fun i => g i ⊚ f i) :
    Y.IsHom Z g where
  on := t
  comm e := by
    have := hf.on
    refine (m (N.src e)).cancel (by wt) (by wt) ?_
    rw [comp_assoc, ← hf.comm, ← comp_assoc, h.comm, comp_assoc]

theorem IsHom.inv (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid) (m : ∀ i, (f i).Iso) :
    Y.IsHom X fun i => (f i).inv := by
  have t := hf.on
  refine hf.cancel_mono hx (fun i => (m i).1) (fun _ => by wt) ?_
  simp only [fun i => (m i).comp_inv, fun i => (t i).tgt]
  exact hy.isHom_id

theorem valid_conj (X : C.Table N) (f) : (X.conj f).Valid := by
  intro e
  rw [arr_conj, obj_conj, obj_conj]
  wt

theorem IsHom.into (hf : X.IsHom Z f) (hg : Y.IsHom Z g) (hy : Y.Valid)
    (m : ∀ i, (g i).Mono) (h : ∀ i, (f i).im ≤ (g i).im) :
    X.IsHom Y fun i => (f i).into (g i) := by
  have := hf.on
  have := hg.on
  refine hg.cancel_mono hy m (fun _ => by wt) ?_
  simpa only [fun i => comp_into (m i) (by wt) (h i)]

theorem IsHom.outOf (hg : X.IsHom Z g) (hf : X.IsHom Y f) (hy : Y.Valid)
    (m : ∀ i, (f i).Epi) (h : ∀ i, (f i).ker ≤ (g i).ker) :
    Y.IsHom Z fun i => (g i).outOf (f i) := by
  have := hf.on
  have := hg.on
  refine hf.cancel_epi hy m (fun _ => by wt) ?_
  simpa only [fun i => outOf_comp (m i) (by wt) (h i)]

theorem IsHom.ext_mono (hf : X.IsHom Z f) (hf' : Y.IsHom Z f)
    (hx : X.Valid) (hy : Y.Valid) (m : ∀ i, (f i).Mono) : X = Y := by
  apply ext_obj (fun i => (hf.on i).src.symm.trans (hf'.on i).src)
  intro e
  exact (m _).cancel ((hx.tgt e).trans (hf.on _).src.symm)
    ((hy.tgt e).trans (hf'.on _).src.symm)
    ((hf.comm e).trans (hf'.comm e).symm)

theorem IsHom.ext_epi (hf : Z.IsHom X f) (hf' : Z.IsHom Y f)
    (hx : X.Valid) (hy : Y.Valid) (m : ∀ i, (f i).Epi) : X = Y := by
  apply ext_obj (fun i => (hf.on i).tgt.symm.trans (hf'.on i).tgt)
  intro e
  exact (m _).cancel ((hf.on _).tgt.trans (hx.src e).symm)
    ((hf'.on _).tgt.trans (hy.src e).symm)
    ((hf.comm e).symm.trans (hf'.comm e))

theorem Valid.isHom_conj (hx : X.Valid)
    (t : ∀ i, (f i).src = X.obj i) (m : ∀ i, (f i).Iso) : X.IsHom (X.conj f) f where
  on i := ⟨t i, rfl⟩
  comm e := by rwₒ [arr_conj, comp_assoc, comp_assoc, (m _).inv_comp, comp_id]

theorem IsHom.conj (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid)
    (m : ∀ i, (f i).Iso) : X.conj f = Y :=
  (hx.isHom_conj (fun i => (hf.on i).src) m).ext_epi hf (valid_conj X f) hy (fun i => (m i).2)

/-! ## Diagram cuts -/

theorem isCut_bot (X : C.Table N) : X.IsCut fun _ => ⊥ :=
  ⟨fun _ => bot_le, fun e => by rw [map_bot]⟩

theorem Valid.isCut_full (hx : X.Valid) : X.IsCut fun i => (X.obj i).full where
  le _ := le_rfl
  stable _ := by wt

theorem IsCut.inf (hu : X.IsCut U) (hv : X.IsCut V) :
    X.IsCut fun i => U i ⊓ V i where
  le i := inf_le_left.trans (hu.le i)
  stable e := le_inf (((X.arr e).map_mono inf_le_left).trans (hu.stable e))
                      (((X.arr e).map_mono inf_le_right).trans (hv.stable e))

theorem IsCut.sup (hu : X.IsCut U) (hv : X.IsCut V) :
    X.IsCut fun i => U i ⊔ V i where
  le i := sup_le (hu.le i) (hv.le i)
  stable e := by rw [map_sup]; exact sup_le_sup (hu.stable e) (hv.stable e)

theorem IsCut.map (hu : X.IsCut U) (hf : X.IsHom Y f) :
    Y.IsCut fun i => (f i).map (U i) where
  le i := by have := hf.on i; wt
  stable e := by
    rw [← map_comp, ← hf.comm, map_comp]
    exact (f _).map_mono (hu.stable e)

theorem IsCut.comap (hu : Y.IsCut U) (hf : X.IsHom Y f) (hx : X.Valid) :
    X.IsCut fun i => (f i).comap (U i) where
  le i := by have := hf.on i; wt
  stable e := by
    have := hf.on
    rwₒ [← map_le_iff_le_comap, ← map_comp, hf.comm, map_comp, map_comap]
    exact le_trans ((Y.arr e).map_mono inf_le_right) (hu.stable e)

theorem IsHom.isCut_ker (hf : X.IsHom Y f) (hx : X.Valid) :
    X.IsCut fun i => (f i).ker :=
  (isCut_bot _).comap hf hx

theorem IsHom.isCut_im (hf : X.IsHom Y f) :
    Y.IsCut fun i => (f i).im where
  le i := by have := hf.on i; wt
  stable e := by rw [← im_comp, ← hf.comm, im_comp]; exact map_le_im ..

section
variable [C.Reg]

theorem Valid.sub (hx : X.Valid) (U : N.V → C.Cut) :
    (X.sub U).Valid := fun e => (hx e).subMap _ _

theorem IsCut.isHom_incl (hu : X.IsCut U) (hx : X.Valid) :
    (X.sub U).IsHom X (X.incl U) where
  on i := by rw [incl_apply, obj_sub]; wt
  comm e := (hx e).incl_subMap (hu.stable e)

theorem IsHom.subMap (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid)
    (hu : X.IsCut U) (hv : Y.IsCut V) (h : ∀ i, (f i).map (U i) ≤ V i) :
    (X.sub U).IsHom (Y.sub V) fun i => (f i).subMap (U i) (V i) := by
  refine (hv.isHom_incl hy).cancel_mono (hy.sub _) (fun _ => mono_incl ..)
    (fun i => (hf.on i).subMap _ _) ?_
  simp only [incl_apply, fun i => (hf.on i).incl_subMap (h i)]
  exact hf.comp (hu.isHom_incl hx)

end

section
variable [C.Coker]

theorem Valid.quot (hx : X.Valid) (U : N.V → C.Cut) :
    (X.quot U).Valid := fun e => (hx e).quotMap _ _

theorem IsCut.isHom_proj (hu : X.IsCut U) (hx : X.Valid) :
    X.IsHom (X.quot U) (X.proj U) where
  on i := by rw [proj_apply, obj_quot]; wt
  comm e := ((hx e).quotMap_proj (hu.stable e)).symm

theorem IsHom.quotMap (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid)
    (hu : X.IsCut U) (hv : Y.IsCut V) (h : ∀ i, (f i).map (U i) ≤ V i) :
    (X.quot U).IsHom (Y.quot V) fun i => (f i).quotMap (U i) (V i) := by
  refine (hu.isHom_proj hx).cancel_epi (hx.quot _) (fun _ => epi_proj ..)
    (fun i => (hf.on i).quotMap _ _) ?_
  simp only [proj_apply, fun i => (hf.on i).quotMap_proj (h i)]
  exact (hv.isHom_proj hy).comp hf

end

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
