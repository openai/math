module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym

/-!
# Applying functors to diagrams

`hx.map F` transports validity.
`hf.map F hx hy` transports morphisms (total F).
`hu.image F hx` transports stable cuts (total PP F).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C D : Sheet} {N : Net} (F : C.Map D) {X Y : C.Table N}
    {f : N.V → C.Arr} {U : N.V → C.Cut}

namespace Table

theorem Valid.map (hx : X.Valid) : (F.table X).Valid :=
  fun e => F.arr_on (hx e)

theorem IsHom.mapOn (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid)
    (dx : ∀ i, F.Dom (X.obj i)) (dy : ∀ i, F.Dom (Y.obj i)) :
    (F.table X).IsHom (F.table Y) fun i => F.arr (f i) where
  on i := F.arr_on (hf.on i)
  comm e := by
    have := hf.on
    rwₒ [F.arr_table, F.arr_table, ← F.arr_comp, ← F.arr_comp, hf.comm]

theorem IsHom.map [F.Total] (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid) :
    (F.table X).IsHom (F.table Y) fun i => F.arr (f i) :=
  hf.mapOn F hx hy (fun _ => F.dom_all _) (fun _ => F.dom_all _)

theorem IsCut.imageOn [F.PP] (hu : X.IsCut U) (hx : X.Valid)
    (dx : ∀ i, F.Dom (X.obj i)) :
    (F.table X).IsCut fun i => F.cut (U i) where
  le i := F.cut_le_full (dx i) (hu.le i)
  stable e := by
    have := hu.le
    rwₒ [F.arr_table, ← F.cut_map]
    exact F.cut_mono (hu.stable e)

theorem IsCut.image [F.PP] [F.Total] (hu : X.IsCut U) (hx : X.Valid) :
    (F.table X).IsCut fun i => F.cut (U i) :=
  hu.imageOn F hx (fun _ => F.dom_all _)

end Table

namespace Map

theorem comp_table {E : Sheet} (G : D.Map E) (X : C.Table N) :
    (G.comp F).table X = G.table (F.table X) := rfl

theorem table_zero [F.StrictAdd] : F.table (0 : C.Table N) = 0 := by
  apply Table.ext_obj
  · intro; exact F.ob_zero
  · intro; rw [arr_table, Table.arr_zero, Table.arr_zero, F.arr_id F.dom_zero, F.ob_zero]

theorem table_plus [F.StrictAdd] [F.Total] (X Y : C.Table N) :
    F.table (X ⊞ Y) = F.table X ⊞ F.table Y := by
  apply Table.ext_obj
  · intro; exact F.ob_plus (F.dom_all _) (F.dom_all _)
  · intro; exact F.arr_plus (by wt) (by wt) (by wt) (by wt)

theorem isHom_of_table [F.Faithful] [F.Total] (hx : X.Valid) (hy : Y.Valid)
    (on : ∀ i, f i :ₒ X.obj i ⟶ Y.obj i)
    (h : (F.table X).IsHom (F.table Y) fun i => F.arr (f i)) :
    X.IsHom Y f where
  on := on
  comm e := by
    refine Faithful.inj (F := F) (by wt) (by wt) (by wt) ?_
    rwₒ [F.arr_comp, F.arr_comp]
    exact h.comm e

theorem exists_isHom [F.Full] [F.Faithful] [F.Total] (hx : X.Valid) (hy : Y.Valid)
    {g} (h : (F.table X).IsHom (F.table Y) g) :
    ∃ f, X.IsHom Y f ∧ ∀ i, F.arr (f i) = g i := by
  choose f hf e using fun i => Full.surj _ _ (F.dom_all _) (F.dom_all _) _ (h.on i)
  exact ⟨f, F.isHom_of_table hx hy hf (by simp only [e]; exact h), e⟩

theorem Trans.isHomOn {F G : C.Map D} (η : F.Trans G) (hx : X.Valid)
    (dx : ∀ i, F.Dom (X.obj i)) :
    (F.table X).IsHom (G.table X) fun i => η.app (X.obj i) where
  on i := η.on _
  comm e := by rw [← hx.src, ← hx.tgt]; exact (η.natural' _ (by wt) (by wt)).symm

theorem Trans.isHom {F G : C.Map D} [F.Total] (η : F.Trans G) (hx : X.Valid) :
    (F.table X).IsHom (G.table X) fun i => η.app (X.obj i) :=
  η.isHomOn hx (fun _ => F.dom_all _)

theorem table_sub [F.Total] [F.PP] [C.Reg] [D.Reg] [F.StrictSub]
    (hx : X.Valid) (hu : X.IsCut U) :
    F.table (X.sub U) = (F.table X).sub (fun i => F.cut (U i)) := by
  have h := (hu.isHom_incl hx).map F (hx.sub _) hx
  simp only [Table.incl_apply,
    fun i => StrictSub.incl _ _ (F.dom_all _) (F.dom_all _) (hu.le i)] at h
  exact h.ext_mono ((hu.image F hx).isHom_incl (hx.map F))
    ((hx.sub _).map F) ((hx.map F).sub _) (fun _ => Ob.mono_incl ..)

theorem table_quot [F.Total] [F.PP] [C.Coker] [D.Coker] [F.StrictQuot]
    (hx : X.Valid) (hu : X.IsCut U) :
    F.table (X.quot U) = (F.table X).quot (fun i => F.cut (U i)) := by
  have h := (hu.isHom_proj hx).map F hx (hx.quot _)
  simp only [Table.proj_apply,
    fun i => StrictQuot.proj _ _ (F.dom_all _) (F.dom_all _) (hu.le i)] at h
  exact h.ext_epi ((hu.image F hx).isHom_proj (hx.map F))
    ((hx.quot _).map F) ((hx.map F).quot _) (fun _ => Ob.epi_proj ..)

section
variable [C.Tensor] [D.Tensor] [F.Sym] [F.Total]

theorem isHom_split_right (hx : X.Valid) (A : C.Ob) :
    (F.table (X.right A)).IsHom ((F.table X).right (F.ob A))
      fun i => F.split (X.obj i) A where
  on i := F.splits.split_on ..
  comm e := by
    rw [arr_table, Table.arr_right, Table.arr_right, arr_table, ← hx.src, ← hx.tgt,
      ← F.arr_id (F.dom_all A)]
    exact (Sym.natural _ A.id (F.dom_all _) (by wt) (by wt) (by wt)).symm

theorem isHom_split_left (hx : X.Valid) (A : C.Ob) :
    (F.table (X.left A)).IsHom ((F.table X).left (F.ob A))
      fun i => F.split A (X.obj i) where
  on i := F.splits.split_on ..
  comm e := by
    rw [arr_table, Table.arr_left, Table.arr_left, arr_table, ← hx.src, ← hx.tgt,
      ← F.arr_id (F.dom_all A)]
    exact (Sym.natural A.id _ (F.dom_all _) (by wt) (by wt) (by wt)).symm

variable [F.StrictMul]

private theorem ob_prod (A B : C.Ob) : F.ob (A * B) = F.ob A * F.ob B :=
  (F.splits.split_on A B).src.symm.trans
    (congrArg Arr.src (StrictMul.split_id A B (F.dom_all _) (by wt)))

private theorem arr_prod (a b : C.Arr) : F.arr (a * b) = F.arr a * F.arr b := by
  have h : F.arr a * F.arr b ⊚ F.split a.src b.src =
      F.split a.tgt b.tgt ⊚ F.arr (a * b) :=
    Sym.natural _ _ (by wt) (by wt) (by wt) (by wt)
  rwₒ [StrictMul.split_id, Arr.comp_id, StrictMul.split_id, ← ob_prod, Arr.id_comp] at h
  exact h.symm

theorem table_right (X : C.Table N) (A : C.Ob) :
    F.table (X.right A) = (F.table X).right (F.ob A) := by
  apply Table.ext_obj
  · intro; exact ob_prod ..
  · intro; rwₒ [arr_table, Table.arr_right, Table.arr_right, arr_prod, arr_table, F.arr_id]

theorem table_left (X : C.Table N) (A : C.Ob) :
    F.table (X.left A) = (F.table X).left (F.ob A) := by
  apply Table.ext_obj
  · intro; exact ob_prod ..
  · intro; rwₒ [arr_table, Table.arr_left, Table.arr_left, arr_prod, arr_table, F.arr_id]

end
end Map
end OAI.NumberTheory.BSD.RADCOM.Sheet
