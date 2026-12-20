module

public import OAI.NumberTheory.BSD.Cat.LinkPre
public import OAI.NumberTheory.BSD.C09.Chart.Column

/-!
# Sheets and additive functors

Transport a sheet along an additive functor, using a plain copower
(`Link.copy`) or any sheet with a bijection of indices (`Link.sheet`).
Links preserve coordinate projections, which also characterizes them;
this file records some resulting coherence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

open BSD Obj
variable {C D E : Stage} {F : AddFun C D} {K : AddFun D E}
variable {X Y : C.Obj} {x y : D.Obj}
variable (l : F.Link X x)
variable (s : Sheet X) (t : Sheet x) (e : s.idx ≃ t.idx)

def copy : F.Link s.obj (D.copies s.idx x) :=
  (pi (fun _ : s.idx => l)).pre s.repr

def sheet : F.Link s.obj t.obj :=
  (l.copy s).relink ((Sheet.copies x s.idx).perm t e)

theorem rel_copy_coord (i : s.idx) :
    (l.copy s).relHom l (s.coord i) (eval _ i) :=
  (rel_eval (fun _ : s.idx => l) i).comp (rel_pre _ s.repr).hom

/-- Coordinates preserved, pulling an index back across the equivalence. -/
theorem rel_sheet_coord_symm (i : t.idx) :
    (l.sheet s t e).relHom l (s.coord (e.symm i)) (t.coord i) := by
  refine (relHom_iff_apply ..).mpr fun a => ?_
  rw [(l.rel_copy_coord s (e.symm i)).apply]
  exact (Sheet.coord_perm (.copies x s.idx) t e i ((l.copy s).iso a)).symm

theorem rel_sheet_coord (i : s.idx) :
    (l.sheet s t e).relHom l (s.coord i) (t.coord (e i)) := by
  simpa only [Equiv.symm_apply_apply] using l.rel_sheet_coord_symm s t e (e i)

theorem eq_copy {k : F.Link s.obj (D.copies s.idx x)}
    (h : ∀ i, k.relHom l (s.coord i) (eval _ i)) : k = l.copy s := by
  refine Link.ext (Iso.ext fun a => funext fun i => ?_)
  exact ((h i).apply a).symm.trans ((l.rel_copy_coord s i).apply a)

/-- Coordinates determine the link. -/
theorem eq_sheet {k : F.Link s.obj t.obj}
    (h : ∀ i, k.relHom l (s.coord i) (t.coord (e i))) : k = l.sheet s t e := by
  refine Link.ext (Iso.ext fun a => t.coord_ext fun j => ?_)
  obtain ⟨i,rfl⟩ := e.surjective j
  exact ((h i).apply a).symm.trans ((l.rel_sheet_coord s t e i).apply a)

theorem eq_sheet_symm {k : F.Link s.obj t.obj}
    (h : ∀ i, k.relHom l (s.coord (e.symm i)) (t.coord i)) : k = l.sheet s t e := by
  refine eq_sheet l s t e fun i => ?_
  simpa only [Equiv.symm_apply_apply] using h (e i)

theorem sheet_copy :
    l.sheet s (.copies _ s.idx) (.refl _) = l.copy s :=
  l.eq_copy s (fun _ => rel_sheet_coord ..)

theorem copy_copies (ι : Type) [Finite ι] :
    l.copy (.copies _ ι) = pi (fun _ : ι => l) := pre_refl _

theorem sheet_one :
    l.sheet (.one X) (.one x) (.refl _) = l := by
  refine (l.eq_sheet _ _ _ (fun i => ?_)).symm
  have key {G : Stage} (Z : G.Obj) : (Sheet.one Z).coord i = Z.id :=
    Hom.ext (fun _ => Sheet.coord_one i _)
  rw [Equiv.refl_apply, key, key]
  exact l.rel_id

theorem comp_sheet {z : E.Obj} (k : K.Link x z)
    (u : Sheet z) (e' : t.idx ≃ u.idx) :
    (k.sheet t u e').comp (l.sheet s t e) = (k.comp l).sheet s u (e.trans e') :=
  eq_sheet _ _ _ _ fun i => (l.rel_sheet_coord s t e i).trans (k.rel_sheet_coord ..)

theorem comp_copy {z : E.Obj} (k : K.Link x z) :
    (pi (fun _ : s.idx => k)).comp (l.copy s) = (k.comp l).copy s :=
  eq_copy _ _ fun i => (l.rel_copy_coord s i).trans (rel_eval ..)

theorem rel_to_sheet (m : F.Link Y y) {a : Y ⟶ₒ s.obj} {b : y ⟶ₒ t.obj}
    (h : ∀ i, m.relHom l (s.coord (e.symm i) ∘ₒ a) (t.coord i ∘ₒ b)) :
    m.relHom (l.sheet s t e) a b :=
  Hom.ext fun w => t.coord_ext fun i => DFunLike.congr_fun
    (((l.rel_sheet_coord_symm s t e i).comp (m.rel_map _ a)).unique (h i)) w

theorem rel_sheet_perm (s' : Sheet X) (t' : Sheet x) (e' : s'.idx ≃ t'.idx)
    (p : s.idx ≃ s'.idx) (q : t.idx ≃ t'.idx) (h : ∀ i, e' (p i) = q (e i)) :
    (l.sheet s t e).relIso (l.sheet s' t' e') (s.perm s' p) (t.perm t' q) := by
  refine rel_to_sheet _ _ _ _ _ (fun i => ?_)
  obtain ⟨i,rfl⟩ := (p.trans e').surjective i
  have key {G : Stage} {Z : G.Obj} (u v : Sheet Z) (r : u.idx ≃ v.idx) (j) :
      v.coord j ∘ₒ (u.perm v r).hom = u.coord (r.symm j) :=
    Hom.ext (Sheet.coord_perm _ _ _ _)
  rw [key, key, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h,
    Equiv.symm_apply_apply]
  exact l.rel_sheet_coord _ _ _ _

theorem rel_copy_perm (s' : Sheet X) (p : s.idx ≃ s'.idx) :
    (l.copy s).relIso (l.copy s') (s.perm s' p) (x.copiesEquiv p) := by
  rw [← sheet_copy, ← sheet_copy]
  let t := Sheet.copies x s.idx
  let t' := Sheet.copies x s'.idx
  have h : t.perm t' p = x.copiesEquiv p := t.perm_eq t' _ _ (by intros; rfl)
  exact h ▸ rel_sheet_perm l s t (.refl _) s' t' (.refl _) p p (by intros; rfl)

theorem sheet_pair (s' : Sheet X) (t' : Sheet x) (e' : s'.idx ≃ t'.idx) :
    l.sheet (s.pair s') (t.pair t') (e.sumCongr e') =
      (l.sheet s t e).prod (l.sheet s' t' e') := by
  refine (eq_sheet l (s.pair s') (t.pair t') (.sumCongr e e')
    (k := (l.sheet s t e).prod (l.sheet s' t' e')) ?_).symm
  rintro (i | i)
  · have key {G : Stage} {Z : G.Obj} (u v : Sheet Z) (j) :
        (u.pair v).coord (.inl j) = u.coord j ∘ₒ fst _ _ :=
      Hom.ext (Sheet.coord_pair_inl _ _ _)
    rw [Equiv.sumCongr_apply, Sum.map_inl, key, key]
    exact (l.rel_sheet_coord s t e i).comp (rel_fst ..)
  · have key {G : Stage} {Z : G.Obj} (u v : Sheet Z) (j) :
        (u.pair v).coord (.inr j) = v.coord j ∘ₒ snd _ _ :=
      Hom.ext (Sheet.coord_pair_inr _ _ _)
    rw [Equiv.sumCongr_apply, Sum.map_inr, key, key]
    exact (l.rel_sheet_coord s' t' e' i).comp (rel_snd ..)

theorem relIso.sheet_along {l : F.Link X x} {m : F.Link Y y}
    {a : X ≅ₒ Y} {b : x ≅ₒ y} (h : l.relIso m a b) :
    m.sheet (s.along a) (t.along b) e = l.sheet s t e :=
  (eq_sheet m (s.along a) (t.along b) e (k := l.sheet s t e)
    fun i => h.hom.comp (l.rel_sheet_coord s t e i)).symm

theorem copy_along (m : F.Link Y x) (a : X ≅ₒ Y) :
    m.copy (s.along a) = (m.pre a).copy s :=
  (eq_copy m (s.along a) (k := (m.pre a).copy s)
    fun i => (m.rel_pre a).hom.comp ((m.pre a).rel_copy_coord s i)).symm

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
