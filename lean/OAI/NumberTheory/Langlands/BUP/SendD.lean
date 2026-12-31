module

public import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.DG.Pointwise

/-! # Diagram-valued assembly -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.BUP

open CategoryTheory Limits DG

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} (K : BUP U C)
variable {S T : Shape}

theorem uncurry_reflect_iso {X : DGCat.{0}} {f g : Diag T (S ⤇ X)}
    (h : Nonempty ((uncurry T S X).obj f ≅ (uncurry T S X).obj g)) :
    Nonempty (f ≅ g) := by
  have e : Nonempty (((curry T S X).comp (uncurry T S X)).obj f ≅
      ((curry T S X).comp (uncurry T S X)).obj g) :=
    h.map (curry T S X).h.mapIso
  rw [curry_uncurry] at e
  exact e

theorem uncurry_proj_iso {f g : Diag T (S ⤇ K.pre)} (i)
    (h : Nonempty ((((K.look i).post T)).obj f ≅ ((K.look i).post T).obj g)) :
    Nonempty ((K.look i).obj ((uncurry T S K.pre).obj f) ≅
      (K.look i).obj ((uncurry T S K.pre).obj g)) := by
  rw [look] at h
  rw [look, ← Strict.comp_obj, ← Strict.comp_obj, ← uncurry_post]
  exact h.map (uncurry T S _).h.mapIso

section
variable (f : ∀ i, Diag T (S ⤇ C i))
  (h : ∀ t s, K.Bulk (fun i => ((f i).ob t).ob s))

def assembleD : Diag T (S ⤇ K.pre) :=
  (curry T S K.pre).obj (K.assemble (fun i => (uncurry T S _).obj (f i)) (fun x => h x.1 x.2))


theorem assembleD_ob (t s) :
    (((K.assembleD f h).ob t).ob s) = ⟨fun i => ((f i).ob t).ob s,h t s⟩ := rfl

theorem assembleD_proj (i : I) : ((K.look i).post T).obj (K.assembleD f h) = f i := by
  rw [assembleD, look]
  rw [← Strict.comp_obj, ← curry_post, Strict.comp_obj]
  rw [← look,K.assemble_proj,
    ← Strict.comp_obj,curry_uncurry]
  rfl

end

variable {X : DGCat.{0}}

theorem diag_small (i : I) (S) :
    (K.small i).diag S = (K.look i).arr := DMap.diag_arr ..

theorem after_diag_small (f : Enh X (S ⤇ K.pre)) (i) :
    DMap.mk f ≫ (K.small i).diag S = DMap.mk (((K.look i).post _).obj f) := by
  rw [diag_small,Strict.arr,←DMap.mk_comp,Strict.enh_comp]

theorem diag_small_ext {f g : X ⟶ (S ⤇ K.pre)}
    (h : ∀ i, f ≫ (K.small i).diag S = g ≫ (K.small i).diag S) : f = g := by
  induction f using DMap.ind
  induction g using DMap.ind
  simp only [after_diag_small,DMap.mk_eq] at h
  apply DMap.mk_eq.mpr
  apply uncurry_reflect_iso
  exact (K.iso_exists (fun i => (K.uncurry_proj_iso i (h i)).some)).nonempty


theorem isZeroDiag {X : DGCat.{0}} (d : Diag S X) (h : ∀ s, IsZero (d.ob s)) : IsZero d := by
  have : IsIso (0 : d ⟶ d) := isIso_of_atV _ fun s => by
    rw [(h s).eq_of_src (atV (0 : d ⟶ d) s) (𝟙 _)]
    infer_instance
  exact (IsZero.iff_id_eq_zero d).mpr (by rw [← IsIso.hom_inv_id (0 : d ⟶ d), zero_comp])

variable [∀ i, Stable (C i)] {J : Type} {V : UFrame J} {D : J → DGCat.{0}}
  [∀ j, Stable (D j)] (L : BUP V D)

theorem assembleD_exec (f : ∀ i, Enh X (S ⤇ C i)) (h : ∀ x s, K.Bulk (fun i => ((f i).ob x).ob s)) :
    K.ExecD S (fun i => DMap.mk (f i)) (DMap.mk ((K.q.post S).comp (K.assembleD f h))) :=
  ⟨DMap.mk (K.assembleD f h), fun _ => by rw [after_diag_small,assembleD_proj],
    by rw [promote,DMap.diag_mk,DMap.mk_comp]⟩

variable {K L}

theorem ExecD.unique {f : ∀ i, X ⟶ (S ⤇ C i)} {F G}
    (a : K.ExecD S f F) (b : K.ExecD S f G) : F = G := by
  obtain ⟨x,h,rfl⟩ := a
  obtain ⟨y,t,rfl⟩ := b
  rw [K.diag_small_ext (f := x) (g := y) (by simp [h,t])]


theorem ExecD.rollD_eq {f : ∀ i, X ⟶ (S ⤇ C i)} {F} (a : K.ExecD S f F) : K.rollD S f = F :=
  a.unique (Classical.epsilon_spec ⟨F,a⟩) |>.symm

theorem exec_rollD (K : BUP U C) (f : ∀ i, X ⟶ (S ⤇ C i)) (h : ∀ x s, K.Bulk (fun i => ((f i).obj x).ob s)) :
    K.ExecD S f (K.rollD S f) := by
  have a := K.assembleD_exec (fun i => (f i).rep) h
  simp only [DMap.mk_rep] at a
  rw [a.rollD_eq]
  exact a

namespace Valid

theorem flowD_eq (v : K.Valid) {f : ∀ j, K.pre ⟶ (S ⤇ D j)} {F}
    (e : L.ExecD S f (K.promote ≫ F)) : K.flowD L S f = F :=
  v.promote_cancel (e.unique
    (Classical.epsilon_spec (show ∃ G, L.ExecD S f (K.promote ≫ G) from ⟨F,e⟩))).symm


theorem sendD_eq (v : K.Valid) {p : J → I} {f : ∀ j, C (p j) ⟶ (S ⤇ D j)} {F}
    (e : K.ViaD L S p f F) : K.sendD L S p f = F :=
  v.flowD_eq e

theorem flowD_enh (v : K.Valid) (w : L.Valid)
    (f : ∀ j, Enh K.pre (S ⤇ D j))
    (b : ∀ x s, L.Bulk (fun j => ((f j).ob x).ob s))
    (t : ∀ x, K.kernel x → ∀ s, L.Neg (fun j => ((f j).ob x).ob s)) :
    L.ExecD S (fun j => DMap.mk (f j)) (K.promote ≫ K.flowD L S (fun j => DMap.mk (f j))) := by
  obtain ⟨g,h⟩ := v.verdier.desc ((L.q.post S).comp (L.assembleD f b))
    (fun x hx => isZeroDiag _ (fun s => w.verdier.isZero_iff.mpr (t x hx s)))
  have e : L.ExecD S (fun j => DMap.mk (f j)) (K.promote ≫ DMap.mk g) := by
    rw [promote, ← DMap.mk_comp, DMap.mk_eq.mpr h]
    exact L.assembleD_exec f b
  rw [v.flowD_eq e]
  exact e

theorem exec_flowD (v : K.Valid) (w : L.Valid)
    (f : ∀ j, K.pre ⟶ (S ⤇ D j))
    (b : ∀ x s, L.Bulk (fun j => ((f j).obj x).ob s))
    (t : ∀ x, K.kernel x → ∀ s, L.Neg (fun j => ((f j).obj x).ob s)) :
    L.ExecD S f (K.promote ≫ K.flowD L S f) := by
  simpa only [DMap.mk_rep] using v.flowD_enh w (fun j => (f j).rep) b t

end Valid


theorem AdmitsD.via {p : J → I} {f : ∀ j, C (p j) ⟶ (S ⤇ D j)}
    (a : K.AdmitsD L S p f) (v : K.Valid) (w : L.Valid) :
    K.ViaD L S p f (K.sendD L S p f) := by
  have h := v.flowD_enh w (fun j => (f j).rep.comp (K.eval (p j)).enh)
    (fun x => a.bulk _ x.2) (fun x => a.neg _ x.2)
  simp only [DMap.mk_comp,DMap.mk_rep] at h
  exact h

theorem ExecD.compute {f : ∀ i, Enh X (S ⤇ C i)} {F : Enh X (S ⤇ K.cat)}
    (a : K.ExecD S (fun i => DMap.mk (f i)) (DMap.mk F))
    (h : ∀ x s, K.Bulk (fun i => ((f i).ob x).ob s)) :
    Nonempty (F ≅ (K.q.post S).comp (K.assembleD f h)) :=
  DMap.mk_eq.mp (a.unique (K.assembleD_exec f h))




theorem ExecD.obj {f : ∀ i, X ⟶ (S ⤇ C i)} {F : X ⟶ (S ⤇ K.cat)}
    (a : K.ExecD S f F) (x) (y : Diag S K.pre)
    (h : ∀ i, Nonempty ((f i).obj x ≅ (K.look i).obj y)) :
    Nonempty (F.obj x ≅ K.q.comp y) := by
  obtain ⟨g,t,rfl⟩ := a
  rw [promote,DMap.diag_mk]
  have e (i) : Nonempty ((K.look i).obj (g.obj x) ≅ (K.look i).obj y) := by
    have hi := h i
    rw [← t,diag_small] at hi
    exact ⟨(((K.look i).hArr).app (g.obj x)).symm ≪≫ (DMap.objComp g _ x).symm ≪≫ hi.some⟩
  obtain ⟨j,_⟩ := K.iso_exists fun i => (e i).some
  exact ⟨DMap.objComp g _ x ≪≫ DMap.objMk (K.q.post S) _ ≪≫ (K.q.post S).h.mapIso j⟩

theorem ViaD.obj {p : J → I} {f : ∀ j, C (p j) ⟶ (S ⤇ D j)} {F}
    (a : K.ViaD L S p f F) (x : K.pre.Obj) (y : Diag S L.pre)
    (h : ∀ j, Nonempty ((f j).obj (x.1 (p j)) ≅ (L.look j).obj y)) :
    Nonempty (F.obj (K.ob x) ≅ L.q.comp y) := by
  refine ⟨(F.h.mapIso (DMap.objMk K.q x)).symm ≪≫ (DMap.objComp K.promote F x).symm ≪≫
    (ExecD.obj a x y (fun j => ?_)).some⟩
  exact ⟨DMap.objComp (K.small (p j)) (f j) x ≪≫
    (f j).h.mapIso (((K.eval (p j)).hArr).app x) ≪≫ (h j).some⟩

end OAI.NumberTheory.Langlands.BUP

