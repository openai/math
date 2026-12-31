module

public import OAI.NumberTheory.Langlands.BUP.Map
public import OAI.NumberTheory.Langlands.BUP.Assemble

/-! # Assembly of bulk-preserving arrows -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.BUP

open CategoryTheory Limits Filter DG

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {C : I → DGCat.{0}} {D : J → DGCat.{0}}
variable [∀ i, Stable (C i)] [∀ j, Stable (D j)]
variable (K : BUP U C) (L : BUP V D)
variable {X Y : DGCat.{0}}

omit [∀ i, Stable (C i)] in
theorem small_ext {f g : X ⟶ K.pre} (h : ∀ i, f ≫ K.small i = g ≫ K.small i) : f = g := by
  induction f using DMap.ind with | _ f =>
  induction g using DMap.ind with | _ g =>
  simp only [small,Strict.arr, ← DMap.mk_comp,Strict.enh_comp,DMap.mk_eq] at h
  exact DMap.mk_eq.mpr (K.iso_exists (fun i => (h i).some)).nonempty

omit [∀ i, Stable (C i)] in
theorem assemble_small (f : ∀ i, Enh X (C i))
    (h : ∀ x, K.Bulk (fun i => (f i).ob x)) (i) :
    DMap.mk (K.assemble f h) ≫ K.small i = DMap.mk (f i) := by
  rw [small, Strict.arr, ← DMap.mk_comp, Strict.enh_comp]
  exact congrArg DMap.mk (K.assemble_proj f h i)

theorem assemble_exec (f : ∀ i, Enh X (C i)) (h : ∀ x, K.Bulk (fun i => (f i).ob x)) :
    K.Exec (fun i => DMap.mk (f i)) (DMap.mk (K.q.comp (K.assemble f h))) :=
  ⟨_, K.assemble_small f h,rfl⟩

variable {K L}

theorem Exec.unique {f : ∀ i, X ⟶ C i} {F G}
    (a : K.Exec f F) (b : K.Exec f G) : F = G := by
  obtain ⟨x,h,rfl⟩ := a
  obtain ⟨y,t,rfl⟩ := b
  rw [K.small_ext (f := x) (g := y) (by simp [h,t])]


theorem Exec.roll_eq {f : ∀ i, X ⟶ C i} {F} (a : K.Exec f F) : K.roll f = F :=
  a.unique (Classical.epsilon_spec ⟨F,a⟩) |>.symm

theorem exec_roll (K : BUP U C) (f : ∀ i, X ⟶ C i) (h : ∀ x, K.Bulk (fun i => (f i).obj x)) :
    K.Exec f (K.roll f) := by
  have a := K.assemble_exec (fun i => (f i).rep) h
  simp only [DMap.mk_rep] at a
  rw [a.roll_eq]
  exact a

namespace Valid

theorem promote_cancel [Stable X] (v : K.Valid) {f g : K.cat ⟶ X}
    (h : K.promote ≫ f = K.promote ≫ g) : f = g := by
  induction f using DMap.ind
  induction g using DMap.ind
  rw [promote, ← DMap.mk_comp, ← DMap.mk_comp, DMap.mk_eq] at h
  let := v.verdier.full X
  let := v.verdier.faithful X
  exact DMap.mk_eq.mpr ⟨(K.q.pre X).h.preimageIso h.some⟩

theorem flow_eq (v : K.Valid) {f : ∀ j, K.pre ⟶ D j} {F}
    (e : L.Exec f (K.promote ≫ F)) : K.flow L f = F :=
  v.promote_cancel (e.unique
    (Classical.epsilon_spec (show ∃ G, L.Exec f (K.promote ≫ G) from ⟨F,e⟩))).symm


theorem send_eq (v : K.Valid) {p : J → I} {f : ∀ j, C (p j) ⟶ D j} {F}
    (e : K.Via L p f F) : K.send L p f = F :=
  v.flow_eq e

theorem flow_enh (v : K.Valid) (w : L.Valid)
    (f : ∀ j, Enh K.pre (D j))
    (b : ∀ x, L.Bulk (fun j => (f j).ob x))
    (t : ∀ x, K.kernel x → L.Neg (fun j => (f j).ob x)) :
    L.Exec (fun j => DMap.mk (f j)) (K.promote ≫ K.flow L (fun j => DMap.mk (f j))) := by
  obtain ⟨g,h⟩ := v.verdier.desc (L.q.comp (L.assemble f b))
    (fun x hx => w.verdier.isZero_iff.mpr (t x hx))
  have e : L.Exec (fun j => DMap.mk (f j)) (K.promote ≫ DMap.mk g) := by
    rw [promote, ← DMap.mk_comp, DMap.mk_eq.mpr h]
    exact L.assemble_exec f b
  rw [v.flow_eq e]
  exact e

theorem exec_flow (v : K.Valid) (w : L.Valid)
    (f : ∀ j, K.pre ⟶ D j)
    (b : ∀ x, L.Bulk (fun j => (f j).obj x))
    (t : ∀ x, K.kernel x → L.Neg (fun j => (f j).obj x)) :
    L.Exec f (K.promote ≫ K.flow L f) := by
  simpa only [DMap.mk_rep] using v.flow_enh w (fun j => (f j).rep) b t

end Valid


theorem Admits.via {p : J → I} {f : ∀ j, C (p j) ⟶ D j}
    (a : K.Admits L p f) (v : K.Valid) (w : L.Valid) :
    K.Via L p f (K.send L p f) := by
  have h := v.flow_enh w (fun j => (f j).rep.comp (K.eval (p j)).enh)
    (fun x => a.bulk _ x.2) (fun x => a.neg _ x.2)
  simp only [DMap.mk_comp,DMap.mk_rep] at h
  exact h

theorem Exec.compute {f : ∀ i, Enh X (C i)} {F : Enh X K.cat}
    (a : K.Exec (fun i => DMap.mk (f i)) (DMap.mk F))
    (h : ∀ x, K.Bulk (fun i => (f i).ob x)) :
    Nonempty (F ≅ K.q.comp (K.assemble f h)) :=
  DMap.mk_eq.mp (a.unique (K.assemble_exec f h))


/-- Object computation on any represented family. -/
theorem Exec.obj {f : ∀ i, X ⟶ C i} {F : X ⟶ K.cat}
    (a : K.Exec f F) (x) (y : K.pre.Obj) (h : ∀ i, Nonempty ((f i).obj x ≅ y.1 i)) :
    Nonempty (F.obj x ≅ K.ob y) := by
  obtain ⟨g,t,rfl⟩ := a
  have e (i) : Nonempty ((g.obj x).1 i ≅ y.1 i) := by
    have hi := h i
    rw [← t] at hi
    exact ⟨(((K.eval i).hArr).app (g.obj x)).symm ≪≫ (DMap.objComp g _ x).symm ≪≫
      hi.some⟩
  let j := DGCat.piIso (X := (g.obj x).1) (Y := y.1) (fun i => (e i).some)
  let j' : g.obj x ≅ y := ⟨j.hom,j.inv,j.hom_inv_id,j.inv_hom_id⟩
  exact ⟨DMap.objComp g _ x ≪≫ DMap.objMk K.q _ ≪≫ K.q.h.mapIso j'⟩

theorem Via.obj {p : J → I} {f : ∀ j, C (p j) ⟶ D j} {F}
    (a : K.Via L p f F) (x : K.pre.Obj) (y : L.pre.Obj)
    (h : ∀ j, Nonempty ((f j).obj (x.1 (p j)) ≅ y.1 j)) :
    Nonempty (F.obj (K.ob x) ≅ L.ob y) := by
  refine ⟨(F.h.mapIso (DMap.objMk K.q x)).symm ≪≫ (DMap.objComp K.promote F x).symm ≪≫
    (Exec.obj a x y (fun j => ?_)).some⟩
  exact ⟨DMap.objComp (K.small (p j)) (f j) x ≪≫
    (f j).h.mapIso (((K.eval (p j)).hArr).app x) ≪≫ (h j).some⟩

end OAI.NumberTheory.Langlands.BUP
