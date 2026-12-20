module
public import OAI.NumberTheory.BSD.C06.LexCut.Basic
public import OAI.NumberTheory.BSD.Cat.LinkCoherence
public import OAI.NumberTheory.BSD.C06.Lex.Push

/-!
# Functoriality of cuts

* Acyclicity as pointwise cut image condition. IsLinear for subcut.
* Cut transport along an isomorphism of arguments.
* Precomposition, push, and link operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR
open AG

variable {S T : LexChart} {C D : Stage} {F G : LexMod S C}

namespace Cut

variable (X : F.Cut) {A B : VB S.X}

theorem surjective_iff (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    Function.Surjective (X.sub.map U V f) ↔ (F.map U V f).map (X.obj U) = X.obj V := by
  constructor
  · intro h
    refine le_antisymm (X.map_le U V f) ?_
    intro y hy
    obtain ⟨x,hx⟩ := h ⟨y,hy⟩
    exact ⟨x.1,x.2, congrArg (X.obj V).incl hx⟩
  · intro h y
    have hy : y.1 ∈ X.obj V := y.2
    have hy' : y.1 ∈ (F.map U V f).map (X.obj U) := h.symm ▸ hy
    obtain ⟨x,hx,e⟩ := hy'
    exact ⟨⟨x,hx⟩, Subtype.ext e⟩

theorem map_eq (U V W : S.Obj) (ha : X.Acyclic U.vb)
    {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb} (s : VB.SES f g) :
    (F.map V W g).map (X.obj V) = X.obj W :=
  (X.surjective_iff _ _ _).mp (ha.map_ses U V W s).surjective

theorem acyclic_iff :
    X.Acyclic A ↔ ∀ ⦃B D : VB S.X⦄ ⦃f : A ⟶ᵥ B⦄ ⦃g : B ⟶ᵥ D⦄, VB.SES f g →
      (F.hom g).map (X.on B) = X.on D := by
  constructor
  · intro h B D f g s; exact X.map_eq (.ofVB A) _ _ h s
  · intro h; exact acyclic_of_surj (fun _ _ _ _ s => (X.surjective_iff _ _ _).mpr (h s))

theorem mapIso_cut (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    (F.mapIso U V e).cut (X.obj U) = X.obj V := by
  apply le_antisymm
  · exact X.map_le U V _
  rw [← (F.mapIso U V e).cut.symm_apply_le, Obj.Iso.cut_symm, ← mapIso_symm]
  exact X.map_le V U _

@[simp] theorem homIso_cut (e : A ≃ᵥ B) :
    (F.homIso e).cut (X.on A) = X.on B := X.mapIso_cut _ _ _

@[simp] theorem toVB_cut (U : S.Obj) :
    (F.toVB U).cut (X.obj U) = X.on U.vb := X.mapIso_cut _ _ _

theorem le_obj_iff (Y : F.Cut) (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    X.obj U ≤ Y.obj U ↔ X.obj V ≤ Y.obj V := by
  rw [← (F.mapIso U V e).cut.le_iff_le, mapIso_cut, mapIso_cut]

theorem le_iff_on (Y : F.Cut) :
    X ≤ Y ↔ ∀ A, X.on A ≤ Y.on A :=
  ⟨fun h _ => h _, fun h U => (X.le_obj_iff Y U (.ofVB U.vb) (.refl _)).mpr (h U.vb)⟩

theorem ext_on {X Y : F.Cut} (h : ∀ A, X.on A = Y.on A) : X = Y :=
  le_antisymm ((le_iff_on ..).mpr fun _ => (h _).le) ((le_iff_on ..).mpr fun _ => (h _).ge)

theorem len_obj (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    len (X.obj U) = len (X.obj V) :=
  by rw [← (F.mapIso U V e).len_cut, mapIso_cut]

theorem isLinear {K : Type} [CommRing K] [Over K S.X] {s : C.Scalars K}
    (h : F.IsLinear s) : X.sub.IsLinear s where
  map_smul U V a f := by
    refine Obj.Hom.ext fun x => X.incl_injective V ?_
    rw [X.incl.naturality_apply, h.map_smul, s.act_apply, s.act_apply, s.comm_apply,
      X.incl.naturality_apply]

end Cut

section pre

variable (R : LexChart.Pre T S)

namespace Cut

/-- Precomposition of a cut, strict pointwise and on the associated subfunctor. -/
@[implicit_reducible] def pre (X : F.Cut) : (F.pre R).Cut where
  obj U := X.obj (R.obj U)
  le_comap U V f := X.le_comap _ _ (R.map U V f)
  comap_eq_ses U V W _ _ s := X.comap_eq_ses _ _ (R.map_ses U V (.ofVB W) s)

variable (X : F.Cut)

theorem pre_obj (U : T.Obj) : (X.pre R).obj U = X.obj (R.obj U) := rfl

theorem pre_sub : (X.pre R).sub = X.sub.pre R := rfl

theorem pre_incl : (X.pre R).incl = X.incl.pre R := rfl

theorem pre_acyclic (U : T.Obj) (h : X.Acyclic (R.obj U).vb) :
    (X.pre R).Acyclic U.vb := h.pre U

theorem pre_exact (h : X.Exact) : (X.pre R).Exact := h.pre R

@[gcongr] theorem pre_mono : Monotone (pre R (F := F)) := fun _ _ h U => h (R.obj U)

@[simp] theorem top_pre : (⊤ : F.Cut).pre R = ⊤ := Cut.ext fun _ => rfl

@[simp] theorem bot_pre : (⊥ : F.Cut).pre R = ⊥ := Cut.ext fun _ => rfl

theorem inf_pre (Y : F.Cut) : (X ⊓ Y).pre R = X.pre R ⊓ Y.pre R := Cut.ext fun _ => rfl

theorem iInf_pre [C.Full] {ι : Sort*} (X : ι → F.Cut) :
    (⨅ i, X i).pre R = ⨅ i, (X i).pre R := by
  apply Cut.ext; intro U; rw [pre_obj, iInf_obj, iInf_obj]; rfl

end Cut

namespace Hom

variable (p : F.Hom G)

theorem comap_pre (Y : G.Cut) :
    (p.comap Y).pre R = (p.pre R).comap (Y.pre R) := Cut.ext fun _ => rfl

theorem ker_pre : p.ker.pre R = (p.pre R).ker := Cut.ext fun _ => rfl

theorem mapInj_pre (hp) (X : F.Cut) :
    (p.mapInj hp X).pre R = (p.pre R).mapInj (fun U => hp (R.obj U)) (X.pre R) :=
  Cut.ext fun _ => rfl

theorem le_map_pre [C.Full] (X : F.Cut) :
    (p.pre R).map (X.pre R) ≤ (p.map X).pre R := by
  rw [gc, ← comap_pre]; exact Cut.pre_mono R (p.gc.le_u_l X)

end Hom

theorem Iso.cut_pre (e : F.Iso G) (X : F.Cut) :
    (e.cut X).pre R = (e.pre R).cut (X.pre R) :=
  Cut.ext fun _ => rfl

variable {P : AddFun C D} [P.LExact] {F' : LexMod S D}

theorem Cut.push_pre (X : F.Cut) :
    (X.push P).pre R = (X.pre R).push P := Cut.ext fun _ => rfl

theorem Link.sendCut_pre (l : Link P F F') (X : F.Cut) :
    (l.sendCut X).pre R = (l.pre R).sendCut (X.pre R) :=
  Cut.ext fun _ => rfl

@[xfer] theorem Link.relCut.pre {l : Link P F F'} {X : F.Cut} {X' : F'.Cut}
    (h : l.relCut X X') : (l.pre R).relCut (X.pre R) (X'.pre R) :=
  (Link.sendCut_pre R l X).symm.trans (congrArg (Cut.pre R) h.eq)

end pre

namespace Cut

variable (X : F.Cut)

@[implicit_reducible] def twist (L : Line S.X) : (F.twist L).Cut := X.pre (.twist ..)

@[implicit_reducible] def pull (T : LexChart) (f : AG.Hom S.X T.X) : (F.pull T f).Cut :=
  X.pre (.pull T S f)

theorem preMap {R Q : LexChart.Pre T S} (p : R.Hom Q) :
    X.pre R ≤ (F.preMap p).comap (X.pre Q) :=
  fun _ => X.le_comap _ _ _

theorem preIso {R Q : LexChart.Pre T S} (e : R.Iso Q) :
    (F.preIso e).cut (X.pre R) = X.pre Q :=
  Cut.ext fun _ => X.mapIso_cut _ _ _

end Cut

/-! ## Links -/

variable {P : AddFun C D} [P.LExact] {F' G' : LexMod S D}

namespace Link

variable {l : Link P F F'} {m : Link P G G'}
variable {X Z : F.Cut} {Y : G.Cut} {X' Z' : F'.Cut} {Y' : G'.Cut}

@[xfer] theorem rel_top (l : Link P F F') : l.relCut ⊤ ⊤ :=
  l.relCut_iff.mpr fun _ => (l.link _).rel_top

@[xfer] theorem rel_bot (l : Link P F F') : l.relCut ⊥ ⊥ :=
  l.relCut_iff.mpr fun _ => (l.link _).rel_bot

attribute [xfer] relCut.obj linkSub

namespace relCut

theorem unique (h : l.relCut X X') (k : l.relCut X Z') : X' = Z' := h.eq.symm.trans k.eq

theorem congr_eq (h : l.relCut X X') (k : l.relCut Z Z') (e : X = Z) : X' = Z' :=
  h.unique (e.symm ▸ k)

@[xfer] theorem «on» (h : l.relCut X X') (A : VB S.X) :
    (l.link (.ofVB A)).relCut (X.on A) (X'.on A) := h.obj _

theorem le (h : l.relCut X X') (k : l.relCut Z Z') (hx : X ≤ Z) : X' ≤ Z' :=
  fun U => (h.obj U).le (k.obj U) (hx U)

@[xfer] theorem inf (h : l.relCut X X') (k : l.relCut Z Z') :
    l.relCut (X ⊓ Z) (X' ⊓ Z') :=
  l.relCut_iff.mpr fun U => (h.obj U).inf (k.obj U)

@[xfer] theorem incl (h : l.relCut X X') :
    (l.linkSub h).relHom l X.incl X'.incl := by
  intro U
  rw [linkSub_link]
  exact (l.link U).rel_incl (h.obj U)

theorem acyclic [P.RExact] (h : l.relCut X X') {A : VB S.X}
    (ha : X.Acyclic A) : X'.Acyclic A :=
  (l.linkSub h).acyclic_of ha

theorem exact [P.RExact] (h : l.relCut X X') (ha : X.Exact) :
    X'.Exact := fun A => h.acyclic (ha A)

theorem le_iff [P.Faithful] (h : l.relCut X X') (k : l.relCut Z Z') :
    X' ≤ Z' ↔ X ≤ Z :=
  forall_congr' fun U => (h.obj U).le_iff (k.obj U)

theorem eq_iff [P.Faithful] (h : l.relCut X X') (k : l.relCut Z Z') :
    X' = Z' ↔ X = Z := by
  rw [le_antisymm_iff, h.le_iff k, k.le_iff h, ← le_antisymm_iff]

end relCut

namespace relHom

variable {p : F.Hom G} {p' : F'.Hom G'}

@[xfer] theorem comap (hp : l.relHom m p p') (hy : m.relCut Y Y') :
    l.relCut (p.comap Y) (p'.comap Y') :=
  l.relCut_iff.mpr fun U => (hp.app U).comap (hy.obj U)

@[xfer] theorem ker (hp : l.relHom m p p') : l.relCut p.ker p'.ker :=
  hp.comap m.rel_bot

theorem injective_app (hp : l.relHom m p p') (hi : ∀ U, Function.Injective (p.app U)) (U) :
    Function.Injective (p'.app U) := (hp.app U).injective (hi U)

@[xfer] theorem range (hp : l.relHom m p p') (hi) :
    m.relCut (p.range hi) (p'.range (hp.injective_app hi)) :=
  m.relCut_iff.mpr fun U => (hp.app U).range_of_injective (hi U)

@[xfer] theorem mapInj (hp : l.relHom m p p') (hx : l.relCut X X') (hi) :
    m.relCut (p.mapInj hi X) (p'.mapInj (hp.injective_app hi) X') :=
  m.relCut_iff.mpr fun U => (hp.app U).map_of_injective (hi U) (hx.obj U)

@[xfer] theorem subMap (hp : l.relHom m p p') (hx : l.relCut X X') (hy : m.relCut Y Y') (h) :
    (l.linkSub hx).relHom (m.linkSub hy) (p.subMap X Y h)
      (p'.subMap X' Y' (hx.le (hp.comap hy) h)) := by
  intro U
  rw [linkSub_link, linkSub_link, Hom.subMap_app, Hom.subMap_app]
  exact (hp.app U).subMap (hx.obj U) (hy.obj U) _

end relHom

@[xfer] theorem relIso.cut {e : F.Iso G} {e' : F'.Iso G'}
    (h : l.relIso m e e') (hx : l.relCut X X') :
    m.relCut (e.cut X) (e'.cut X') :=
  h.hom.mapInj hx (fun U => (e.app U).injective)

@[gcongr] theorem sendCut_mono (l : Link P F F') : Monotone l.sendCut :=
  fun _ _ => (l.rel_sendCut _).le (l.rel_sendCut _)

@[simp] theorem sendCut_top (l : Link P F F') : l.sendCut ⊤ = ⊤ := l.rel_top

@[simp] theorem sendCut_bot (l : Link P F F') : l.sendCut ⊥ = ⊥ := l.rel_bot

theorem sendCut_inf (l : Link P F F') (X Z : F.Cut) :
    l.sendCut (X ⊓ Z) = l.sendCut X ⊓ l.sendCut Z :=
  (l.rel_sendCut X).inf (l.rel_sendCut Z)

section

variable {E : Stage} {Q : AddFun D E} [Q.LExact] {F'' : LexMod S E}

theorem relCut.trans {m : Link Q F' F''} {X'' : F''.Cut}
    (h : l.relCut X X') (k : m.relCut X' X'') : (m.comp l).relCut X X'' :=
  (m.comp l).relCut_iff.mpr fun U => (h.obj U).trans (k.obj U)

theorem comp_sendCut (m : Link Q F' F'') (l : Link P F F') (X : F.Cut) :
    (m.comp l).sendCut X = m.sendCut (l.sendCut X) :=
  (l.rel_sendCut X).trans (m.rel_sendCut _)

end

@[simp] theorem id_sendCut (X : F.Cut) : (id F).sendCut X = X :=
  Cut.ext fun U => AddFun.Link.id_cut (X.obj U)

theorem rel_pushCut (P : AddFun C D) [P.LExact] (X : F.Cut) :
    (F.rootLink P).relCut X (X.push P) :=
  (F.rootLink P).relCut_iff.mpr fun U => P.root_rel_cut (X.obj U)

theorem rootLink_sendCut (P : AddFun C D) [P.LExact] (X : F.Cut) :
    (F.rootLink P).sendCut X = X.push P := rel_pushCut P X

end Link

namespace Cut

variable (P)

@[gcongr] theorem push_mono : Monotone (fun X : F.Cut => X.push P) :=
  fun _ _ => (Link.rel_pushCut P _).le (Link.rel_pushCut P _)

@[simp] theorem top_push : (⊤ : F.Cut).push P = ⊤ :=
  (Link.rel_pushCut P _).unique (F.rootLink P).rel_top

@[simp] theorem bot_push : (⊥ : F.Cut).push P = ⊥ :=
  (Link.rel_pushCut P _).unique (F.rootLink P).rel_bot

theorem inf_push (X Y : F.Cut) :
    (X ⊓ Y).push P = X.push P ⊓ Y.push P :=
  Cut.ext fun _ => P.cut_inf _ _

theorem push_acyclic [P.RExact] (X : F.Cut) {A : VB S.X}
    (h : X.Acyclic A) : (X.push P).Acyclic A :=
  (Link.rel_pushCut P X).acyclic h

theorem push_exact [P.RExact] (X : F.Cut) (h : X.Exact) : (X.push P).Exact :=
  (Link.rel_pushCut P X).exact h

end Cut

variable (P)

theorem Hom.comap_push (p : F.Hom G) (Y : G.Cut) :
    (p.comap Y).push P = (p.push P).comap (Y.push P) :=
  Cut.ext fun _ => P.cut_comap _ _

theorem Hom.ker_push (p : F.Hom G) :
    p.ker.push P = (p.push P).ker :=
  Cut.ext fun _ => P.cut_ker _

theorem Iso.cut_push (e : F.Iso G) (X : F.Cut) :
    (e.cut X).push P = (e.push P).cut (X.push P) :=
  (Link.rel_pushCut P _).unique ((Link.rel_pushIso P e).cut (Link.rel_pushCut P X))

end OAI.NumberTheory.BSD.LexMod
