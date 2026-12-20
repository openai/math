module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

/-!
# Transformations: vertical composition, inversion, whiskering

Comparisons across composites of composites can be made with trivial
(identity on components) transformations, built explicitly with
`ofEq` below. There's no need for dependent rewriting across
equalities of functors with extra structure.

Besides IsIso, Pres and Monoidal, the predicate `Respects` requires
direct image along components to identify the corresponding image cuts.
It's automatic for isomorphisms under regularity of the source and domain
closure under subobjects (when Pres too is automatic for arbitrary
transformations). It'd be hazardous to assume this of arbitrary
isomorphisms when cuts aren't represented as subobjects.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Trans

open Ob Arr
variable {C D E : Sheet}
variable {F G H : C.Map D} {η : F.Trans G} {θ : G.Trans H}
variable {X Y : C.Ob} {f : C.Arr} {U : C.Cut}

section
variable (η : F.Trans G)

@[ext] theorem ext {α β : F.Trans G} (h : ∀ X, α.app X = β.app X) : α = β := by
  have := funext h
  cases α; cases β; congr

@[simp, wt] theorem src_app (X) : (η.app X).src = F.ob X := (η.on X).src
@[simp, wt] theorem tgt_app (X) : (η.app X).tgt = G.ob X := (η.on X).tgt

theorem natural (d : F.Dom f.src) (e : F.Dom f.tgt) :
    G.arr f ⊚ η.app f.src = η.app f.tgt ⊚ F.arr f := η.natural' f d e

theorem natural_on (h : f :ₒ X ⟶ Y) (d : F.Dom X) (e : F.Dom Y) :
    G.arr f ⊚ η.app X = η.app Y ⊚ F.arr f := by
  rwₒ [← h.src, ← h.tgt, natural]

theorem natural_src (h : f.src = X) (d : F.Dom X) (e : F.Dom f.tgt) :
    G.arr f ⊚ η.app X = η.app f.tgt ⊚ F.arr f := by subst X; rwₒ [natural]

theorem natural_tgt (h : f.tgt = Y) (d : F.Dom f.src) (e : F.Dom Y) :
    G.arr f ⊚ η.app f.src = η.app Y ⊚ F.arr f := by subst Y; rwₒ [natural]

theorem addator_app (d : F.Dom X) (e : F.Dom Y) :
    G.addator X Y ⊚ η.app (X ⊞ Y) =
      (η.app X ⊞ η.app Y) ⊚ F.addator X Y := by
  apply tgt_plus_ext (X := G.ob X) (Y := G.ob Y) (by wt) (by wt)
  · rwₒ [← comp_assoc, fst_addator, η.natural_on (by wt : X.fst Y :ₒ _ ⟶ X),
      ← comp_assoc ((G.ob X).fst _), fst_plus, comp_assoc, src_app, src_app, fst_addator]
  · rwₒ [← comp_assoc, snd_addator, η.natural_on (by wt : X.snd Y :ₒ _ ⟶ Y),
      ← comp_assoc ((G.ob X).snd _), snd_plus, comp_assoc, src_app, src_app, snd_addator]

/-- Identity components on domain. -/
def IsId : Prop := ∀ X, F.Dom X → η.app X = (F.ob X).id

def Respects [F.PP] [G.PP] : Prop :=
  ∀ X, F.Dom X → ∀ U, U ≤ X.full → (η.app X).map (F.cut U) = G.cut U
end

@[wt] theorem IsIso.iso_app (h : η.IsIso) (d : F.Dom X) : (η.app X).Iso := h X d

section
variable [F.PP] [G.PP]

theorem Pres.map_cut_le (h : η.Pres) (d : F.Dom X) (u : U ≤ X.full) :
    (η.app X).map (F.cut U) ≤ G.cut U := h X d U u
theorem Respects.map_cut (h : η.Respects) (d : F.Dom X) (u : U ≤ X.full) :
    (η.app X).map (F.cut U) = G.cut U := h X d U u
theorem Respects.pres (h : η.Respects) : η.Pres := fun X d U u => (h X d U u).le

variable [C.Reg] [F.ClosedSub]

theorem pres (η : F.Trans G) : η.Pres := by
  intro X d U u
  have e := η.dom d
  have k := η.dom (F.dom_sub d U)
  rwₒ [← im_incl u, cut_im, cut_im, ← im_comp, ← natural_tgt]
  exact im_comp_le_im ..

theorem respects (epi : ∀ X, F.Dom X → (η.app X).Epi) : η.Respects := by
  intro X d U u
  have e := η.dom d
  have k := η.dom (F.dom_sub d U)
  rwₒ [← im_incl u, cut_im, cut_im, ← im_comp, ← natural_tgt, (epi _ _).im_comp]

theorem IsIso.respects (h : η.IsIso) : η.Respects :=
  Trans.respects (fun X d => (h X d).epi)

end

section
variable [C.Tensor] [D.Tensor] [F.Sym] [G.Sym] [F.StrictMul] [G.StrictMul]

theorem Monoidal.app_one (h : η.Monoidal) : η.app 1 = 1 := by
  have := h.unit
  rwa [unit_eq_one, unit_eq_one, ← id_one, id_comp (by wt), id_one] at this

theorem Monoidal.app_mul (h : η.Monoidal) (d : F.Dom X) (e : F.Dom Y) :
    η.app (X * Y) = η.app X * η.app Y := by
  have k := h.split X Y d e
  have := η.dom d
  have := η.dom e
  rwₒ [split_id, split_id, id_comp, comp_id] at k
  exact k

theorem monoidal_of_strict (one : η.app 1 = 1)
    (mul : ∀ X Y, F.Dom X → F.Dom Y → η.app (X * Y) = η.app X * η.app Y) :
    η.Monoidal where
  unit := by rwₒ [unit_eq_one, unit_eq_one, one, ← id_one, id_comp]
  split X Y d e := by
    have := η.dom d
    have := η.dom e
    rwₒ [split_id, split_id, id_comp, comp_id, mul]

end

namespace IsId

theorem app (h : η.IsId) (d : F.Dom X) : η.app X = (F.ob X).id := h X d

theorem ob (h : η.IsId) (d : F.Dom X) : F.ob X = G.ob X := by
  rw [← tgt_app η, h.app d, tgt_id]

theorem app' (h : η.IsId) (d : F.Dom X) : η.app X = (G.ob X).id := by
  rw [h.app d, h.ob d]

theorem isIso (h : η.IsId) : η.IsIso := fun X d => by rw [h.app d]; wt

theorem arr (h : η.IsId) (d : F.Dom f.src) (e : F.Dom f.tgt) : F.arr f = G.arr f := by
  have w := η.natural d e
  rwₒ [h.app' d, h.app e, comp_id, id_comp] at w
  exact w.symm

section
variable [F.PP] [G.PP]

theorem respects (h : η.IsId)
    (cut : ∀ X, F.Dom X → ∀ U, U ≤ X.full → F.cut U = G.cut U) : η.Respects :=
  fun X d U u => by rwₒ [h.app, Ob.map_id, inf_eq_left.mpr, cut X]

theorem cut (h : η.IsId) (r : η.Respects) (d : F.Dom X) (u : U ≤ X.full) :
    F.cut U = G.cut U := by
  rwₒ [← r.map_cut d u, h.app, Ob.map_id, inf_eq_left.mpr]
end

section
variable [C.Tensor] [D.Tensor] [F.Sym] [G.Sym]

theorem monoidal (h : η.IsId) (unit : F.unit = G.unit)
    (split : ∀ X Y, F.Dom X → F.Dom Y → F.split X Y = G.split X Y) : η.Monoidal where
  unit := by rwₒ [h.app', comp_id, unit]
  split _ _ _ _ := by rwₒ [h.app', h.app, h.app, comp_id, ← Ob.id_mul, id_comp, split]

theorem monoidal_strict [F.StrictMul] [G.StrictMul] (h : η.IsId) : η.Monoidal :=
  monoidal_of_strict (by rwₒ [h.app, ob_one, id_one])
    (by intros; rwₒ [h.app, h.app, h.app, ob_mul, Ob.id_mul])

theorem unit (h : η.IsId) (m : η.Monoidal) : F.unit = G.unit := by
  rwₒ [← m.unit, h.app', comp_id]
theorem split (h : η.IsId) (m : η.Monoidal) (d : F.Dom X) (e : F.Dom Y) :
    F.split X Y = G.split X Y := by
  have k := m.split X Y d e
  rwₒ [h.app', h.app, h.app, comp_id, ← Ob.id_mul, id_comp] at k
  exact k.symm
end
end IsId

def refl (F : C.Map D) : F.Trans F where
  dom := id
  app X := (F.ob X).id
  on _ := by wt
  natural' _ _ _ := by rwₒ [comp_id, id_comp]

section
variable (F : C.Map D)

@[simp] theorem refl_app (X) : (refl F).app X = (F.ob X).id := rfl
theorem isId_refl : (refl F).IsId := fun _ _ => rfl
theorem respects_refl [F.PP] : (refl F).Respects :=
  (isId_refl F).respects (by intros; rfl)
theorem monoidal_refl [C.Tensor] [D.Tensor] [F.Sym] : (refl F).Monoidal :=
  (isId_refl F).monoidal rfl (by intros; rfl)
end

open Classical in
/-- Build with app data only on domain. -/
def ofApp (dom : ∀ X, F.Dom X → G.Dom X)
    (app : C.Ob → D.Arr) (on : ∀ X, F.Dom X → app X :ₒ F.ob X ⟶ G.ob X)
    (nat : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt →
      G.arr f ⊚ app f.src = app f.tgt ⊚ F.arr f) : F.Trans G where
  dom := dom _
  app X := if F.Dom X then app X else (F.ob X).zero (G.ob X)
  on X := by split; exact on X ‹_›; wt
  natural' f d e := by rw [ite_eq_left d, ite_eq_left e, nat f d e]

theorem ofApp_app (dom app on nat) (d : F.Dom X) :
    (ofApp (F := F) (G := G) dom app on nat).app X = app X := by simp [ofApp, d]

section
variable (dom : ∀ X, F.Dom X → G.Dom X)
variable (ob : ∀ X, F.Dom X → F.ob X = G.ob X)
variable (arr : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt → F.arr f = G.arr f)

def ofEq : F.Trans G :=
  ofApp dom (fun X => (F.ob X).id) (by intro X d; rw [ob X d]; wt)
    (fun f d e => by rwₒ [ob _ d, comp_id, id_comp, arr])

theorem isId_ofEq : (ofEq dom ob arr).IsId := by
  intro X d
  rw [ofEq, ofApp_app _ _ _ _ d]
end

def comp (θ : G.Trans H) (η : F.Trans G) : F.Trans H where
  dom d := θ.dom (η.dom d)
  app X := θ.app X ⊚ η.app X
  on _ := by wt
  natural' f d e := by
    rw [← comp_assoc, θ.natural (η.dom d) (η.dom e), comp_assoc, η.natural d e, comp_assoc]

@[simp] theorem comp_app (θ : G.Trans H) (η : F.Trans G) (X) :
    (θ.comp η).app X = θ.app X ⊚ η.app X := rfl

theorem IsId.comp (t : θ.IsId) (h : η.IsId) : (θ.comp η).IsId := by
  intro X d
  rwₒ [comp_app, t.app (η.dom d), id_comp, h.app]

theorem IsIso.comp (t : θ.IsIso) (h : η.IsIso) : (θ.comp η).IsIso := by
  intro X d
  rw [comp_app]
  exact (t X (η.dom d)).comp (h X d) (by wt)

section
variable [F.PP] [G.PP] [H.PP]

theorem Respects.comp (t : θ.Respects) (h : η.Respects) : (θ.comp η).Respects := by
  intro X d U u
  rwₒ [comp_app, map_comp, h.map_cut, t.map_cut (η.dom d)]

theorem Pres.comp (t : θ.Pres) (h : η.Pres) : (θ.comp η).Pres := by
  intro X d U u
  rw [comp_app, map_comp]
  exact ((θ.app X).map_mono (h X d U u)).trans (t X (η.dom d) U u)
end

theorem Monoidal.comp [C.Tensor] [D.Tensor] [F.Sym] [G.Sym] [H.Sym]
    (t : θ.Monoidal) (h : η.Monoidal) : (θ.comp η).Monoidal where
  unit := by rw [comp_app, ← comp_assoc, t.unit, h.unit]
  split X Y d e := by
    rwₒ [comp_app, ← comp_assoc, t.split X Y (η.dom d) (η.dom e),
      comp_assoc, h.split, comp_app, comp_app, comp_mul_comp,
      comp_assoc (θ.app X * θ.app Y) (η.app X * η.app Y)]

section

variable (i : η.IsIso) (dom : ∀ X, G.Dom X → F.Dom X)

def inv (η : F.Trans G) (i : η.IsIso) (dom : ∀ X, G.Dom X → F.Dom X) : G.Trans F where
  dom := dom _
  app X := (η.app X).inv
  on _ := by wt
  natural' f d e := by
    have := dom _ d
    have := dom _ e
    apply (i.iso_app (dom _ e)).mono.cancel (by wt) (by wt)
    rwₒ [← comp_assoc, ← η.natural, comp_assoc, Iso.comp_inv, comp_id,
      ← comp_assoc, Iso.comp_inv, id_comp]

@[simp] theorem inv_app (X) : (η.inv i dom).app X = (η.app X).inv := rfl

theorem isIso_inv : (η.inv i dom).IsIso :=
  fun X d => (i X (dom X d)).inv

theorem Respects.inv [F.PP] [G.PP] (r : η.Respects) :
    (η.inv i dom).Respects := by
  intro X d U u
  have := dom _ d
  rwₒ [← r.map_cut this, inv_app, ← map_comp, Iso.inv_comp,
    Ob.map_id, inf_eq_left.mpr]

theorem Monoidal.inv [C.Tensor] [D.Tensor] [F.Sym] [G.Sym] (m : η.Monoidal) :
    (η.inv i dom).Monoidal where
  unit := by rwₒ [inv_app, ← m.unit, comp_assoc, Iso.comp_inv, comp_id]
  split X Y d e := by
    have := dom _ d
    have := dom _ e
    rw [inv_app, inv_app, inv_app]
    apply (i (X * Y) (by wt)).epi.cancel (by wt) (by wt)
    rwₒ [comp_assoc, Iso.inv_comp, comp_id, comp_assoc, m.split,
      ← comp_assoc, ← comp_mul_comp, Iso.inv_comp, Iso.inv_comp,
      ← Ob.id_mul, id_comp]

end

section

variable (K : E.Map C)

/-- Pre-compose both functors with K. -/
def pre (η : F.Trans G) (K : E.Map C) : (F.comp K).Trans (G.comp K) where
  dom d := ⟨d.1, η.dom d.2⟩
  app X := η.app (K.ob X)
  on X := η.on _
  natural' f d e := η.natural_on (by wt) d.2 e.2

@[simp] theorem pre_app (η : F.Trans G) (K : E.Map C) (X) :
    (η.pre K).app X = η.app (K.ob X) := rfl

theorem IsId.pre (h : η.IsId) : (η.pre K).IsId :=
  fun _ d => h _ d.2

theorem IsIso.pre (h : η.IsIso) : (η.pre K).IsIso :=
  fun _ d => h _ d.2

section
variable [F.PP] [G.PP] [K.PP]

theorem Respects.pre (h : η.Respects) : (η.pre K).Respects :=
  fun _ d _ _ => h _ d.2 _ (by wt)

theorem Pres.pre (h : η.Pres) : (η.pre K).Pres :=
  fun _ d _ _ => h _ d.2 _ (by wt)
end

theorem Monoidal.pre [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] [K.Sym]
    (m : η.Monoidal) : (η.pre K).Monoidal where
  unit := by
    have := (F.comp K).dom_one
    rwₒ [pre_app, comp_unit, comp_unit, comp_assoc, η.natural_on K.unit_on,
      ← comp_assoc, m.unit]
  split X Y d e := by
    have := (F.comp K).dom_mul d e
    rwₒ [pre_app, comp_split, comp_assoc, η.natural_on (K.split_on X Y),
      ← comp_assoc, m.split, comp_assoc, pre_app, pre_app, comp_split]

end

/-- Post-compose both functors with K. -/
def post (η : F.Trans G) (K : D.Map E)
    (w : ∀ X, (K.comp F).Dom X → K.Dom (G.ob X)) :
    (K.comp F).Trans (K.comp G) where
  dom d := ⟨η.dom d.1, w _ d⟩
  app X := K.arr (η.app X)
  on _ := by wt
  natural' f d e := by
    have := w _ d
    have := w _ e
    rwₒ [comp_arr, ← K.arr_comp, η.natural, K.arr_comp, comp_arr]

@[simp] theorem post_app (η : F.Trans G) (K : D.Map E) (w) (X) :
    (η.post K w).app X = K.arr (η.app X) := rfl

section
variable (K : D.Map E)

theorem IsIso.postDom (i : η.IsIso) :
    ∀ X, (K.comp F).Dom X → K.Dom (G.ob X) := by
  intro X d
  rw [← η.tgt_app]
  exact K.dom_iso (by wt) (by wt)

variable (w : ∀ X, (K.comp F).Dom X → K.Dom (G.ob X))

theorem IsId.post (h : η.IsId) : (η.post K w).IsId := by
  intro X d
  rwₒ [post_app, h.app, arr_id, comp_ob]

theorem IsIso.post (h : η.IsIso) : (η.post K w).IsIso := by
  intro X d
  rw [post_app]
  wt

section
variable [F.PP] [G.PP] [K.PP]

theorem Respects.post (h : η.Respects) : (η.post K w).Respects := by
  intro X d U u
  have := w _ d
  rwₒ [post_app, comp_cut, ← cut_map, h.map_cut, comp_cut]

theorem Pres.post (h : η.Pres) : (η.post K w).Pres := by
  intro X d U u
  have := w _ d
  rwₒ [post_app, comp_cut, ← cut_map, comp_cut]
  exact K.cut_mono (h _ d.1 _ u)
end

theorem Monoidal.post [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] [K.Sym]
    (m : η.Monoidal) : (η.post K w).Monoidal where
  unit := by
    have := (K.comp F).dom_one
    have := w _ this
    rwₒ [post_app, comp_unit, comp_unit, comp_assoc, ← K.arr_comp, m.unit]
  split X Y d e := by
    have := (K.comp F).dom_mul d e
    have := w _ this
    have := w _ d
    have := w _ e
    rwₒ [post_app, comp_split, comp_assoc, ← K.arr_comp, m.split,
      K.arr_comp, ← comp_assoc, ← K.split_nat_on (η.on X) (η.on Y),
      comp_assoc, post_app, post_app, comp_split]
end

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Trans
