module

public import OAI.NumberTheory.Langlands.DG.Brand
public import OAI.NumberTheory.Langlands.DG.Whisk

/-!
# Isomorphism words and whiskering

Open `OAI.NumberTheory.Langlands.DG.Brand`. To diagram-chase with 2-isomorphisms, compute their
`sig`,
e.g. `pre x u * post f v` (diagrammatic order). To build pasted isos use
`Fits`, transporting ends by e.g. `Fits.adjust`. Formulas need not mention
reassociation.

* `pre`, `post` (for whiskering), `push` (plain map), `vertex`
  (evaluation) are homomorphisms.
* They satisfy the usual identities as functions: e.g. `pre (f.comp g) w =
  pre g (pre f w)`, `vertex i (pre x w) = vertex (x.ob i) w`.
* Identities involving endpoints (e.g. naturality) require `Fits`.

This file does not require stability.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Brand

open CategoryTheory

variable {C D E J : DGCat.{0}} {K : Shape}

def push (F : Enh C D) : Brand C.Obj →* Brand D.Obj :=
  map F.h

def vertex (i : K.Obj) : Brand (Diag K C) →* Brand C.Obj :=
  map (vert C i).h

def pre (x : Diag K C) : Brand (Enh C D) →* Brand (Diag K D) :=
  map (x.pre D).h

def post (F : Enh C D) : Brand (Diag K C) →* Brand (Diag K D) :=
  push (F.post K)

lemma Fits.push {u : Brand C.Obj} {x y} (h : u.Fits x y) (F : Enh C D) :
    (Brand.push F u).Fits (F.ob x) (F.ob y) :=
  h.map F.h

lemma Fits.vertex {u : Brand (Diag K C)} {x y} (h : u.Fits x y) (i : K.Obj) :
    (Brand.vertex i u).Fits (x.ob i) (y.ob i) :=
  h.map _

lemma Fits.pre {u : Brand (Enh C D)} {F G} (h : u.Fits F G) (x : Diag K C) :
    (Brand.pre x u).Fits (F.comp x) (G.comp x) :=
  h.map _

lemma Fits.post {u : Brand (Diag K C)} {x y} (h : u.Fits x y) (F : Enh C D) :
    (Brand.post F u).Fits (F.comp x) (F.comp y) :=
  h.push _

section
variable {A : Type*} [Category* A] {x y X Y : A}

lemma aligned {e : x ≅ y} {f : X ≅ Y} (h : Aligned e.hom f.hom) :
    sig e = sig f := by
  obtain ⟨hx,hy⟩ : x=X ∧ y=Y := by
    generalize e.hom = u, f.hom = v at h
    cases h; exact ⟨rfl,rfl⟩
  subst X Y
  exact congrArg _ (Iso.ext h.eq)

end

open DGCat.Obj

lemma push_comp (G : Enh D E) (F : Enh C D) (u : Brand C.Obj) :
    push (G.comp F) u = push G (push F u) := by
  unfold push
  rw [comp_h,map_comp]

lemma push_eta (u : Brand C.Obj) : push C.eta u = u := by
  rw [push,C.eta_h,map_id]

lemma push_enh (F : Strict C D) : push F.enh = map F.h := by
  rw [push,F.enh_h]

lemma push_pre (x : Diag K C) (u : Brand (Enh C D)) :
    push (x.pre D).enh u = pre x u := by rw [push_enh,pre]

lemma push_post (F : Enh C D) (u : Brand (Diag K C)) :
    push (F.post K) u = post F u := rfl

lemma push_vert (i : K.Obj) (u : Brand (Diag K C)) :
    push (vert C i).enh u = vertex i u := by rw [push_enh,vertex]

lemma post_comp (G : Enh D E) (F : Enh C D) (u : Brand (Diag K C)) :
    post (G.comp F) u = post G (post F u) := by
  unfold post
  rw [comp_post,push_comp]

lemma post_eta (u : Brand (Diag K C)) : post C.eta u = u := by
  rw [post,eta_post,push_eta]

lemma pre_comp (G : Enh C D) (x : Diag K C) (u : Brand (Enh D E)) :
    pre (G.comp x) u = pre x (pre G u) := by
  unfold pre
  rw [comp_pre, Strict.comp_h,map_comp]

lemma pre_eta (u : Brand (Enh C D)) : pre C.eta u = u := by
  rw [pre,eta_pre, Strict.id_h,map_id]

lemma pre_eq_pull (x : Diag K C) (D : DGCat.{0}) : x.pre D = x.barMap.pull D := rfl

/-- Strict 2-cell equation commuting these two operations. -/
lemma pre_then_post (F : Enh D E) (x : Diag K C) :
    (F.post K).comp (x.pre D).enh = (x.pre E).enh.comp (F.post C.bar) := by
  rw [pre_eq_pull, pre_eq_pull, Strict.enh_comp, pull_post]

lemma pre_post (F : Enh D E) (x : Diag K C) (u : Brand (Enh C D)) :
    pre x (post F u) = post F (pre x u) := by
  rw [←push_pre, ←push_pre, ←push_post, ←push_post, ←push_comp, ←push_comp,
    pre_then_post]

lemma vertex_pre (i : K.Obj) (x : Diag K C) (u : Brand (Enh C D)) :
    vertex i (pre x u) = vertex (x.ob i) u := by
  unfold vertex pre DGCat.Obj.pre
  rw [←map_comp, ←Strict.comp_h, Shape.Hom.vert_pull]
  rfl

lemma vertex_post (i : K.Obj) (F : Enh C D) (u : Brand (Diag K C)) :
    vertex i (post F u) = push F (vertex i u) := by
  rw [←push_vert, post, ←push_comp, Strict.enh_comp, vert_post, push_comp,push_vert]

section

def preIso (x : Diag K C) {F G : Enh C D} (e : F ≅ G) :
    F.comp x ≅ G.comp x := asIso (preMap x e.hom)

def postIso (F : Enh C D) {x y : Diag K C} (e : x ≅ y) :
    F.comp x ≅ F.comp y := asIso (postMap F e.hom)

def vertexIso (i : K.Obj) {x y : Diag K C} (e : x ≅ y) :
    x.ob i ≅ y.ob i := (vert C i).h.mapIso e

lemma sig_pre (x : Diag K C) {F G : Enh C D} (e : F ≅ G) :
    sig (preIso x e) = pre x (sig e) := by
  rw [pre, ←sig_map]
  apply aligned
  exact preMap_aligned x e.hom

lemma sig_post (F : Enh C D) {x y : Diag K C} (e : x ≅ y) :
    sig (postIso F e) = post F (sig e) := by
  rw [post, push, ←sig_map]
  apply aligned
  exact postMap_aligned F e.hom

lemma sig_vertex (i : K.Obj) {x y : Diag K C} (e : x ≅ y) :
    sig (vertexIso i e) = vertex i (sig e) := sig_map _ _

end

lemma interchange {u : Brand (Enh C D)} {v : Brand (Diag K C)} {F G x y}
    (e : u.Fits F G) (f : v.Fits x y) :
    post F v * pre y u = pre x u * post G v := by
  obtain ⟨e,rfl⟩ := e
  obtain ⟨f,rfl⟩ := f
  rw [←sig_post, ←sig_post, ←sig_pre, ←sig_pre, ←square]
  exact post_pre_comm e.hom f.hom

lemma naturality {u : Brand (Enh C D)} {v : Brand C.Obj} {F G x y}
    (e : u.Fits F G) (f : v.Fits x y) :
    push F v * vertex y u = vertex x u * push G v := by
  obtain ⟨e,rfl⟩ := e
  obtain ⟨f,rfl⟩ := f
  rw [←sig_vertex, ←sig_vertex, push,push, ←sig_map, ←sig_map]
  exact square.mp (atV_nat e.hom f.hom)

end OAI.NumberTheory.Langlands.DG.Brand
