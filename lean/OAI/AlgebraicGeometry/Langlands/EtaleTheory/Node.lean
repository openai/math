module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

/-! # Additive functors to abelian groups

These will mostly be stalk functors or section functors, and iterations
of Godement. Include functoriality for bilinear maps. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {X U : Spc}

structure Node (X : Spc) where
  obj : Psh X → Ab
  map {A B : Psh X} : A.Hom B →+ (obj A →+ obj B)
  pair {A B C : Psh X} : Psh.Pair A B C →+ (obj A →+ obj B →+ obj C)
  map_id (A : Psh X) (x) : map A.id x = x
  map_comp {A B C : Psh X} (g : B.Hom C) (f : A.Hom B) (x) :
    map (g.comp f) x = map g (map f x)
  pre {A B A' B' C : Psh X} (p : Psh.Pair A' B' C) (f : A.Hom A') (g : B.Hom B') (x y) :
    pair (p.pre f g) x y = pair p (map f x) (map g y)
  post {A B C C' : Psh X} (p : Psh.Pair A B C) (h : C.Hom C') (x y) :
    pair (p.post h) x y = map h (pair p x y)

namespace Node

def sections (X : Spc) : Node X where
  obj A := A.Ob
  map := AddMonoidHom.mk' (fun f => f.atX) fun _ _ => rfl
  pair := AddMonoidHom.mk' (fun p => p.atX) fun _ _ => rfl
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  pre _ _ _ _ _ := rfl
  post _ _ _ _ := rfl

@[instance_reducible]
def along (F : Node U) (u : U ⟶ X) : Node X where
  obj A := F.obj (A.pull u)
  map := F.map.comp (AddMonoidHom.mk' (fun f => f.pull u) (fun _ _ => rfl))
  pair := F.pair.comp (AddMonoidHom.mk' (fun p => p.pull u) (fun _ _ => rfl))
  map_id _ := F.map_id _
  map_comp g f := F.map_comp (g.pull u) (f.pull u)
  pre p f g := F.pre (p.pull u) (f.pull u) (g.pull u)
  post p h := F.post (p.pull u) (h.pull u)

variable (F G : Node X)

@[ext]
structure Hom where
  app (A) : F.obj A →+ G.obj A
  natural {A B : Psh X} (f : A.Hom B) (x) :
    G.map f (app A x) = app B (F.map f x)
  pair {A B C} (p : Psh.Pair A B C) (x y) :
    app C (F.pair p x y) = G.pair p (app A x) (app B y)

@[simps]
def id : F.Hom F where
  app _ := AddMonoidHom.id _
  natural _ _ := rfl
  pair _ _ _ := rfl

@[simps]
def Hom.comp {F G H : Node X} (g : G.Hom H) (f : F.Hom G) : F.Hom H where
  app A := (g.app A).comp (f.app A)
  natural _ _ := by simp [natural]
  pair _ _ _ := by simp [Hom.pair]

@[simps]
def Hom.along {F G : Node U} (h : F.Hom G) (u : U ⟶ X) :
    (F.along u).Hom (G.along u) where
  app A := h.app (A.pull u)
  natural f := h.natural (f.pull u)
  pair p := h.pair (p.pull u)

/-! ## Action on complexes -/

@[instance_reducible]
def cx (A : Coeff X) : Cx where
  X i := F.obj (A.term i)
  d i := F.map (A.d i)
  d_d _ _ := by rw [← map_comp, A.d_d, map_zero]; rfl

variable {A B C A' B' C' : Coeff X}

def cxMap (f : A.Hom B) : (F.cx A).Hom (F.cx B) where
  f i := F.map (f.term i)
  comm i x := by
    change F.map _ _ = F.map _ (F.map _ x)
    rw [← map_comp, ← map_comp, f.comm]

def cxPair (p : Coeff.Pair A B C) : (F.cx A).Pair (F.cx B) (F.cx C) where
  cup e := F.pair (p.term e)
  d_cup e x y := by
    change F.map _ _ = _
    rw [← post, p.leibniz, map_add, map_zsmul]
    simp only [AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply, pre, map_id]
    rfl

lemma cxMap_id (A) : F.cxMap A.id = (F.cx A).id := by
  ext
  exact F.map_id _ _

lemma cxMap_comp (g : B.Hom C) (f : A.Hom B) :
    F.cxMap (g.comp f) = (F.cxMap g).comp (F.cxMap f) := by
  ext i x
  exact F.map_comp (g.term i) (f.term i) x

lemma cxMap_add (f g : A.Hom B) :
    F.cxMap (f + g) = F.cxMap f + F.cxMap g := by
  apply Cx.Hom.ext
  funext i
  exact map_add F.map (f.term i) (g.term i)

lemma cxPair_comm {p : Coeff.Pair A B C} {p' : Coeff.Pair A' B' C'}
    {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}
    (hc : p.Comm p' f g h) :
    (F.cxPair p).Comm (F.cxPair p') (F.cxMap f) (F.cxMap g) (F.cxMap h) := by
  intro i j k e x y
  change F.map (h.term k) (F.pair (p.term e) x y) = _
  rw [← post, hc.term, pre]
  rfl

namespace Hom

variable {F G} (h : F.Hom G)

def cx (A) : (F.cx A).Hom (G.cx A) where
  f i := h.app (A.term i)
  comm i := h.natural (A.d i)

lemma cx_natural (f : A.Hom B) (i) (x) :
    (G.cxMap f).f i ((h.cx A).f i x) = (h.cx B).f i ((F.cxMap f).f i x) :=
  h.natural (f.term i) x

lemma cx_pair (p : Coeff.Pair A B C) :
    (F.cxPair p).Comm (G.cxPair p) (h.cx A) (h.cx B) (h.cx C) :=
  fun _ _ _ e => h.pair (p.term e)

end Hom
end Node
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
