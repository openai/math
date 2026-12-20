module

public import OAI.NumberTheory.BSD.C12.BLex.Pre
public import OAI.NumberTheory.BSD.C12.BLex.Basic
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.C06.Lex.Prod

/-!
# Products of bundle-valued section functors

Mirrors `OAI.NumberTheory.BSD.C06.Lex.Prod`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open AG ShaFiniteness ShaFiniteness.Stage AC

variable {S T : LexChart} {C : AC} {ι : Type} [Finite ι]

section binary
variable (F G : BLex S C)

/-- Binary biproduct. -/
@[implicit_reducible] def prod : BLex S C where
  over := F.over.prod G.over
  gen := F.gen.prod G.gen
  link := ⟨fun U => (F.obj U ×ᵦ G.obj U).link.iso, (F.link.prod G.link).naturality⟩
  free U := (F.obj U ×ᵦ G.obj U).free

@[acproj] theorem prod_over : (F.prod G).over = F.over.prod G.over := rfl
@[acproj] theorem prod_gen : (F.prod G).gen = F.gen.prod G.gen := rfl
theorem prod_link : (F.prod G).link = F.link.prod G.link := rfl
theorem prod_obj (U : S.Obj) : (F.prod G).obj U = (F.obj U ×ᵦ G.obj U) := rfl

theorem prod_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.prod G).map U V f = (F.map U V f).prodMap (G.map U V f) := rfl

theorem prod_hom {A B} (f : A ⟶ᵥ B) :
    (F.prod G).hom f = (F.hom f).prodMap (G.hom f) := rfl

theorem prod_pre (q : LexChart.Pre T S) :
    (F.prod G).pre q = (F.pre q).prod (G.pre q) := rfl

def fst : (F.prod G).Hom F where
  over := F.over.fst G.over
  gen := F.gen.fst G.gen
  comm U := (Bundle.fst (F.obj U) (G.obj U)).comm

@[simp] theorem fst_over : (F.fst G).over = F.over.fst G.over := rfl
@[simp] theorem fst_gen : (F.fst G).gen = F.gen.fst G.gen := rfl
theorem fst_app (U : S.Obj) : (F.fst G).app U = Bundle.fst (F.obj U) (G.obj U) := rfl

def snd : (F.prod G).Hom G where
  over := F.over.snd G.over
  gen := F.gen.snd G.gen
  comm U := (Bundle.snd (F.obj U) (G.obj U)).comm

@[simp] theorem snd_over : (F.snd G).over = F.over.snd G.over := rfl
@[simp] theorem snd_gen : (F.snd G).gen = F.gen.snd G.gen := rfl
theorem snd_app (U : S.Obj) : (F.snd G).app U = Bundle.snd (F.obj U) (G.obj U) := rfl

theorem fst_surjective (U) : Function.Surjective ((F.fst G).app U).obj :=
  LexMod.fst_surjective (F := F.over) (G := G.over) U

theorem snd_surjective (U) : Function.Surjective ((F.snd G).app U).obj :=
  LexMod.snd_surjective (F := F.over) (G := G.over) U

variable {F G} {H I : BLex S C}

def Hom.prod (a : F.Hom G) (b : F.Hom H) : F.Hom (G.prod H) where
  over := a.over.prod b.over
  gen := a.gen.prod b.gen
  comm U := ((a.app U).prod (b.app U)).comm

@[simp] theorem Hom.prod_over (a : F.Hom G) (b : F.Hom H) : (a.prod b).over = a.over.prod b.over := rfl
@[simp] theorem Hom.prod_gen (a : F.Hom G) (b : F.Hom H) : (a.prod b).gen = a.gen.prod b.gen := rfl
theorem Hom.prod_app (a : F.Hom G) (b : F.Hom H) (U : S.Obj) :
    (a.prod b).app U = (a.app U).prod (b.app U) := rfl

@[simp] theorem fst_prod (a : F.Hom G) (b : F.Hom H) :
    (fst G H).comp (a.prod b) = a := rfl

@[simp] theorem snd_prod (a : F.Hom G) (b : F.Hom H) :
    (snd G H).comp (a.prod b) = b := rfl

theorem prod_ext {a b : F.Hom (G.prod H)}
    (h : (fst G H).comp a = (fst G H).comp b)
    (k : (snd G H).comp a = (snd G H).comp b) :
    a = b :=
  congrArg₂ Hom.prod h k

def inl (F G : BLex S C) : F.Hom (F.prod G) where
  over := F.over.inl G.over
  gen := F.gen.inl G.gen
  comm U := (Bundle.inl (F.obj U) (G.obj U)).comm

@[simp] theorem inl_over (F G : BLex S C) : (F.inl G).over = F.over.inl G.over := rfl
@[simp] theorem inl_gen (F G : BLex S C) : (F.inl G).gen = F.gen.inl G.gen := rfl
theorem inl_app (F G : BLex S C) (U : S.Obj) :
    (F.inl G).app U = Bundle.inl (F.obj U) (G.obj U) := rfl

def inr (F G : BLex S C) : G.Hom (F.prod G) where
  over := F.over.inr G.over
  gen := F.gen.inr G.gen
  comm U := (Bundle.inr (F.obj U) (G.obj U)).comm

@[simp] theorem inr_over (F G : BLex S C) : (F.inr G).over = F.over.inr G.over := rfl
@[simp] theorem inr_gen (F G : BLex S C) : (F.inr G).gen = F.gen.inr G.gen := rfl
theorem inr_app (F G : BLex S C) (U : S.Obj) :
    (F.inr G).app U = Bundle.inr (F.obj U) (G.obj U) := rfl

section
variable (F G)

@[simp] theorem fst_inl : (fst F G).comp (inl F G) = F.id := rfl
@[simp] theorem fst_inr : (fst F G).comp (inr F G) = 0 := rfl
@[simp] theorem snd_inl : (snd F G).comp (inl F G) = 0 := rfl
@[simp] theorem snd_inr : (snd F G).comp (inr F G) = G.id := rfl

theorem prod_total :
    (inl F G).comp (fst F G) + (inr F G).comp (snd F G) = (F.prod G).id :=
  Hom.ext (LexMod.prod_total F.over G.over)

end

theorem prod_coext {a b : (F.prod G).Hom H}
    (h : a.comp (inl F G) = b.comp (inl F G))
    (k : a.comp (inr F G) = b.comp (inr F G)) :
    a = b :=
  Hom.ext (LexMod.prod_coext (congrArg Hom.over h) (congrArg Hom.over k))

def Hom.prodMap (a : F.Hom H) (b : G.Hom I) : (F.prod G).Hom (H.prod I) where
  over := a.over.prodMap b.over
  gen := a.gen.prodMap b.gen
  comm U := ((a.app U).prodMap (b.app U)).comm

@[simp] theorem Hom.prodMap_over (a : F.Hom H) (b : G.Hom I) :
    (a.prodMap b).over = a.over.prodMap b.over := rfl
@[simp] theorem Hom.prodMap_gen (a : F.Hom H) (b : G.Hom I) :
    (a.prodMap b).gen = a.gen.prodMap b.gen := rfl
theorem Hom.prodMap_app (a : F.Hom H) (b : G.Hom I) (U : S.Obj) :
    (a.prodMap b).app U = (a.app U).prodMap (b.app U) := rfl

def Iso.prod (a : F.Iso H) (b : G.Iso I) : (F.prod G).Iso (H.prod I) where
  over := a.over.prod b.over
  gen := a.gen.prod b.gen
  comm U := ((a.app U).prod (b.app U)).comm

@[simp] theorem Iso.prod_over (a : F.Iso H) (b : G.Iso I) : (a.prod b).over = a.over.prod b.over := rfl
@[simp] theorem Iso.prod_gen (a : F.Iso H) (b : G.Iso I) : (a.prod b).gen = a.gen.prod b.gen := rfl
theorem Iso.prod_app (a : F.Iso H) (b : G.Iso I) (U : S.Obj) :
    (a.prod b).app U = (a.app U).prod (b.app U) := rfl

theorem Iso.prod_hom (a : F.Iso H) (b : G.Iso I) :
    (a.prod b).hom = a.hom.prodMap b.hom := rfl

variable {A : VB S.X}

theorem Acyclic.prod (h : F.Acyclic A) (k : G.Acyclic A) :
    (F.prod G).Acyclic A :=
  LexMod.Acyclic.prod (F := F.over) (G := G.over) h k

theorem acyclic_prod_iff : (F.prod G).Acyclic A ↔ F.Acyclic A ∧ G.Acyclic A :=
  LexMod.acyclic_prod_iff (F := F.over) (G := G.over)

theorem Exact.prod (h : F.Exact) (k : G.Exact) : (F.prod G).Exact :=
  LexMod.Exact.prod (F := F.over) (G := G.over) h k

theorem exact_prod_iff : (F.prod G).Exact ↔ F.Exact ∧ G.Exact :=
  LexMod.exact_prod_iff (F := F.over) (G := G.over)

section
variable {K : Type} [CommRing K] [Over K S.X] [C.Tensor] {s : C.KLin K}

theorem IsLinear.prod (h : F.IsLinear s) (k : G.IsLinear s) :
    (F.prod G).IsLinear s :=
  LexMod.IsLinear.prod (F := F.over) (G := G.over) h k

theorem isLinear_prod_iff :
    (F.prod G).IsLinear s ↔ F.IsLinear s ∧ G.IsLinear s :=
  LexMod.isLinear_prod_iff (F := F.over) (G := G.over)
end

end binary

section family
variable (F : ι → BLex S C)

/-- Finite biproduct. -/
@[implicit_reducible] def pi : BLex S C where
  over := LexMod.pi (fun i => (F i).over)
  gen := LexMod.pi (fun i => (F i).gen)
  link :=
    ⟨fun U => (Bundle.pi (fun i => (F i).obj U)).link.iso, (LexMod.Link.pi (fun i => (F i).link)).naturality⟩
  free U := (Bundle.pi (fun i => (F i).obj U)).free

@[acproj] theorem pi_over : (pi F).over = LexMod.pi (fun i => (F i).over) := rfl
@[acproj] theorem pi_gen : (pi F).gen = LexMod.pi (fun i => (F i).gen) := rfl
theorem pi_link : (pi F).link = LexMod.Link.pi (fun i => (F i).link) := rfl
theorem pi_obj (U : S.Obj) : (pi F).obj U = Bundle.pi (fun i => (F i).obj U) := rfl

theorem pi_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (pi F).map U V f = Bundle.Hom.piMap fun i => (F i).map U V f := rfl

theorem pi_hom {A B} (f : A ⟶ᵥ B) :
    (pi F).hom f = Bundle.Hom.piMap fun i => (F i).hom f := rfl

theorem pi_pre (q : LexChart.Pre T S) :
    (pi F).pre q = pi fun i => (F i).pre q := rfl

def piEval (i) : (pi F).Hom (F i) where
  over := LexMod.piEval (fun i => (F i).over) i
  gen := LexMod.piEval (fun i => (F i).gen) i
  comm U := (Bundle.eval (fun i => (F i).obj U) i).comm

@[simp] theorem piEval_over (i) : (piEval F i).over = LexMod.piEval (fun i => (F i).over) i := rfl
@[simp] theorem piEval_gen (i) : (piEval F i).gen = LexMod.piEval (fun i => (F i).gen) i := rfl
theorem piEval_app (i) (U : S.Obj) :
    (piEval F i).app U = Bundle.eval (fun i => (F i).obj U) i := rfl

theorem piEval_surjective (i) (U) : Function.Surjective ((piEval F i).app U).obj :=
  LexMod.piEval_surjective (F := fun i => (F i).over) i U

variable {F} {G : ι → BLex S C} {H : BLex S C}

def Hom.pi (a : ∀ i, H.Hom (F i)) : H.Hom (BLex.pi F) where
  over := LexMod.Hom.pi (fun i => (a i).over)
  gen := LexMod.Hom.pi (fun i => (a i).gen)
  comm U := (Bundle.Hom.pi (fun i => (a i).app U)).comm

@[simp] theorem Hom.pi_over (a : ∀ i, H.Hom (F i)) :
    (Hom.pi a).over = LexMod.Hom.pi (fun i => (a i).over) := rfl
@[simp] theorem Hom.pi_gen (a : ∀ i, H.Hom (F i)) :
    (Hom.pi a).gen = LexMod.Hom.pi (fun i => (a i).gen) := rfl
theorem Hom.pi_app (a : ∀ i, H.Hom (F i)) (U : S.Obj) :
    (Hom.pi a).app U = Bundle.Hom.pi (fun i => (a i).app U) := rfl

@[simp] theorem piEval_pi (a : ∀ i, H.Hom (F i)) (i) :
    (piEval F i).comp (Hom.pi a) = a i := rfl

theorem pi_ext {a b : H.Hom (pi F)}
    (h : ∀ i, (piEval F i).comp a = (piEval F i).comp b) :
    a = b :=
  congrArg Hom.pi (funext h)

section
variable (F) [DecidableEq ι]

def single (i) : (F i).Hom (pi F) where
  over := LexMod.single (fun i => (F i).over) i
  gen := LexMod.single (fun i => (F i).gen) i
  comm U := (Bundle.single (fun i => (F i).obj U) i).comm

@[simp] theorem single_over (i) : (single F i).over = LexMod.single (fun i => (F i).over) i := rfl
@[simp] theorem single_gen (i) : (single F i).gen = LexMod.single (fun i => (F i).gen) i := rfl
theorem single_app (i) (U : S.Obj) :
    (single F i).app U = Bundle.single (fun i => (F i).obj U) i := rfl

@[simp] theorem piEval_single (i) :
    (piEval F i).comp (single F i) = (F i).id :=
  Hom.ext (LexMod.piEval_single (fun i => (F i).over) i)

@[simp] theorem piEval_single_ne {i j} (h : i ≠ j) :
    (piEval F i).comp (single F j) = 0 :=
  Hom.ext (LexMod.piEval_single_ne (fun i => (F i).over) h)

end

theorem pi_total {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → BLex S C) :
    ∑ i, (single F i).comp (piEval F i) = (pi F).id := by
  apply Hom.ext
  rw [Hom.sum_over]
  exact LexMod.pi_total (fun i => (F i).over)

theorem pi_coext [DecidableEq ι] {a b : (pi F).Hom H}
    (h : ∀ i, a.comp (single F i) = b.comp (single F i)) :
    a = b :=
  Hom.ext (LexMod.pi_coext fun i => congrArg Hom.over (h i))

def Hom.piMap (a : ∀ i, (F i).Hom (G i)) : (BLex.pi F).Hom (BLex.pi G) where
  over := LexMod.Hom.piMap (fun i => (a i).over)
  gen := LexMod.Hom.piMap (fun i => (a i).gen)
  comm U := (Bundle.Hom.piMap (fun i => (a i).app U)).comm

@[simp] theorem Hom.piMap_over (a : ∀ i, (F i).Hom (G i)) :
    (Hom.piMap a).over = LexMod.Hom.piMap (fun i => (a i).over) := rfl
@[simp] theorem Hom.piMap_gen (a : ∀ i, (F i).Hom (G i)) :
    (Hom.piMap a).gen = LexMod.Hom.piMap (fun i => (a i).gen) := rfl
theorem Hom.piMap_app (a : ∀ i, (F i).Hom (G i)) (U : S.Obj) :
    (Hom.piMap a).app U = Bundle.Hom.piMap (fun i => (a i).app U) := rfl

def Iso.pi (a : ∀ i, (F i).Iso (G i)) : (BLex.pi F).Iso (BLex.pi G) where
  over := LexMod.Iso.pi (fun i => (a i).over)
  gen := LexMod.Iso.pi (fun i => (a i).gen)
  comm U := (Bundle.Iso.pi (fun i => (a i).app U)).comm

@[simp] theorem Iso.pi_over (a : ∀ i, (F i).Iso (G i)) :
    (Iso.pi a).over = LexMod.Iso.pi (fun i => (a i).over) := rfl
@[simp] theorem Iso.pi_gen (a : ∀ i, (F i).Iso (G i)) :
    (Iso.pi a).gen = LexMod.Iso.pi (fun i => (a i).gen) := rfl
theorem Iso.pi_app (a : ∀ i, (F i).Iso (G i)) (U : S.Obj) :
    (Iso.pi a).app U = Bundle.Iso.pi (fun i => (a i).app U) := rfl

theorem Iso.pi_hom (a : ∀ i, (F i).Iso (G i)) :
    (Iso.pi a).hom = Hom.piMap fun i => (a i).hom := rfl

variable {A : VB S.X}

theorem Acyclic.pi (h : ∀ i, (F i).Acyclic A) :
    (BLex.pi F).Acyclic A :=
  LexMod.Acyclic.pi (F := fun i => (F i).over) h

theorem acyclic_pi_iff : (pi F).Acyclic A ↔ ∀ i, (F i).Acyclic A :=
  LexMod.acyclic_pi_iff (F := fun i => (F i).over)

theorem Exact.pi (h : ∀ i, (F i).Exact) : (BLex.pi F).Exact :=
  LexMod.Exact.pi (F := fun i => (F i).over) h

theorem exact_pi_iff : (pi F).Exact ↔ ∀ i, (F i).Exact :=
  LexMod.exact_pi_iff (F := fun i => (F i).over)

section
variable {K : Type} [CommRing K] [Over K S.X] [C.Tensor] {s : C.KLin K}

theorem IsLinear.pi (h : ∀ i, (F i).IsLinear s) :
    (BLex.pi F).IsLinear s :=
  LexMod.IsLinear.pi (F := fun i => (F i).over) h

theorem isLinear_pi_iff :
    (pi F).IsLinear s ↔ ∀ i, (F i).IsLinear s :=
  LexMod.isLinear_pi_iff (F := fun i => (F i).over)
end

end family
end OAI.NumberTheory.BSD.BLex
