module

public import OAI.NumberTheory.BSD.C06.Lex.Push
public import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C06.Lex.Scalars

/-!
# Products of section functors

`F.prod G`, `LexMod.pi F` are pointwise products, with morphisms and links.
Along with the biproduct injections and projections, we provide morphisms
into these objects (`Hom.prod`, `Hom.pi`). Morphisms out can be formed by
summing morphisms after projections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open AG ShaFiniteness ShaFiniteness.Stage

variable {S T : LexChart} {C D : Stage} {ι : Type} [Finite ι]

-- Two elementary facts about products in the target stage.
section

open Obj

theorem lexact_prodMap {X X' Y Y' Z Z' : C.Obj}
    {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} {f' : X' ⟶ₒ Y'} {g' : Y' ⟶ₒ Z'}
    (h : f.LExact g) (h' : f'.LExact g') :
    (f.prodMap f').LExact (g.prodMap g') := by
  refine ⟨fun _ _ e => Prod.ext
    (h.injective (congrArg Prod.fst e)) (h'.injective (congrArg Prod.snd e)), ?_⟩
  rw [Obj.Hom.exact_iff]
  intro y
  rw [Prod.ext_iff]
  change _ ↔ g y.1 = 0 ∧ g' y.2 = 0
  rw [← (Obj.Hom.exact_iff.mp h.exact), ← (Obj.Hom.exact_iff.mp h'.exact)]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.1, rfl⟩, ⟨x.2, rfl⟩⟩
  · rintro ⟨⟨x,k⟩, ⟨x',k'⟩⟩
    exact ⟨(x,x'), Prod.ext k k'⟩

theorem lexact_piMap {X Y Z : ι → C.Obj}
    {f : ∀ i, X i ⟶ₒ Y i} {g : ∀ i, Y i ⟶ₒ Z i}
    (h : ∀ i, (f i).LExact (g i)) :
    (Obj.Hom.piMap f).LExact (Obj.Hom.piMap g) := by
  refine ⟨fun _ _ e => funext fun i => (h i).injective (congrFun e i), ?_⟩
  rw [Obj.Hom.exact_iff]
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    exact funext fun i => (Obj.Hom.exact_iff.mp (h i).exact _).mp ⟨x i, rfl⟩
  · intro e
    have ys (i) := (Obj.Hom.exact_iff.mp (h i).exact (y i)).mpr (congrFun e i)
    choose x k using ys
    exact ⟨x, funext k⟩

end

section binary
variable (F G : LexMod S C)

/-- Binary biproduct. -/
@[implicit_reducible] def prod : LexMod S C where
  obj U := F.obj U ×ₒ G.obj U
  map U V f := (F.map U V f).prodMap (G.map U V f)
  map_id _ := by rw [map_id, map_id]; rfl
  map_comp U V W _ _ := by rw [F.map_comp U V W, G.map_comp U V W]; rfl
  map_add _ _ _ _ := by rw [map_add, map_add]; rfl
  map_ses U V W _ _ h := lexact_prodMap (F.map_ses U V W h) (G.map_ses U V W h)

theorem prod_obj (U) : (F.prod G).obj U = (F.obj U ×ₒ G.obj U) := rfl

theorem prod_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.prod G).map U V f = (F.map U V f).prodMap (G.map U V f) := rfl

theorem prod_hom {A B} (f : A ⟶ᵥ B) :
    (F.prod G).hom f = (F.hom f).prodMap (G.hom f) := rfl

theorem prod_pre (q : LexChart.Pre T S) :
    (F.prod G).pre q = (F.pre q).prod (G.pre q) := rfl

def fst : (F.prod G).Hom F := ⟨fun _ => Obj.fst .., fun _ _ _ => rfl⟩
def snd : (F.prod G).Hom G := ⟨fun _ => Obj.snd .., fun _ _ _ => rfl⟩

theorem fst_app (U) : (F.fst G).app U = Obj.fst _ _ := rfl
theorem snd_app (U) : (F.snd G).app U = Obj.snd _ _ := rfl

theorem fst_surjective (U) : Function.Surjective ((F.fst G).app U) :=
  fun x => ⟨(x,0), rfl⟩

theorem snd_surjective (U) : Function.Surjective ((F.snd G).app U) :=
  fun y => ⟨(0,y), rfl⟩

variable {F G} {H I : LexMod S C}

def Hom.prod (a : F.Hom G) (b : F.Hom H) : F.Hom (G.prod H) :=
  ⟨fun U => (a.app U).prod (b.app U), fun U V f => Obj.Hom.ext fun x =>
    Prod.ext (a.naturality_apply U V f x) (b.naturality_apply U V f x)⟩

theorem Hom.prod_app (a : F.Hom G) (b : F.Hom H) (U) :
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

def inl (F G : LexMod S C) : F.Hom (F.prod G) := F.id.prod 0
def inr (F G : LexMod S C) : G.Hom (F.prod G) := (0 : G.Hom F).prod G.id

theorem inl_app (F G : LexMod S C) (U) : (inl F G).app U = Obj.inl _ _ := rfl
theorem inr_app (F G : LexMod S C) (U) : (inr F G).app U = Obj.inr _ _ := rfl

section
variable (F G)

@[simp] theorem fst_inl : (fst F G).comp (inl F G) = F.id := rfl
@[simp] theorem fst_inr : (fst F G).comp (inr F G) = 0 := rfl
@[simp] theorem snd_inl : (snd F G).comp (inl F G) = 0 := rfl
@[simp] theorem snd_inr : (snd F G).comp (inr F G) = G.id := rfl

theorem prod_total :
    (inl F G).comp (fst F G) + (inr F G).comp (snd F G) = (F.prod G).id := by
  apply prod_ext <;> simp [Hom.comp_add, ← Hom.assoc]

end

theorem prod_coext {a b : (F.prod G).Hom H}
    (h : a.comp (inl F G) = b.comp (inl F G))
    (k : a.comp (inr F G) = b.comp (inr F G)) :
    a = b := by
  calc a = a.comp (F.prod G).id := rfl
       _ = b.comp (F.prod G).id := by
         rw [← prod_total]
         simp only [Hom.comp_add, ← Hom.assoc, h, k]
       _ = b := rfl

def Hom.prodMap (a : F.Hom H) (b : G.Hom I) : (F.prod G).Hom (H.prod I) :=
  (a.comp (fst F G)).prod (b.comp (snd F G))

theorem Hom.prodMap_app (a : F.Hom H) (b : G.Hom I) (U) :
    (a.prodMap b).app U = (a.app U).prodMap (b.app U) := rfl

def Iso.prod (a : F.Iso H) (b : G.Iso I) : (F.prod G).Iso (H.prod I) where
  app U := (a.app U).prod (b.app U)
  naturality := (a.hom.prodMap b.hom).naturality

theorem Iso.prod_app (a : F.Iso H) (b : G.Iso I) (U) :
    (a.prod b).app U = (a.app U).prod (b.app U) := rfl

theorem Iso.prod_hom (a : F.Iso H) (b : G.Iso I) :
    (a.prod b).hom = a.hom.prodMap b.hom := rfl

variable {A : VB S.X}

theorem Acyclic.prod (h : F.Acyclic A) (k : G.Acyclic A) :
    (F.prod G).Acyclic A :=
  acyclic_of_surj fun _ _ _ _ s =>
    (h.short s).surjective.prodMap (k.short s).surjective

theorem acyclic_prod_iff : (F.prod G).Acyclic A ↔ F.Acyclic A ∧ G.Acyclic A :=
  ⟨fun h => ⟨h.of_surjective (fst F G) (fun _ => fst_surjective F G _),
              h.of_surjective (snd F G) (fun _ => snd_surjective F G _)⟩,
   fun h => h.1.prod h.2⟩

theorem Exact.prod (h : F.Exact) (k : G.Exact) : (F.prod G).Exact :=
  fun _ => (h _).prod (k _)

theorem exact_prod_iff : (F.prod G).Exact ↔ F.Exact ∧ G.Exact := by
  simp only [Exact, acyclic_prod_iff, forall_and]

section
variable {K : Type} [CommRing K] [Over K S.X] {s : C.Scalars K}

theorem IsLinear.prod (h : F.IsLinear s) (k : G.IsLinear s) :
    (F.prod G).IsLinear s :=
  isLinear_iff.mpr (RingHom.ext fun _ => prod_ext
    (by rw [Hom.scalarInt_comm, Hom.scalarExt_comm, h.scalarInt_eq])
    (by rw [Hom.scalarInt_comm, Hom.scalarExt_comm, k.scalarInt_eq]))

theorem isLinear_prod_iff :
    (F.prod G).IsLinear s ↔ F.IsLinear s ∧ G.IsLinear s :=
  ⟨fun h => ⟨h.of_surjective (fst F G) (fst_surjective F G),
              h.of_surjective (snd F G) (snd_surjective F G)⟩,
   fun h => h.1.prod h.2⟩
end

namespace Link
variable {P : AddFun C D} [P.LExact] {f g h i : LexMod S D}
variable (l : Link P F f) (m : Link P G g)

@[xfer] def prod : Link P (F.prod G) (f.prod g) where
  app U := ((l.link U).prod (m.link U)).iso
  naturality U V a := ((l.rel_mapObj U V a).prodMap (m.rel_mapObj U V a)).comm

theorem prod_link (U) :
    (l.prod m).link U = (l.link U).prod (m.link U) := rfl

@[xfer] theorem rel_fst : (l.prod m).relHom l (fst F G) (fst f g) :=
  fun U => (l.link U).rel_fst (m.link U)

@[xfer] theorem rel_snd : (l.prod m).relHom m (snd F G) (snd f g) :=
  fun U => (l.link U).rel_snd (m.link U)

@[xfer] theorem rel_inl : l.relHom (l.prod m) (inl F G) (inl f g) :=
  fun U => (l.link U).rel_inl (m.link U)

@[xfer] theorem rel_inr : m.relHom (l.prod m) (inr F G) (inr f g) :=
  fun U => (l.link U).rel_inr (m.link U)

variable {l m} {r : Link P H h} {s : Link P I i}

@[xfer] theorem relHom.prod {a b c d}
    (h : l.relHom m a b) (k : l.relHom r c d) :
    l.relHom (m.prod r) (a.prod c) (b.prod d) :=
  fun U => (h U).prod (k U)

@[xfer] theorem relHom.prodMap {a b c d}
    (h : l.relHom r a b) (k : m.relHom s c d) :
    (l.prod m).relHom (r.prod s) (a.prodMap c) (b.prodMap d) :=
  fun U => (h U).prodMap (k U)

@[xfer] theorem relIso.prod {a b c d}
    (h : l.relIso r a b) (k : m.relIso s c d) :
    (l.prod m).relIso (r.prod s) (a.prod c) (b.prod d) :=
  h.hom.prodMap k.hom

end Link

end binary

section family
variable (F : ι → LexMod S C)

/-- Finite biproduct. -/
@[implicit_reducible] def pi : LexMod S C where
  obj U := C.pi fun i => (F i).obj U
  map U V f := Obj.Hom.piMap fun i => (F i).map U V f
  map_id _ := by simp only [map_id]; rfl
  map_comp U V W _ _ := by simp only [map_comp _ U V W]; rfl
  map_add _ _ _ _ := by simp only [map_add]; rfl
  map_ses U V W _ _ h := lexact_piMap fun i => (F i).map_ses U V W h

theorem pi_obj (U) : (pi F).obj U = C.pi fun i => (F i).obj U := rfl

theorem pi_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (pi F).map U V f = Obj.Hom.piMap fun i => (F i).map U V f := rfl

theorem pi_hom {A B} (f : A ⟶ᵥ B) :
    (pi F).hom f = Obj.Hom.piMap fun i => (F i).hom f := rfl

theorem pi_pre (q : LexChart.Pre T S) :
    (pi F).pre q = pi fun i => (F i).pre q := rfl

def piEval (i) : (pi F).Hom (F i) :=
  ⟨fun _ => Obj.eval _ i, fun _ _ _ => rfl⟩

theorem piEval_app (i) (U) : (piEval F i).app U = Obj.eval _ i := rfl

theorem piEval_surjective (i) (U) : Function.Surjective ((piEval F i).app U) := by
  classical
  exact fun x => ⟨Obj.single _ i x, Obj.single_apply_same (A := fun i => (F i).obj U) i x⟩

variable {F} {G : ι → LexMod S C} {H : LexMod S C}

def Hom.pi (a : ∀ i, H.Hom (F i)) : H.Hom (LexMod.pi F) :=
  ⟨fun U => Obj.Hom.pi fun i => (a i).app U,
    fun U V f => Obj.Hom.ext fun x => funext fun i => (a i).naturality_apply U V f x⟩

theorem Hom.pi_app (a : ∀ i, H.Hom (F i)) (U) :
    (Hom.pi a).app U = Obj.Hom.pi fun i => (a i).app U := rfl

@[simp] theorem piEval_pi (a : ∀ i, H.Hom (F i)) (i) :
    (piEval F i).comp (Hom.pi a) = a i := rfl

theorem pi_ext {a b : H.Hom (pi F)}
    (h : ∀ i, (piEval F i).comp a = (piEval F i).comp b) :
    a = b :=
  congrArg Hom.pi (funext h)

section
variable (F) [DecidableEq ι]

def single (i) : (F i).Hom (pi F) where
  app U := Obj.single (fun i => (F i).obj U) i
  naturality U V f := Obj.Hom.ext fun x => funext fun j => by
    change (Obj.single (fun i => (F i).obj V) i _) j =
      (F j).map U V f ((Obj.single (fun i => (F i).obj U) i x) j)
    by_cases h : j = i
    · subst j; rw [Obj.single_apply_same, Obj.single_apply_same]; rfl
    · rw [Obj.single_apply_of_ne h, Obj.single_apply_of_ne h, _root_.map_zero]

theorem single_app (i) (U) : (single F i).app U = Obj.single (fun i => (F i).obj U) i := rfl

@[simp] theorem piEval_single (i) :
    (piEval F i).comp (single F i) = (F i).id :=
  Hom.ext fun U => Obj.Hom.ext fun x =>
    Obj.single_apply_same (A := fun i => (F i).obj U) i x

@[simp] theorem piEval_single_ne {i j} (h : i ≠ j) :
    (piEval F i).comp (single F j) = 0 :=
  Hom.ext fun U => Obj.Hom.ext fun x =>
    Obj.single_apply_of_ne (A := fun i => (F i).obj U) h x

end

theorem pi_total {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → LexMod S C) :
    ∑ i, (single F i).comp (piEval F i) = (pi F).id := by
  apply Hom.ext
  intro U
  rw [Hom.sum_app]
  apply Obj.Hom.ext
  intro x
  rw [Obj.Hom.sum_apply]
  exact Obj.sum_single (A := fun i => (F i).obj U) x

theorem pi_coext [DecidableEq ι] {a b : (pi F).Hom H}
    (h : ∀ i, a.comp (single F i) = b.comp (single F i)) :
    a = b := by
  let := Fintype.ofFinite ι
  apply Hom.ext
  intro U
  apply Obj.Hom.ext
  intro x
  rw [← Obj.sum_single (A := fun i => (F i).obj U) x, _root_.map_sum, _root_.map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    DFunLike.congr_fun (congrArg (fun a => a.app U) (h i)) (x i)

def Hom.piMap (a : ∀ i, (F i).Hom (G i)) : (LexMod.pi F).Hom (LexMod.pi G) :=
  Hom.pi fun i => (a i).comp (piEval F i)

theorem Hom.piMap_app (a : ∀ i, (F i).Hom (G i)) (U) :
    (Hom.piMap a).app U = Obj.Hom.piMap fun i => (a i).app U := rfl

def Iso.pi (a : ∀ i, (F i).Iso (G i)) : (LexMod.pi F).Iso (LexMod.pi G) where
  app U := Obj.Iso.pi fun i => (a i).app U
  naturality := (Hom.piMap fun i => (a i).hom).naturality

theorem Iso.pi_app (a : ∀ i, (F i).Iso (G i)) (U) :
    (Iso.pi a).app U = Obj.Iso.pi fun i => (a i).app U := rfl

theorem Iso.pi_hom (a : ∀ i, (F i).Iso (G i)) :
    (Iso.pi a).hom = Hom.piMap fun i => (a i).hom := rfl

variable {A : VB S.X}

theorem Acyclic.pi (h : ∀ i, (F i).Acyclic A) :
    (LexMod.pi F).Acyclic A := by
  refine acyclic_of_surj fun _ _ _ _ s y => ?_
  choose x k using fun i => ((h i).short s).surjective (y i)
  exact ⟨x, funext k⟩

theorem acyclic_pi_iff : (pi F).Acyclic A ↔ ∀ i, (F i).Acyclic A :=
  ⟨fun h i => h.of_surjective (piEval F i) (fun _ => piEval_surjective F i _), Acyclic.pi⟩

theorem Exact.pi (h : ∀ i, (F i).Exact) : (LexMod.pi F).Exact :=
  fun _ => Acyclic.pi fun i => h i _

theorem exact_pi_iff : (pi F).Exact ↔ ∀ i, (F i).Exact :=
  ⟨fun h i A => acyclic_pi_iff.mp (h A) i, Exact.pi⟩

section
variable {K : Type} [CommRing K] [Over K S.X] {s : C.Scalars K}

theorem IsLinear.pi (h : ∀ i, (F i).IsLinear s) :
    (LexMod.pi F).IsLinear s :=
  isLinear_iff.mpr (RingHom.ext fun _ => pi_ext fun i => by
    rw [Hom.scalarInt_comm, Hom.scalarExt_comm, (h i).scalarInt_eq])

theorem isLinear_pi_iff :
    (pi F).IsLinear s ↔ ∀ i, (F i).IsLinear s :=
  ⟨fun h i => h.of_surjective (piEval F i) (piEval_surjective F i), IsLinear.pi⟩
end

namespace Link

variable {P : AddFun C D} [P.LExact] {f g : ι → LexMod S D}
variable (l : ∀ i, Link P (F i) (f i))

@[xfer] def pi : Link P (LexMod.pi F) (LexMod.pi f) where
  app U := (AddFun.Link.pi fun i => (l i).link U).iso
  naturality U V a := (AddFun.Link.rel_piMap fun i => (l i).rel_mapObj U V a).comm

theorem pi_link (U) :
    (pi l).link U = AddFun.Link.pi fun i => (l i).link U := rfl

@[xfer] theorem rel_piEval (i) :
    (pi l).relHom (l i) (piEval F i) (piEval f i) :=
  fun U => AddFun.Link.rel_eval (fun j => (l j).link U) i

@[xfer] theorem rel_single [DecidableEq ι] (i) :
    (l i).relHom (pi l) (single F i) (single f i) :=
  fun U => AddFun.Link.rel_single (fun j => (l j).link U) i

variable {l} {m : ∀ i, Link P (G i) (g i)}

@[xfer] theorem rel_pi {h : LexMod S D} {r : Link P H h}
    {a : ∀ i, H.Hom (F i)} {b : ∀ i, h.Hom (f i)}
    (k : ∀ i, r.relHom (l i) (a i) (b i)) :
    r.relHom (pi l) (Hom.pi a) (Hom.pi b) :=
  fun U => AddFun.Link.rel_pi fun i => k i U

@[xfer] theorem rel_piMap {a : ∀ i, (F i).Hom (G i)} {b : ∀ i, (f i).Hom (g i)}
    (k : ∀ i, (l i).relHom (m i) (a i) (b i)) :
    (pi l).relHom (pi m) (Hom.piMap a) (Hom.piMap b) :=
  fun U => AddFun.Link.rel_piMap fun i => k i U

@[xfer] theorem rel_piIso {a : ∀ i, (F i).Iso (G i)} {b : ∀ i, (f i).Iso (g i)}
    (k : ∀ i, (l i).relIso (m i) (a i) (b i)) :
    (pi l).relIso (pi m) (Iso.pi a) (Iso.pi b) :=
  rel_piMap fun i => (k i).hom

end Link
end family
end OAI.NumberTheory.BSD.LexMod

-- Enable recursive link synthesis on section-functor expressions.
attribute [xfer low] OAI.NumberTheory.BSD.LexMod.Link.pre OAI.NumberTheory.BSD.LexMod.Link.link
