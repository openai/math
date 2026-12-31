module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross

/-!
# Isomorphisms of claims anchored at source
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory DG DG.Brand LatticeModifications.Cache

variable {M C D : Type} [SmallCategory C] [SmallCategory D]

def PaySrc (a b : Row M C) (u : Brand C) : Prop :=
  ∃ e : a ≅ b, sig (Row.srcIso e) = u

namespace PaySrc

variable {a b c : Row M C} {u v : Brand C}

lemma fits (h : PaySrc a b u) : u.Fits a.src b.src :=
  by obtain ⟨e,rfl⟩ := h; exact Brand.fits _

lemma refl (a : Row M C) : PaySrc a a 1 :=
  ⟨Iso.refl _, sig_refl _⟩

lemma trans (h : PaySrc a b u) (k : PaySrc b c v) : PaySrc a c (u * v) := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨d,rfl⟩ := k
  exact ⟨e ≪≫ d,sig_trans (Row.srcIso e) (Row.srcIso d)⟩

lemma symm (h : PaySrc a b u) : PaySrc b a u⁻¹ := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨e.symm,sig_symm (Row.srcIso e)⟩

lemma map (h : PaySrc a b u) (F : C ⥤ D) :
    PaySrc (a.map F) (b.map F) (Brand.map F u) := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨Row.mapIso e F,sig_map F (Row.srcIso e)⟩

private lemma tgt_iso (F : C ⥤ D) (x y : C)
    (xx : Function.Injective (fun f : x ⟶ x => F.map f))
    (yy : Function.Injective (fun f : y ⟶ y => F.map f))
    (xy : Function.Surjective (fun f : x ⟶ y => F.map f))
    (yx : Function.Surjective (fun f : y ⟶ x => F.map f))
    (d : F.obj x ≅ F.obj y) :
    ∃ e : x ≅ y, F.map e.hom = d.hom := by
  obtain ⟨u,eu⟩ := xy d.hom
  obtain ⟨v,ev⟩ := yx d.inv
  refine ⟨⟨u,v,xx ?_,yy ?_⟩,eu⟩ <;> dsimp at * <;>
    rw [Functor.map_comp,eu,ev,CategoryTheory.Functor.map_id] <;> simp

lemma reflect (F : C ⥤ D) (P : C → Prop)
    (ff : ∀ {x y}, P x → P y → Function.Bijective (fun f : x ⟶ y => F.map f))
    (ha : a.Both P) (hb : b.Both P) (h : u.Fits a.src b.src)
    (k : PaySrc (a.map F) (b.map F) (Brand.map F u)) :
    PaySrc a b u := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨d,w⟩ := k
  have j := Brand.injective (w.trans (sig_map F e).symm)
  have s : F.map e.hom = d.hom.src := congrArg Iso.hom j.symm
  obtain ⟨t,r⟩ := tgt_iso F _ _ (ff ha.2 ha.2).1 (ff hb.2 hb.2).1
    (ff ha.2 hb.2).2 (ff hb.2 ha.2).2 (Row.tgtIso d)
  refine ⟨Row.isoMk e t (fun i => (ff ha.1 hb.2).1 ?_),rfl⟩
  beta_reduce
  rw [Functor.map_comp,Functor.map_comp,s,r]
  exact d.hom.comm i

variable {X Y Z : DGCat.{0}}
    {a b : Nick M X Y} {w : Brand (Enh X Y)}

lemma pre (h : PaySrc a b w) (f : Enh Z X) :
    PaySrc (a.pre f) (b.pre f) (Brand.pre f w) :=
  h.map (f.pre Y).h

lemma post (h : PaySrc a b w) (f : Enh Y Z) :
    PaySrc (a.post f) (b.post f) (Brand.post f w) :=
  h.map (f.post X.bar).h

lemma eval (h : PaySrc a b w) (x : X.Obj) :
    PaySrc (a.eval x) (b.eval x) (vertex x w) :=
  h.map (vert Y x).h

lemma change_eval (a : Nick M X Y) {x y : X.Obj} {u} (h : Fits u x y) :
    PaySrc (a.eval x) (a.eval y) (push a.src u) := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨a.plays.mapIso e, sig_map a.src.h e⟩

lemma moveRow (k : Row M C) {F G : C ⥤ D} (s : ∀ x, F.obj x ≅ G.obj x)
    (n : ∀ {x y} (f : x ⟶ y), F.map f ≫ (s y).hom = (s x).hom ≫ G.map f) :
    PaySrc (k.map F) (k.map G) (sig (s k.src)) :=
  ⟨Row.isoMk (s k.src) (s k.tgt) (fun m => n (k.cash m)), rfl⟩

lemma move (k : Row M X.Obj) {f g : Enh X Y} {u} (h : Fits u f g) :
    PaySrc (k.map f.h) (k.map g.h) (vertex k.src u) := by
  obtain ⟨e,rfl⟩ := h
  rw [← sig_vertex]
  exact moveRow (F := f.h) (G := g.h) k (fun x => vertexIso x e) (fun p => atV_nat e.hom p)

lemma change_pre (a : Nick M X Y) {f g : Enh Z X} {u} (h : Fits u f g) :
    PaySrc (a.pre f) (a.pre g) (Brand.post a.src u) := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨a.preChange e, sig_post a.src e⟩

lemma change_post (a : Nick M X Y) {f g : Enh Y Z} {u} (h : Fits u f g) :
    PaySrc (a.post f) (a.post g) (Brand.pre a.src u) := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨a.postChange e, sig_pre a.src e⟩

end PaySrc

lemma row_comp (k : Row M C) {E : Type} [SmallCategory E] (F : C ⥤ D) (G : D ⥤ E) :
    k.map (F ⋙ G) = (k.map F).map G := rfl

lemma row_id (k : Row M C) : k.map (𝟭 C) = k := rfl

lemma row_h {X Y Z : DGCat.{0}} (k : Row M X.Obj)
    (G : Enh Y Z) (F : Enh X Y) :
    k.map (G.comp F).h = (k.map F.h).map G.h := by
  rw [DGCat.Obj.comp_h, row_comp]

end OAI.NumberTheory.Langlands.ArithmeticShtukas
