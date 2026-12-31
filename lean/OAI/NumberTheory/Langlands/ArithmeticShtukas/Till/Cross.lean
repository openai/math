module

public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
public import OAI.NumberTheory.Langlands.DG.Whisk

/-!
# Arrow-level comparisons

Use the same notion as `Sweep.IsoArrow` without its dependencies here.
For transporting T and S receipts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

open DG CategoryTheory

variable {C D : Type} [SmallCategory C] [SmallCategory D]

def Sq {a b c d : C} (f : a ⟶ b) (g : c ⟶ d) : Prop :=
  ∃ (i : a ≅ c) (j : b ≅ d), f ≫ j.hom = i.hom ≫ g

variable {a b c d e p : C} {f : a ⟶ b} {g : c ⟶ d} {h : e ⟶ p}

lemma Sq.refl (f : a ⟶ b) : Sq f f :=
  ⟨Iso.refl _, Iso.refl _, by simp⟩

lemma Sq.of_eq {g : a ⟶ b} (e : f = g) : Sq f g := by subst g; exact Sq.refl f

lemma Sq.symm (fg : Sq f g) : Sq g f := by
  obtain ⟨i,j,e⟩ := fg
  exact ⟨i.symm,j.symm,by rw [← cancel_mono j.hom]; simp [e]⟩

lemma Sq.trans (fg : Sq f g) (gh : Sq g h) : Sq f h := by
  obtain ⟨i,j,e⟩ := fg
  obtain ⟨k,l,x⟩ := gh
  refine ⟨i ≪≫ k, j ≪≫ l, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, e]
  rw [Category.assoc, x, Category.assoc]

lemma Sq.map (fg : Sq f g) (F : C ⥤ D) : Sq (F.map f) (F.map g) := by
  obtain ⟨i,j,e⟩ := fg
  exact ⟨F.mapIso i, F.mapIso j, by simpa using congrArg F.map e⟩

variable {X Y Z : DGCat.{0}} {x y x' y' : X.Obj} {F G H K : Enh X Y}
  {u : F ⟶ G} {v : H ⟶ K} {q : x ⟶ y} {r : x' ⟶ y'}

/-- Action on arrows (`Bow.act` convention). -/
def cross (u : F ⟶ G) (q : x ⟶ y) : F.ob x ⟶ G.ob y :=
  F.h.map q ≫ atV u y

lemma Sq.cross_right (e : Sq q r) (u : F ⟶ G) : Sq (cross u q) (cross u r) := by
  obtain ⟨i,j,e⟩ := e
  refine ⟨F.h.mapIso i, G.h.mapIso j, ?_⟩
  unfold cross
  change (_ ≫ _) ≫ G.h.map j.hom = F.h.map i.hom ≫ _
  rw [Category.assoc, ← atV_nat, ← Category.assoc, ← Functor.map_comp, e,
    Functor.map_comp, Category.assoc]

lemma Sq.cross_left (e : Sq u v) (q : x ⟶ y) : Sq (cross u q) (cross v q) := by
  obtain ⟨i,j,e⟩ := e
  refine ⟨isoV i x, isoV j y, ?_⟩
  unfold cross
  change (_ ≫ _) ≫ atV j.hom y = atV i.hom x ≫ _
  rw [Category.assoc, ← atV_comp, e, atV_comp, atV_nat_assoc]

lemma cross_pre (u : F ⟶ G) (s : Enh Z X) {a b : Z.Obj} (q : a ⟶ b) :
    cross (preMap s u) q = cross u (s.h.map q) := by
  unfold cross
  rw [atV_preMap, DGCat.Obj.comp_h_map]
  rfl

lemma cross_post (u : F ⟶ G) (s : Enh Y Z) (q : x ⟶ y) :
    cross (postMap s u) q = s.h.map (cross u q) := by
  unfold cross
  rw [atV_postMap, Functor.map_comp, DGCat.Obj.comp_h_map]

/-- Idempotent splitting onto a given object (`Collect.shard` order). -/
def Cut {a : C} (s : a ⟶ a) (b : C) : Prop :=
  ∃ (i : b ⟶ a) (j : a ⟶ b), i ≫ j = 𝟙 _ ∧ j ≫ i = s

variable {s : a ⟶ a} {t : c ⟶ c}

lemma Cut.map (h : Cut s b) (F : C ⥤ D) :
    Cut (F.map s) (F.obj b) := by
  obtain ⟨i,j,e,r⟩ := h
  exact ⟨F.map i,F.map j,by rw [← Functor.map_comp, e, F.map_id],
    by rw [← Functor.map_comp, r]⟩

lemma Cut.iso (h : Cut s b) (v : b ≅ d) : Cut s d := by
  obtain ⟨i,j,e,r⟩ := h
  refine ⟨v.inv ≫ i,j ≫ v.hom, ?_, by simp [r]⟩
  rw [Category.assoc, ← Category.assoc i, e, Category.id_comp, Iso.inv_hom_id]

lemma Cut.conj (h : Cut s b) (v : a ≅ c) (p : s ≫ v.hom = v.hom ≫ t) : Cut t b := by
  obtain ⟨i,j,e,r⟩ := h
  refine ⟨i ≫ v.hom,v.inv ≫ j,by simp [e],?_⟩
  rw [Category.assoc, ← Category.assoc j, r, p, v.inv_hom_id_assoc]

lemma Sq.nat {F G : C ⥤ D} (i : F ≅ G) (f : a ⟶ b) : Sq (F.map f) (G.map f) :=
  ⟨i.app _, i.app _, i.hom.naturality _⟩

lemma Cut.pull (k : Cut t b) (i : a ≅ c) (p : s ≫ i.hom = i.hom ≫ t) : Cut s b :=
  k.conj i.symm (by rw [← cancel_epi i.hom, ← Category.assoc, ← p]; simp)

lemma Cut.eval {t : F ⟶ F} (h : Cut t G) (x : X.Obj) :
    Cut (atV t x) (G.ob x) :=
  h.map (vert (K := X.bar) Y x).h

lemma Sq.eval (h : Sq u v) (x : X.Obj) :
    Sq (atV u x) (atV v x) :=
  h.map (vert (K := X.bar) Y x).h

lemma Sq.move (u : F ⟶ G) (i : x ≅ y) : Sq (atV u x) (atV u y) :=
  ⟨F.h.mapIso i, G.h.mapIso i, (atV_nat u i.hom).symm⟩

lemma Cut.pre {t : F ⟶ F} (h : Cut t G) (s : Enh Z X) :
    Cut (preMap s t) (G.comp s) := by
  obtain ⟨i,j,e,g⟩ := h
  exact ⟨preMap s i, preMap s j, by rw [← preMap_comp, e, preMap_id],
    by rw [← preMap_comp, g]⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till
