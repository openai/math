module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Board
import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Lifting positive arrows from the grid

Window respects postcomposition to new coefficients, and lifts arrows and
isomorphisms under positive observation. Here "positive" can be as general as
a class with no negative Hom.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open _root_.CategoryTheory DG LatticeModifications

namespace Sheet
open DG.Graph.Rep

variable {G : DG.Graph} {T : Type} [SmallCategory T] [Preadditive T]
  {K : Shape} (p : Sheet G T) (r : Rees.Curtain T K)
  {C D : DGCat.{0}}

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

lemma window_app {x y : G.Rep (Diag K D)} (f : x ⟶ y) (v : p.Node) :
    ((p.window r D).map f).app v = atV (f.app v.i) (r.vertex v.t) :=
  r.view_app ..

omit [Preadditive T] in
private lemma map_eq {F G : T ⥤ D.Obj} (e : F = G) {s t : T} (k : s ⟶ t) :
    HEq (F.map k) (G.map k) := by
  cases e
  rfl

private lemma post_test (X : Diag K C) (F : Enh C D) {s t : T} (k : s ⟶ t) :
    ((r.view D).obj (F.comp X)).map k = F.h.map (((r.view C).obj X).map k) :=
  eq_of_heq (map_eq (r.view_comp X F) k)

private lemma post_stroke {X Y : Diag K C} (F : Enh C D) (f : X ⟶ Y) (t : T) :
    ((r.view D).map ((F.post K).h.map f)).app t = F.h.map (((r.view C).map f).app t) := by
  rw [r.view_app, r.view_app]
  exact atV_post_enh ..

lemma window_post_map (x : G.Rep (Diag K C)) (F : Enh C D) {v w} (e : p.Edge v w) :
    ((p.window r D).obj (x.post (F.post K).h)).map e =
      F.h.map (((p.window r C).obj x).map e) := by
  cases e with
  | test i k _ _ => exact post_test r (x.obj i) F k
  | stroke e t _ _ => exact post_stroke r F (x.map e) t

def windowPost (x : G.Rep (Diag K C)) (F : Enh C D) :
    (p.window r D).obj (x.post (F.post K).h) ≅ ((p.window r C).obj x).post F.h :=
  isoMk (fun _ => Iso.refl _) fun e =>
    (Category.comp_id _).trans
      ((window_post_map p r x F e).trans (Category.id_comp _).symm)

variable {p r}

def Quiet (z z' : p.grid.Rep D.Obj) : Prop :=
  ∀ v w, D.NoNeg (z.obj v) (z'.obj w)

omit [Preadditive T] in
lemma Quiet.iso [Stable D] {z z' w w' : p.grid.Rep D.Obj}
    (h : Quiet z z') (i : z ≅ w) (j : z' ≅ w') : Quiet w w' :=
  fun v w => (h v w).of_iso (isoAt i v) (isoAt j w)


variable [Linear ℚ T] [Stable D]

lemma on_inj {P : T → Prop} (high : r.Resolves P) {X Y : Diag K D}
    (quiet : r.Confined P X Y) {f g : X ⟶ Y}
    (h : ∀ t, P t → ((r.view D).map f).app t = ((r.view D).map g).app t) : f = g := by
  obtain ⟨_, spec⟩ := high
  exact ((spec D).bijective quiet).injective
    (NatTrans.ext (funext fun t => h t.val t.ok))

lemma on_full {P : T → Prop} (high : r.Resolves P) {X Y : Diag K D}
    (quiet : r.Confined P X Y)
    (f : ∀ t, P t → (((r.view D).obj X).obj t ⟶ ((r.view D).obj Y).obj t))
    (nat : ∀ {t u} (k : t ⟶ u) (ht : P t) (hu : P u),
      ((r.view D).obj X).map k ≫ f u hu = f t ht ≫ ((r.view D).obj Y).map k) :
    ∃ g : X ⟶ Y, ∀ t (ht : P t), ((r.view D).map g).app t = f t ht := by
  obtain ⟨_, spec⟩ := high
  obtain ⟨g, hg⟩ := ((spec D).bijective quiet).surjective
    ⟨fun t => f t.val t.ok, fun t u k => nat k t.ok u.ok⟩
  exact ⟨g, fun t ht => NatTrans.congr_app hg ⟨t,ht⟩⟩

variable {x y : G.Rep (Diag K D)} (c : p.Clear r)

include c

lemma Clear.bijective (quiet : Quiet ((p.window r D).obj x) ((p.window r D).obj y)) :
    Function.Bijective ((p.window r D).map (X := x) (Y := y)) := by
  have pos (i) : r.Confined (p.live i) (x.obj i) (y.obj i) :=
    fun t u ht hu => quiet ⟨i,t,ht⟩ ⟨i,u,hu⟩
  constructor
  · intro f g h
    exact hom_ext fun i => on_inj (c.single i) (pos i)
      (fun t ht => congrArg (fun a => a.app ⟨i,t,ht⟩) h)
  · intro f
    choose g hg using fun i => on_full (c.single i) (pos i)
      (fun t ht => f.app ⟨i,t,ht⟩)
      (fun k ht hu => f.naturality (.test i k ht hu))
    refine ⟨⟨g, ?_⟩, hom_ext fun v => hg v.i v.t v.ok⟩
    intro i j e
    refine on_inj (X := x.obj i) (Y := y.obj j) (c.both i j)
      (fun t u ht hu => quiet ⟨i,t,ht.1⟩ ⟨j,u,hu.2⟩) ?_
    intro t ht
    rw [Functor.map_comp, Functor.map_comp, NatTrans.comp_app,
      NatTrans.comp_app, hg i t ht.1, hg j t ht.2]
    exact f.naturality (.stroke e t ht.1 ht.2)

lemma Clear.iso (quiet : Quiet ((p.window r D).obj x) ((p.window r D).obj y))
    (e : (p.window r D).obj x ≅ (p.window r D).obj y) : Nonempty (x ≅ y) := by
  obtain ⟨f, hf⟩ := (c.bijective quiet).surjective e.hom
  obtain ⟨g, hg⟩ := (c.bijective (quiet.iso e e.symm)).surjective e.inv
  refine ⟨⟨f,g,?_,?_⟩⟩
  · apply (c.bijective (quiet.iso (.refl _) e.symm)).injective
    simp [hf,hg]
  · apply (c.bijective (quiet.iso e (.refl _))).injective
    simp [hf,hg]

end Sheet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
