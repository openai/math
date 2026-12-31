module

public import OAI.NumberTheory.Langlands.AG.GD.GDAcyclic
import OAI.NumberTheory.Langlands.SpacePullback
import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-! # Cones and comparison -/

public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD
open Space

variable {k : Type} [CommRing k] {X Y U V S T : Space k} {G : GD X} {H : GD Y}

variable {c : U ⟶ T} {f : U ⟶ X} {A : CommAlgCat.{0} k}

namespace Cone

lemma cover (hc : ZarSurj c) (p : S ⟶ T) : ZarSurj (pb.snd c p) := by
  intro _ s
  apply (hc (p.app s)).mono
  rintro _ φ ⟨u,e⟩
  exact ⟨⟨(u,S.map φ s),e.trans (p.naturality φ s).symm⟩,rfl⟩

private lemma reverse (G : GD X) {a b d : G.arr A} (h i) :
    G.comp a (G.comp b d h) i =
    G.comp (G.comp a b (by simpa using i)) d (by simpa using h) := (G.assoc ..).symm

private lemma cancel (G : GD X) {a b d : G.arr A} {h i}
    (e : G.comp a b h = G.comp a d i) : b = d := by
  have z := G.comp_congr (a := G.inv.app a) (h := by simp) (h' := by simp) rfl e
  simpa [reverse] using z

variable {M : Map (pair c) G f} {p : S ⟶ T} {y y' : S ⟶ X}

@[expose] def mor (z : Cone M p y) : pb c p ⟶ G.arr where
  app x := z.leg x.val.1 x.val.2 x.property
  naturality _ _ := (z.natural ..).symm

lemma src (z : Cone M p y) : z.mor ≫ G.src = pb.fst .. ≫ f :=
  hom_ext fun _ _ => (z.edge ..).src

lemma tgt (z : Cone M p y) : z.mor ≫ G.tgt = pb.snd .. ≫ y :=
  hom_ext fun _ _ => (z.edge ..).tgt

def pre (z : Cone M p y) (d : V ⟶ S) : Cone M (d ≫ p) (d ≫ y) where
  leg u s h := z.leg u _ h
  edge u s h := z.edge u _ h
  natural φ u s h := by simp only [z.natural, Hom.naturality]
  comp u v s h i := z.comp ..

set_option backward.isDefEq.respectTransparency.types false in
private def diff (z : Cone M p y) (z' : Cone M p y') : pb c p ⟶ G.arr where
  app x := G.comp (G.inv.app (z.mor.app x)) (z'.mor.app x) ((z.edge ..).inv.link (z'.edge ..))
  naturality φ x := by simp only [Hom.naturality, map_comp]

private lemma diff_edge (z : Cone M p y) (z' : Cone M p y') (x : pb c p A) :
    G.Edge ((diff z z').app x) (y.app x.val.2) (y'.app x.val.2) :=
  (z.edge ..).inv.comp (z'.edge ..)

set_option backward.isDefEq.respectTransparency.types false in
private lemma diff_comp (z : Cone M p y) (z' : Cone M p y') (u : U A) s h e :
    G.comp (z.leg u s h) ((diff z z').app ⟨(u,s),h⟩) e = z'.leg u s h := by
  change G.comp _ (G.comp (G.inv.app (z.leg u s h)) (z'.leg u s h) _) _ = _
  simp [reverse]

lemma compare [ZariskiSep X] [Zariski G.arr] (hc : ZarSurj c)
    (z : Cone M p y) (z' : Cone M p y') :
    ∃ a : S ⟶ G.arr, a ≫ G.src = y ∧ a ≫ G.tgt = y' := by
  have kernel {A} (x w : pb c p A) (e : (pb.snd c p).app x = (pb.snd c p).app w) :
      (diff z z').app x = (diff z z').app w := by
    rcases x with ⟨⟨u,s⟩,h⟩
    rcases w with ⟨⟨v,t⟩,i⟩
    change s = t at e
    subst t
    apply cancel G (a := z.leg u s h) (h := (z.edge ..).link (diff_edge ..))
      (i := (z.edge ..).link (diff_edge ..))
    rw [diff_comp]
    have r := h.trans i.symm
    simp only [← z.comp u v s r i, assoc, diff_comp, z'.comp]
  obtain ⟨a,e⟩ := (cover hc p).exists_desc (diff z z') kernel
  refine ⟨a,(cover hc p).hom_ext ?_,(cover hc p).hom_ext ?_⟩
  · rw [← Category.assoc,e]
    exact hom_ext fun _ x => (diff_edge z z' x).src
  · rw [← Category.assoc,e]
    exact hom_ext fun _ x => (diff_edge z z' x).tgt


variable {T' : Space k} {c' : V ⟶ T'} {f' : V ⟶ X} {M' : Map (pair c') G f'}
  {b : T ⟶ T'} {v : U ⟶ V}

set_option backward.isDefEq.respectTransparency.types false in
def restrict (eb : v ≫ c' = c ≫ b)
    (σ : Transform M ((pairMap eb).trans M')) (z : Cone M' (p ≫ b) y) :
    Cone M p y := by
  have w {A} {u : U A} {s} (h : c.app u = p.app s) :
      c'.app (v.app u) = (p ≫ b).app s := by rw [← comp_app,eb]; simp [h]
  refine {
    leg := fun u s h => G.comp (σ.obj.app u) (z.leg (v.app u) s (w h))
      ((σ.edge u).link (z.edge ..))
    edge := fun _ _ _ => (σ.edge _).comp (z.edge ..)
    natural := fun _ _ _ _ => by simp only [map_comp,z.natural,Hom.naturality]
    comp := ?_ }
  intro A x x' s h i
  rw [reverse]
  have e := σ.natural ⟨(x,x'),h⟩
  change G.comp (σ.obj.app x) (M'.cross (v.app x) (v.app x')
    ((w (h.trans i)).trans (w i).symm)) _ = G.comp (M.cross x x' h) (σ.obj.app x') _ at e
  simp only [← e, assoc, z.comp]

end OAI.NumberTheory.Langlands.AG.GD.Cone
