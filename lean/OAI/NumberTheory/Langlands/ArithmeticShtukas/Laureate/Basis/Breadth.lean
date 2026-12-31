module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Trial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Torch

/-!
# Bootstrapping a displayed identification from small to big generators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG

open LatticeModifications DG.Brand

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

namespace Basis

variable {F H : Enh A B} {D : Enh B C}
variable (b : Basis m p v) (c : Rich m q) (d : Rich m r)
include b c d

/-- To descend a displayed comparison, test pointwise. -/
lemma descend (f : Speed p q k F) (g : Speed p q l H) (e : Speed q r 1 D)
    {z} (h : Fits z (D.comp F) (D.comp H))
    (pt : ∀ i, ∃ t, Fits t (F.ob (v.obj i)) (H.ob (v.obj i)) ∧
      push D t = vertex (v.obj i) z) :
    ∃ a, Fits a F H ∧ post D a = z := by
  choose t k y using pt
  obtain ⟨a,x,w⟩ := b.word c f g t k (fun i j u => by
    apply (b.bright.map f).reflect e i j (k i) (k j)
    rw [y,y]
    have s := vertex_natural h (v.map u)
    rw [D.comp_h_map,D.comp_h_map] at s
    exact s)
  exact ⟨a,x,b.word_ext d (f.post e) (g.post e) (x.post D) h (fun i => by
    rw [vertex_post,w,y])⟩

variable {R : Graph} {u : R.Rep A.Obj} {w : R.Rep B.Obj}


/-- Displayed isomorphisms on big generators descend to actual isomorphisms
if they descend on a subset of vertices which themselves carry a basis.
No compatibilities of the two bases are needed on edges. -/
lemma breadth (g : Basis m p u) (ι : G.Obj → R.Obj)
    (same : ∀ i, v.obj i = u.obj (ι i))
    (f : Speed p q k F) (e : Speed q r 1 D)
    {s} (h : Path (u.post (D.comp F).h) (w.post D.h) s)
    (pt : ∀ i, ∃ t, Fits t (F.ob (u.obj (ι i))) (w.obj (ι i)) ∧
      push D t = s (ι i)) :
    ∃ a, Path (u.post F.h) w a ∧ ∀ j, push D (a j) = s j := by
  obtain ⟨H,t,y⟩ := g.solution c d e ⟨f.post e,h⟩
  obtain ⟨z,l,x⟩ := g.compare d ⟨f.post e,h⟩ (y.post e)
  obtain ⟨a,fw,rfl⟩ := b.descend c d f y.speed e l (fun i => by
    rw [same]
    obtain ⟨_,q,m⟩ := pt i
    exact ⟨_, q.trans (y.path.fits _).symm, by rw [map_mul,m,← x,map_inv,mul_inv_cancel_right]⟩)
  exact ⟨_, (Path.vertex fw u).trans y.path,
    fun j => by rw [map_mul,← vertex_post,x]⟩

end Basis

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
