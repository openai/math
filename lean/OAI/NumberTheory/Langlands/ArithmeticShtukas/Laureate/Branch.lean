module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Trial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Torch

/-!
# Adding edges to a priced basis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open LatticeModifications DG.Brand

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

def wires {E : G.Obj → G.Obj → Type} (f : ∀ {i j}, E i j → G.edge i j) :
    (Graph.mk _ E).Map G := ⟨id, fun e => f e⟩

variable {E : G.Obj → G.Obj → Type} (f : ∀ {i j}, E i j → G.edge i j)
variable (b : Basis m p (v.pre (wires f)))
include b

private lemma extend (c : Rich m q) (d : Rich m r)
    {D : Enh B C} (e : Speed q r 1 D) {y : G.Rep B.Obj}
    {H : Enh A C} (h : Speed p r k H)
    {u} (x : Path (v.post H.h) (y.post D.h) u) :
    ∃ F, Speed p q k F ∧ Nonempty (v.post F.h ≅ y) := by
  have w : Runner p r k (v.pre (wires f)) ((y.pre (wires f)).post D.h) H u :=
    ⟨h,x.fits,fun g => x.natural (f g)⟩
  obtain ⟨F,t,a⟩ := b.solution c d e w
  obtain ⟨z,l,m⟩ := b.compare d (a.post e) w
  have g := (Path.vertex l v).trans x
  change Path _ _ (fun i => vertex (v.obj i) z * u i) at g
  have funEq : (fun i => vertex (v.obj i) z * u i) = (fun i => push D (t i)) := funext m
  rw [funEq,nest] at g
  have : Path (v.post F.h) y t :=
    ⟨a.path.fits, fun {i j} s => (b.bright.map a.speed).reflect e i j
      (a.path.fits _) (a.path.fits _) (g.natural s)⟩
  exact ⟨F,a.speed,⟨this.iso⟩⟩

lemma Basis.enlarge : Basis m p v where
  rich := b.rich
  bright := b.bright
  ext c _ _ _ _ x y _ _ := b.ext c x y
  full c _ _ _ _ x y u n := b.full c x y u (fun _ _ e => n (f e))
  lift c d _ e _ _ h _ i := extend f b c d e h (Path.ofIso i.some.symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
