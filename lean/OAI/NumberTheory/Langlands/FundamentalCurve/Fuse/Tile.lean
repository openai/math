module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Projection


/-!
# Commutative square calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {C D : Ac} {X X' X'' Y Y' Y'' Z Z' Z'' : C}

/-- Square with top and bottom f and g, sides i and j. -/
def Tile (f : Mor X Y) (g : Mor X' Y') (i : Mor X X') (j : Mor Y Y') :=
  f ≫ₐ j = i ≫ₐ g

namespace Tile

variable {f : Mor X Y} {g : Mor X' Y'} {i : Mor X X'} {j : Mor Y Y'}

theorem eq (h : Tile f g i j) : f ≫ₐ j = i ≫ₐ g := h

theorem refl (f : Mor X Y) : Tile f f (aid _) (aid _) := by simp [Tile]

theorem unit (i : Mor X Y) : Tile (aid _) (aid _) i i := by simp [Tile]

theorem swap (h : Tile f g i j) : Tile i j f g := h.eq.symm

theorem map (h : Tile f g i j) (F : AF C D) :
    Tile (F.map f) (F.map g) (F.map i) (F.map j) := by
  rw [Tile, ← F.map_seq, ← F.map_seq, h.eq]

variable {k : Mor Z Z'} {f' : Mor Y Z} {g' : Mor Y' Z'}

theorem seq (h : Tile f g i j) (h' : Tile f' g' j k) :
    Tile (f ≫ₐ f') (g ≫ₐ g') i k := by
  rw [Tile,Mor.seq_assoc,h'.eq,← Mor.seq_assoc,h.eq,Mor.seq_assoc]


theorem trans {l : Mor X'' Y''} {a : Mor X' X''} {b : Mor Y' Y''}
    (h : Tile f g i j) (h' : Tile g l a b) :
    Tile f l (i ≫ₐ a) (j ≫ₐ b) := (h.swap.seq h'.swap).swap

theorem tensor [SemTensor C] {W W' : C}
    {x : Mor Z W} {y : Mor Z' W'} {l : Mor W W'}
    (h : Tile f g i j) (h' : Tile x y k l) :
    Tile (f ⊗ₐ x) (g ⊗ₐ y) (i ⊗ₐ k) (j ⊗ₐ l) := by
  rw [Tile,tMap_seq_tMap,tMap_seq_tMap,h.eq,h'.eq]

theorem braid [SemTensor C] (f : Mor X Y) (g : Mor X' Y') :
    Tile (tBraid X X').hom (tBraid Y Y').hom (f ⊗ₐ g) (g ⊗ₐ f) :=
  (tBraid_nat f g).symm

variable [Abel C]

theorem cancel (h : Tile f g i j) (he : f.Epic)
    (h' : Tile (f ≫ₐ f') (g ≫ₐ g') i k) :
    Tile f' g' j k := by
  rw [Tile]
  apply he.cancel.mp
  rw [← Mor.seq_assoc,h'.eq,← Mor.seq_assoc,← h.eq,Mor.seq_assoc]

theorem back (h : Tile f' g' j k) (hm : g'.Monic)
    (h' : Tile (f ≫ₐ f') (g ≫ₐ g') i k) :
    Tile f g i j := by
  rw [Tile]
  apply hm.cancel.mp
  rw [Mor.seq_assoc,Mor.seq_assoc,← h.eq,← Mor.seq_assoc,h'.eq]


variable {A A' B B' : C} {x : Mor A B} {y : Mor A' B'} {u : Mor A A'} {v : Mor B B'}

theorem lower (h : Tile f g i j)
    {a : Mor X A} {b : Mor Y B} {c : Mor X' A'} {d : Mor Y' B'}
    (l : Tile a c i u) (t : Tile a b f x) (s : Tile c d g y) (r : Tile b d j v)
    (he : a.Epic) : Tile x y u v := by
  apply l.cancel he
  rw [t.eq,s.eq]
  exact h.seq r

theorem raise
    {a : Mor X A} {b : Mor Y B} {c : Mor X' A'} {d : Mor Y' B'}
    (t : Tile f x a b) (s : Tile g y c d) (l : Tile i u a c) (r : Tile j v b d)
    (hm : d.Monic) (h : Tile x y u v) : Tile f g i j := by
  apply r.swap.back hm
  rw [t.eq,s.eq]
  exact l.swap.seq h

end Tile

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
