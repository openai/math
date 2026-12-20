module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Border
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Term
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Orchard
public import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Defs

/-!
# Orchard construction

Static numerical data of a grove in any world; axioms proved
elsewhere for a good world in a tensor rank category.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Energy

variable {T : Tower} {C : Sheet} {v : Dims kindBlocks}

namespace Border

variable (B : Border) (P : ProbeCoords v)

/-- Lane slope in probe coordinates. -/
def slopeForm (s : Finset ℕ) (l : Lane C) : Form v :=
  P.drop (B.slope s l)

variable [C.Length]

/-- Degree in probe coordinates, representing the degree on PSD inputs. -/
@[irreducible] def deg (s : Finset ℕ) (u : Ev C.Cut) : Form v :=
  Classical.epsilon fun D => ∀ X : Form v, 0 ≤ X →
    X.dot D = B.degree s u (P.lift X)

end Border

/-- Grove: root data and supply of axes for stabilization. -/
structure Grove (C : Sheet) (v : Dims kindBlocks) where
  work : Set ℕ
  coords : ProbeCoords v
  root : Stage
  carrier : Carrier C

namespace Grove

variable (G : Grove C v) (W : World T C)

/-- A stage reachable from the root. -/
structure Tree extends Stage where
  reach : G.root.To W.k G.work G.coords.axes toStage

instance : Preorder (G.Tree W) where
  le x y := x.toStage.To W.k G.work G.coords.axes y.toStage
  le_refl _ := .refl
  le_trans _ _ _ := Stage.To.trans

def first : G.Tree W := ⟨G.root, .refl⟩

theorem first_le (x : G.Tree W) : G.first W ≤ x := x.reach

section
variable {G W}

theorem le_iff {x y : G.Tree W} :
    x ≤ y ↔ x.toStage.To W.k G.work G.coords.axes y.toStage := Iff.rfl

def Tree.advance (x : G.Tree W) {J : Stage}
    (h : x.toStage.To W.k G.work G.coords.axes J) : G.Tree W :=
  ⟨J, x.reach.trans h⟩

theorem Tree.le_advance {x : G.Tree W} {J : Stage}
    (h : x.toStage.To W.k G.work G.coords.axes J) :
    x ≤ x.advance h := h
end

variable [C.Tensor] [C.Length]

/-- The term lattice of the orchard is all cuts below the carrier,
at all indices (including irrelevant ones). Freshness constrains
only the indices relevant at the current stage and over it. -/
abbrev Terms : Type 1 := Set.Iic (G.carrier.full W)

/-- Orchard of a grove. -/
abbrev orchard : Orchard.{0,1} v where
  Stage := G.Tree W
  Term := G.Terms W
  Lane := G.carrier.idx
  Fresh i u := Term W i.axes G.carrier u.val
  r i u := i.border.mass i.axes u.val
  d i u := i.border.deg G.coords i.axes u.val
  piece S := ⟨G.carrier.piece W S, G.carrier.piece_le W S⟩
  w a := G.root.border.mass G.root.axes ((G.carrier.lane a).full W)
  g a := G.root.border.slopeForm G.coords G.root.axes (G.carrier.lane a)

/-- Valid grove. -/
structure OK : Prop where
  sub : G.work ⊆ W.pool
  infinite (b : Bool) : {e ∈ G.work | W.k e = b}.Infinite
  coords : G.coords.Fits W.k
  root : G.root.Valid W.k G.work G.coords.axes
  carrier : G.carrier.Valid W G.root.axes
  pos (a) : 0 < G.root.border.mass G.root.axes ((G.carrier.lane a).full W)
  one : G.root.border.mass G.root.axes (G.carrier.full W) = 1

theorem fresh_iff {i : G.Tree W} {u : G.Terms W} :
    (G.orchard W).Fresh i u ↔ Term W i.axes G.carrier u.val := Iff.rfl

theorem r_eq (i : G.Tree W) (u : G.Terms W) :
    (G.orchard W).r i u = i.border.mass i.axes u.val := rfl

theorem d_eq (i : G.Tree W) (u : G.Terms W) :
    (G.orchard W).d i u = i.border.deg G.coords i.axes u.val := rfl

theorem piece_val (S) :
    ((G.orchard W).piece S).val = G.carrier.piece W S := rfl

theorem w_eq (a) :
    (G.orchard W).w a =
      G.root.border.mass G.root.axes ((G.carrier.lane a).full W) := rfl

theorem g_eq (a) :
    (G.orchard W).g a =
      G.root.border.slopeForm G.coords G.root.axes (G.carrier.lane a) := rfl

end Grove

end OAI.NumberTheory.BSD.RADCOM.C05.Post
