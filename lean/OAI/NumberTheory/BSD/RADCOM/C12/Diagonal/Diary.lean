module

public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.QSpace
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs
public import OAI.NumberTheory.BSD.RADCOM.C12.Coker
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open scoped Quaternion RealInnerProductSpace
open Eul
variable {T : Tower} {W : Coh}

namespace Pen
variable [W.C.Linear KB]

/-- Elliptic family, rank one, neutral at zero. -/
structure Based (F : Pen T W.C) : Prop extends F.Family where
  rk : F.rk = 1
  neutral : W.Neutral (F.obj 0)

lemma Based.family {F : Pen T W.C} (h : F.Based) : F.Family := h.toFamily

end Pen

namespace C12

/-- Compatible assignment of vectors in a quaternionic space to each mark of
each diagonal family. -/
structure Diary (T : Tower) (W : Coh) [W.C.Linear KB] (Y : Tests T W.N) where
  L : QSpace
  vec : Pen T W.C → ℕ → L
  Diagonal : Pen T W.C → Prop

namespace Diary

variable [W.C.Linear KB] {Y : Tests T W.N} (D : Diary T W Y)

class Laws : Prop where
  based {F} : D.Diagonal F → F.Based

  -- Gram and degree
  H {F} : D.Diagonal F → ∀ i j,
    D.L.H (D.vec F i) (D.vec F j) = (F.gram Y.c W.d 0) i j
  off {F i} : D.Diagonal F → i ∉ F.supp → D.vec F i = 0

  degree_unit {F i} : D.Diagonal F → i ∈ F.supp →
    W.d (F.obj (.diagId {i})) = ‖D.vec F i‖ ^ 2
  degree_sum {F i j} : D.Diagonal F → i ∈ F.supp → j ∈ F.supp → color i = color j →
    W.d (F.obj (QMat.unitRow i + QMat.unitRow j).sq) = ‖D.vec F i + D.vec F j‖ ^ 2

  semi {F u} : D.Diagonal F → u ∈ F.dom → W.Semi (F.obj u) (W.d (F.obj u))
  semi_E {F u} : D.Diagonal F → (∀ i ∈ F.supp, color i = .E) → u ∈ F.dom →
    W.Semi (F.obj u) ⟪u, F.gram Y.c W.d 0⟫

  -- Recognize unary diagonals from a single measurement on a self-pair.
  unary {F : Pen T W.C} {i j} :
    F.Based → F.supp = {i} → i ≠ j → color i = color j →
    W.d ((F.prod (F.ren {j} (Equiv.swap i j))).obj (QMat.unitRow i + QMat.unitRow j).sq)
      = 4 * W.d (F.obj (.diagId {i})) →
    D.Diagonal F
  of_one {F : Pen T W.C} : F.IsOne → D.Diagonal F

  iso {F G a} :
    D.Diagonal F → F.Iso G a → G.Family → G.supp = F.supp →
      D.Diagonal G
  vec_iso {F G a} :
    D.Diagonal F → F.Iso G a → G.Family → G.supp = F.supp →
      D.vec G = D.vec F

  prod {F G} :
    D.Diagonal F → D.Diagonal G → Disjoint F.supp G.supp →
      D.Diagonal (F.prod G)
  vec_prod_left {F G} :
    D.Diagonal F → D.Diagonal G → Disjoint F.supp G.supp →
      ∀ {i}, i ∈ F.supp → D.vec (F.prod G) i = D.vec F i
  vec_prod_right {F G} :
    D.Diagonal F → D.Diagonal G → Disjoint F.supp G.supp →
      ∀ {i}, i ∈ G.supp → D.vec (F.prod G) i = D.vec G i

  slice {F s} :
    D.Diagonal F → s ⊆ F.supp →
      D.Diagonal (F.slice s 0)
  vec_slice {F s} :
    D.Diagonal F → s ⊆ F.supp →
      ∀ {i}, i ∈ s → D.vec (F.slice s 0) i = D.vec F i

  ren {F s f} :
    D.Diagonal F → (∀ i ∈ s, color (f i) = color i) → (∀ i ∈ s, f i ∈ F.supp) →
      D.Diagonal (F.ren s f)
  vec_ren {F s f} :
    D.Diagonal F → (∀ i ∈ s, color (f i) = color i) → (∀ i ∈ s, f i ∈ F.supp) →
      ∀ {i}, i ∈ s → D.vec (F.ren s f) i = D.vec F (f i)

  pull {F s} {P : QMat ℕ ℕ} :
    D.Diagonal F → P.Allowed → P.EntriesIn qReal → P.Rows s → P.Cols F.supp →
      D.Diagonal (F.pull s P 0)
  vec_pull {F s} {P : QMat ℕ ℕ} :
    D.Diagonal F → P.Allowed → P.EntriesIn qReal → P.Rows s → P.Cols F.supp →
      ∀ i, D.vec (F.pull s P 0) i = ∑ j ∈ F.supp, P i j • D.vec F j

  -- Change curve by adjoining an edge and taking cokernel.
  changeCurve {F i} {e : Edge} {f g} :
    D.Diagonal F → i ∈ F.supp → color i = color e.a → Disjoint F.supp e.supp →
    T.Pencil (QMat.unitRow i - QMat.unitRow e.a).sq f g →
      ∃ G, D.Diagonal G ∧ G.supp = F.supp ∪ e.supp ∧
        G.CokerOf (F.prod (Y.c {e})) (QMat.unitRow i - QMat.unitRow e.a).sq f ∧
        D.vec G e.b = e.q • D.vec F i

namespace Diagonal

export Laws (
  based H off degree_unit degree_sum semi semi_E
  iso vec_iso prod vec_prod_left vec_prod_right
  slice vec_slice ren vec_ren pull vec_pull changeCurve
)

variable {D} [D.Laws] {F : Pen T W.C}

lemma family (h : D.Diagonal F) : F.Family := h.based.family
lemma rk (h : D.Diagonal F) : F.rk = 1 := h.based.rk
lemma neutral (h : D.Diagonal F) : W.Neutral (F.obj 0) := h.based.neutral

end Diagonal

variable [D.Laws]

lemma unary {F : Pen T W.C} {i j} :
    F.Based → F.supp = {i} → i ≠ j → color i = color j →
    W.d ((F.prod (F.ren {j} (Equiv.swap i j))).obj (QMat.unitRow i + QMat.unitRow j).sq)
      = 4 * W.d (F.obj (.diagId {i})) →
    D.Diagonal F :=
  Laws.unary

lemma of_one {F : Pen T W.C} (h : F.IsOne) : D.Diagonal F :=
  Laws.of_one h

end Diary

class DiagonalTheory : Prop where
  diary {T : Tower} {W : Coh} [T.Laws]
    [W.Metric] [W.Strict] [W.TensorCompat] [W.Linear KB]
    {Y : Tests T W.N} (h : Y.Good) :
      ∃ D : Diary T W Y, D.Laws

end C12
end OAI.NumberTheory.BSD.RADCOM
