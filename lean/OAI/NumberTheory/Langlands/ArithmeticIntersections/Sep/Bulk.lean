module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Layout
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sym
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Etch
public import OAI.NumberTheory.Langlands.PolarBasic

/-!
# Cube-power promises for multisite layouts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor Assay

variable {F S B : Type} [Field F] {p : B → ℕ+} {s : Assay F B} {G : Sheet F}

/-- Pages dominate the raw price, also for the gap on dyadic powers. -/
structure Bulk (l : Layout S p) (u : RawX F S) (H : G.Sym s p) : Prop where
  dominates :
    ∀ {R T C} [Fintype R] [Fintype T] [Fintype C]
      (D : Format S T)
      {A} {x : s.Page p A} {r t} {X : Tri F R T C},
      Etch r t X x → FitTape D (l.fmt s A.grade) t →
      u.val D X ≤ H.val x
  lower :
    ∀ {R T C C'} [Fintype R] [Fintype T] [Fintype C] [Fintype C']
      (D : Format S T)
      {A} {x y : s.Page p A} {r t} {X : Tri F R T C} {Y : Tri F R T C'},
      Etch r t X x → Etch r t Y y → FitTape D (l.fmt s A.grade) t →
    ∀ (k : ℕ) (a : ℝ),
      u.val (.pi fun _ => D) (((X.pow (Fin (2^k))).shift a).cat (Y.pow (Fin (2^k)))) -
          2^k * H.val y ≤
        H.volume.gap ((s.charts p).shift ((s.charts p).sq x k) a) ((s.charts p).sq y k)
/-- Touch on a page: equality for any array etched there. -/
def Touch (l : Layout S p) (u : RawX F S) (H : G.Sym s p)
    {A} (x : s.Page p A) : Prop :=
  ∀ {R T C} [Fintype R] [Fintype T] [Fintype C]
    (D : Format S T) {r t} {X : Tri F R T C},
    Etch r t X x → FitTape D (l.fmt s A.grade) t →
    H.val x = u.val D X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
