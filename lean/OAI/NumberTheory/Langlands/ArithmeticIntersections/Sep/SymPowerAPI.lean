module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sym
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Etch
public import OAI.NumberTheory.Langlands.PolarBasic

/-!
# Square-power comparison
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Assay

/-- Power comparison for the cube test. Unshuffled concatenation volume
is a lower bound. Here the raw law is fixed across scales. -/
class SymPowerAPI : Prop where
  lower {F B R T C C' : Type} [Field F] [NumberField F]
      [Fintype R] [Fintype T] [Fintype C] [Fintype C']
      {S : Sheet F} {u : Raw F} (raw : ∀ K, S.raw K = u)
      {s : Assay F B} {p} (H : S.Sym s p)
      {A} {x y : s.Page p A} {r t} {X : Tri F R T C} {Y : Tri F R T C'}
      (dom : H.Dominates A.grade)
      (hx : Etch r t X x) (hy : Etch r t Y y) (k : ℕ) :
    u.val ((X.pow (Fin (2^k))).cat (Y.pow (Fin (2^k)))) - 2^k * H.val y ≤
    H.volume.gap ((s.charts p).sq x k) ((s.charts p).sq y k)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
