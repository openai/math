module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Initial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Vial

/-! Point actions in the sea on all rotations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
local notation "R" => Active.wr (Wires.Running.active (Cloud.R E))
local notation "F" => U.bconst B
variable {D : DiskChart} {G : Pod.Gens B D}
variable {X Y Z : B.N} {n : ℕ}
local notation "rk" => Wires.crk (Cloud.W E)

lemma rank_F (U : UFrame I) (X : B.N) :
    (U.brew (fun _ => B)).W.rank (U.bconst B X) = B.W.rank X :=
  rank_of_ae (Eventually.of_forall fun _ => rfl)

variable (U) (x : I → D.Pt)

def aim (f : G.Expr n X Y) (g : D.Spin) :=
  pointwise U (fun i => D.rot g (x i)) f.eval

open Pod.Gens

lemma aim_fix (z : D.Pt) (f : G.Expr n X Y) (g : D.Spin) :
    aim U (fun _ => z) f g = (U.bdiag B).mat (f.eval (D.rot g z)) := rfl

lemma aim_const (f : B.W.Mat X Y) (g : D.Spin) :
    aim U x (G:=G) (.const (n:=n) f) g = (U.bdiag B).mat f := by
  rw [aim, pointwise, U.bdiag_mat]
  simp only [Expr.eval]

lemma aim_add (f h : G.Expr n X Y) (g : D.Spin) :
    aim U x (f.add h) g = aim U x f g + aim U x h g := by
  simp only [aim, pointwise, Expr.eval, U.bmat_add]

lemma aim_seq (f : G.Expr n X Y) (h : G.Expr n Y Z) (g : D.Spin) :
    aim U x (f.seq h) g = aim U x f g ≫ₐ aim U x h g := by
  rw [aim, aim, aim, pointwise, pointwise, pointwise, ← U.bmat_seq]
  simp only [Expr.eval]

lemma aim_wr (f : G.Expr n X Y) (Z : B.N) (g : D.Spin) :
    aim U x (f.wr Z) g = R (aim U x f g) (F Z) := by
  rw [aim, aim, pointwise, pointwise, ← U.bmat_wr]
  simp only [Expr.eval]
  rfl

lemma aim_diff {f : G.Expr n X Y} {g h : D.Spin} {d t : ℝ}
    (he : ∀ i, t ≤ B.W.crk d (f.eval (D.rot g (x i)) - f.eval (D.rot h (x i)))) :
    t ≤ rk d (aim U x f g - aim U x f h) := by
  rw [aim, aim, pointwise, pointwise, ← bmat_sub]
  exact ge_of_tendsto (U.tendsto_crk_bmat ..) (Eventually.of_forall he)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
