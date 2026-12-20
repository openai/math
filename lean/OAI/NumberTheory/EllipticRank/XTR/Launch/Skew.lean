module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Fits

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
    (X Y Z W : E.Ray)

def gap :=
  X.d2 Y + Y.d2 Z + Z.d2 W + W.d2 X - X.d2 Z - Y.d2 W

structure Thin (p : G.R) (X Y Z W : E.Ray) : Prop where
  cheap : gap X Y Z W ≺ₐ[p] 1

/-- Quad gap (edges minus diagonals squared distances) pays for unequal
sums on diagonals and for strict superadditivity against adjacent vertex. -/
theorem gap_split :
    (X+Z).d2 (Y+W) + 2*(Y.pair (X+Z) - Y.pair X - Y.pair Z)
      ≤ gap X Y Z W := by
  have a := (X+Z).super Y W
  have b := W.super X Z
  rw [Ray.pair_comm (X+Z) Y,(X+Z).pair_comm W] at a
  unfold gap
  simp only [Ray.d2_formula,Ray.energy_add,X.pair_comm Y,Z.pair_comm W]
  linarith only [a,b]

theorem gap_sq : (X+Z).d2 (Y+W) ≤ gap X Y Z W := by
  linarith only [gap_split X Y Z W,Y.super X Z]

@[scoped trop_trigger gap] theorem gap_nn : 0 ≤ gap X Y Z W :=
  le_trans (Ray.d2_nonneg ..) (gap_sq ..)

variable {p : G.R} {X Y Z W : E.Ray}

theorem Thin.near (h : Thin p X Y Z W) : X+Z ≈ᵣ[p] Y+W := by
  trop only [h.cheap,gap_sq X Y Z W]

theorem Thin.pair (h : Thin p X Y Z W) :
    Y.pair (X+Z) =ₐ[p] Y.pair X + Y.pair Z := by
  trop only [h.cheap,gap_split X Y Z W,Y.super X Z]

theorem gap_eq (X Y Z W : E.Ray) :
    gap X Y Z W = E.stat (fun w => (X w).quadGap (Y w) (Z w) (W w)) := by
  unfold gap; pilot E; intro; rfl

/-- Normalized integrated squared excess outside radius b (for moderate b ≥ 0). -/
def smoke (X : E.Ray) (b : ℝˢ) :=
  E.stat (fun w => (X w).excess 0 (G.res b))

@[scoped trop_trigger smoke] theorem smoke_nn (X : E.Ray) (b) : 0 ≤ smoke X b := by
  unfold smoke; pilot E; intro; unfold Flag.excess; positivity
