module

public import OAI.NumberTheory.Langlands.ED.Mix.Elevates
public import OAI.NumberTheory.Langlands.ED.Mix.WindowOverlay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
import OAI.NumberTheory.Langlands.ED.Mix.WindowSpan.WindowCarry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-! # Lifting a cylinder cut along a vertical window -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

/-- Tax rates for elevation. -/
structure Tariff where
  size : ℝ
  slope : ℝ
  base : ℝ

def Tariff.total (t : Tariff) (u v p : ℝ) :=
  t.size * p + (t.slope * v + t.base * u)

section
variable {C : Ac} [SemTensor C] [Abel C] {X P Y : C}

/-- Lower bound of a window. -/
def fringe (x : Sb X) (P Y : C) : Sb ((X ⊗ₒ P) ⊗ₒ Y) :=
  ahead ((tRight P).sub x) Y

/-- Lifted overlay. -/
def crosscut (x : Sb X) (a : Sb (X ⊗ₒ P)) (b : Sb (P ⊗ₒ Y)) :=
  ahead a Y ⊓ (fringe x P Y ⊔ behind X b)

end

variable {R S : Arith} {W : Ac.{0}} [Tensor W]
  {F : TFun W R.B} {G : TFun W S.B} {m : AddMap R S} {M : m.Mover F G}

/-- A mover with uniform price data. -/
structure Priced (M : m.Mover F G) (u v p : ℝ) : Prop where
  valid : M.Valid
  rank (X) : S.rank (m.g X) = u * R.rank X
  affine : m.Affine v p

namespace Cylinder

variable (D : Cylinder F G) {C : R.Bundle} (w : WindowSpan C D.X)

def above := (w.tensor (F.bundle D.P)).q.pull D.A

def tariff : Tariff where
  size := (w.V.rank - D.X.rank) * (G.bundle D.P).rank * D.Y.rank
  slope := (w.V.deg - D.X.deg) * (G.bundle D.P).rank * D.Y.rank
  base := (w.V.rank - D.X.rank) *
    ((G.bundle D.P).rank * D.Y.deg + (G.bundle D.P).deg * D.Y.rank)

private theorem rank_tensor (A B : S.Bundle) : (A.tensor B).rank = A.rank * B.rank :=
  S.rank_tensor _ _

private theorem degree_tensor (A B : S.Bundle) :
    (A.tensor B).deg = A.rank * B.deg + A.deg * B.rank := by
  rw [A.rank_eq_rk, B.rank_eq_rk]; exact S.deg_tensor _ _

theorem window_lift {u v p : ℝ} (h : Priced M u v p) :
    Elevates (D.patch M) (((m.bundle C).tensor (G.bundle D.P)).tensor D.Y)
      (fringe (m.g.sub w.q.lo) (G.bundle D.P).gen D.Y.gen)
      (crosscut (m.g.sub w.q.lo) (carry M C D.P (D.above w)) D.B)
      (u * (D.tariff w).size) ((D.tariff w).total u v p) := by
  let obs X := ((m.bundle X).tensor (G.bundle D.P)).tensor D.Y
  have r X : (m.bundle X).rank = u * X.rank := h.rank _
  have d X : (m.bundle X).deg = v * X.deg + p * X.rank := by
    rw [X.rank_eq_rk]; exact h.affine _
  have r' : u * (D.tariff w).size = (obs w.V).rank - (obs D.X).rank := by
    simp only [obs, tariff, rank_tensor, r]
    ring
  have d' : (D.tariff w).total u v p = (obs w.V).deg - (obs D.X).deg := by
    simp only [obs, tariff, Tariff.total, degree_tensor, rank_tensor, d, r]
    ring
  have lo : fringe (m.g.sub w.q.lo) (G.bundle D.P).gen D.Y.gen =
      (((w.map m).tensor (G.bundle D.P)).tensor D.Y).q.lo := by
    rw [WindowSpan.lo_tensor, WindowSpan.lo_tensor, WindowSpan.lo_map]
    rfl
  rw [crosscut, lo, above, WindowSpan.carry_pull h.valid, r', d']
  erw [← WindowSpan.overlay]
  exact WindowSpan.elevates (X := D.patch M) _

end Cylinder
end OAI.NumberTheory.Langlands.ED.Mix
