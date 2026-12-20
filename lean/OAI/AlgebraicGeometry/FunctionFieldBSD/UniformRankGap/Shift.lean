module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Shore
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutShift
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Negative
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Pure

/-!
# Uniform degree shift across the divisor

For bounded classes on the surface, the interesting h¹ dimension on a
thickening at high twist is an h² and an Euler characteristic on the
surface at very negative twist.
-/

open _root_.AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open Scheme Scheme.TC

variable {k : Type} [Field k] {d q : ℕ} (B : Board k d q)

/-- Allow also replacing the class by one of equal Euler characteristic
at the shifted degree. -/
@[expose] public def Shift (b : ℤ) (n : ℕ) (t : ℤ) : Prop :=
  ∀ {A C : B.X.TC}, A.Bound B.F.H b → C.Bound B.F.H b →
    (A * tag B.F.H (t-n)).euler B.π = (C * tag B.F.H (t-n)).euler B.π →
    B.hD n (A * tag B.F.H t) 1 = (C * tag B.F.H (t-n)).h B.π 2

public lemma eventually_shift (b : ℤ) {t} (ht : b ≤ t) :
    ∀ᶠ n in atTop, B.Shift b n t := by
  obtain ⟨c,_,neg⟩ := B.pure_X.negative_bound B.π B.surface.ample
  filter_upwards [eventually_ge_atTop (t+b+c).toNat] with n hn
  have low {A : B.X.TC} (ha : A.Bound B.F.H b) :
      (A * tag B.F.H (t-n)).euler B.π = (A * tag B.F.H (t-n)).h B.π 2 := by
    let e := ha.neutral.twist (B.F.H ^ (t-n))
    have van := neg ha.bd (n := t-n) (by omega)
    rw [TC.euler, TC.h, tag, e.euler_eq, e.h_eq, ModSh.euler_dim_two _ _ B.surface.dim.le,
      ModSh.h_eq_zero _ (van 0 (by decide)), ModSh.h_eq_zero _ (van 1 (by decide))]
    simp
  intro A C ha hc eq
  rw [low ha, low hc, Int.natCast_inj] at eq
  rw [← eq]
  have ne := ha.neutral.tag B.F.H t
  obtain ⟨u,hu⟩ := ne.isBC (B.ι n)
  refine (hu.h_shift (B.reg_x_H.thick n) (B.reg_x_H.pow n)
    (fun x => (B.surface.x_regular x).pow _) ne.vb
    ((ha.bd.regular t ht).of_equiv (ha.neutral.twist _).symm)
    B.π (i := 1) (by decide)).trans ?_
  rw [sub_eq_add_neg, tag_add, ← mul_assoc, ← zpow_natCast, ← zpow_neg]
  exact (ne.twist _).symm.h_eq B.π 2

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
