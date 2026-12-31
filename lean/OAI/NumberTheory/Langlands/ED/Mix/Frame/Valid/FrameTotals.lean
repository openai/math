module

public import OAI.NumberTheory.Langlands.ED.Mix.ThetaDegree
public import OAI.NumberTheory.Langlands.ED.Mix.FairShare

/-! # The total two-signs price of a frame -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections
open scoped Ac

variable [Division] [Division.Laws] [PencilExtension.{0}] {R : Arith} {s : Scalar R}
  {d e : Type} [Fintype d] [Fintype e]
  {B : Diagram e R.B} {W : R.B} {κ : Type} [Fintype κ]
  {F : Frame d B W κ}

theorem Frame.Valid.totals (hf : F.Valid s) (hs : s.Valid) (hb : s.Horizontal B)
    (x : d → GaussRat) (y : e → GaussRat) :
    Totals (brank (F.A (-twice x))) (bdeg (F.A (-twice x)))
      (brank W * brank (B 0)) (brank W * bdeg (B (-twice y)) + bdeg W * brank (B 0))
      F.mass (fun i t => F.degree i (theta x y t)) := by
  have p : s.Product (F.A.post (tRight W)) B F.C :=
    ⟨by rw [joint_univ]; exact hf.joint.pencil, ⟨F.split⟩⟩
  have r : brank ((F.A.post (tRight W)) 0) = brank (F.A 0) * brank W :=
    brank_tensor (F.A 0) W
  have pos := hf.joint.pos
  rw [p.rank_zero, r] at pos
  have hw := hf.horizontal.spect hs
    (pos_of_mul_pos_right (pos_of_mul_pos_left pos hb.pos.le) hf.horizontal.pos.le)
  constructor
  · rw [hf.sum_mass, p.rank_zero, r, mul_assoc, hf.horizontal.rank hs (-twice x)]
  · rw [Finset.sum_add_distrib, hf.sum_degree, hf.sum_degree, theta_degree hs hw hb p,
      theta_degree hs hw hb p]
    rw [r, show (F.A.post (tRight W)) (-twice x) = _ ⊗ₒ _ from rfl, bdeg_tensor,
      hf.horizontal.rank hs (-twice x),
      show multiplier false = -4 from rfl, show multiplier true = 4 from rfl]
    ring

end OAI.NumberTheory.Langlands.ED.Mix
