module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Bare.Cast
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Bare.Profile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Ordinary

/-!
# Ordinary and evaluated ramp pad
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare
open Arith
open scoped Ac

open Beta

namespace Cast

variable [HaveSun] {B : Base} [Full B.R]
  {p : Nat.Primes} {a : Params p}
  {x : Hub B.R} {s : Spindle B.R} {w : ℝ} {K : Set GField}
  (c : Cast B.pal K w x s) {L : Belt p (still x)} (r : Ready a K w L)

lemma point (v : B.R.Place) {k} (hk : a.Allowed k) {t} (ht : 0 ≤ t) :
    v.system.mul (A := c.Z.row c.unit_pos) 0 (L.atPlace v (c.pos r) k t) =
      (c.belt r).atPlace v (c.pos_pad r) k t :=
  pad_point v (c.profile r hk) ((c.fits r).profile_good c.valid hk)
    (fun u => (Pad.cut_refl _).symm.trans (c.level_pad r k u))
    rfl c.one _ _ ht

variable [IsAlgClosed (C p)]

lemma ordinary (D : Chamber a) (v : B.R.Place) (i : D.Site) :
    v.system.mul (A := c.Z.row c.unit_pos) 0
        (D.frozen (L.atPlace v (c.pos r)) i) =
      D.frozen ((c.belt r).atPlace v (c.pos_pad r)) i := by
  rw [D.frozen_eq, D.frozen_eq]
  exact c.point r v (D.jump_allowed i) (D.height_mem i).1

lemma evaluated (D : Chamber a) (v : B.R.Place) (e : v.Eval) (i : D.Site) :
    e.system.mul (A := c.Z.row c.unit_pos) 0 (D.frozen (L.static e (c.pos r)) i) =
      D.frozen ((c.belt r).static e (c.pos_pad r)) i := by
  rw [D.frozen_eq, D.frozen_eq, ← L.rep_atPlace (B := B),
      ← (c.belt r).rep_atPlace (B := B)]
  have h := congrArg (fun y => v.sections.rep y e)
    (c.point r v (D.jump_allowed i) (D.height_mem i).1)
  have hg : v.sections.Good (L.atPlace v (c.pos r) (D.jump i) (D.height i)) :=
    Place.Lat.good_pt _
  simp only [(v.sections.good_zero _).rep_mul hg, v.sections.rep_zero_exact] at h
  exact h

end Cast

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
