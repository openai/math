module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorRes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorSpace

/-!
# Restriction of literal stamps to a sector
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Aisle

open Reel Arith Arith.Place
open scoped Ac

variable {R : Arith} [Grouping R] {u v : R.Place} [u.Central] [v.Central]

variable {X Y : R.B} {f : Mor (u.atL X) (u.atL Y)} {c : ℝ}

private def lift (hf : u.HasBound f c) : Mor (u.formalF X) (u.formalF Y) :=
  BF.Bound.lift (A := u.formalF X) (B := u.formalF Y) (f := u.bounded.map f) hf

omit [Grouping R] in
private theorem represent (hc : 0 ≤ c) (hf : u.HasBound f c) :
    u.toL (lift hf) = u.toL (tau c (u.formalF X)) ≫ₐ f := by
  have e := (BF.Bound.lift_eq hf _).mp rfl
  rw [tauIso_hom hc] at e
  rw [u.toL_tau, tau_nat]
  exact e

private theorem range_resF (h : v.SectorOf u) (hc : 0 ≤ c) (hf : u.HasBound f c)
    (d : ℝ) :
    (v.onTail d (u.resF v (lift hf))).range =
    (v.onTail d (lift (h.hasBound_resL hf))).range := by
  let a := lift hf
  let x := u.resF v a
  let y := lift (h.hasBound_resL hf)
  let t := tau c (u.formalF X)
  have hx : v.toL x = v.toL (u.resF v t) ≫ₐ u.resL v f := by
    rw [← h.resL_toL t, ← h.resL_seq, ← represent hc hf, h.resL_toL]
  have hy : v.toL y = v.toL (tau c (v.formalF X)) ≫ₐ u.resL v f :=
    represent hc _
  change (v.onTail d x).range = (v.onTail d y).range
  apply le_antisymm
  · obtain ⟨g, hg⟩ := h.resF_tau_div X hc
    rw [tau_nat] at hg
    have e : x = g ≫ₐ y := v.toL_injective (by
      rw [hx, hg, toL_seq, toL_seq, Mor.seq_assoc, hy])
    rw [e, v.onTail_seq]
    exact Mor.range_seq_le ..
  · obtain ⟨g, _, hg⟩ := h.tau_resF_div X hc
    have e : y = g ≫ₐ x := v.toL_injective (by
      rw [hy, hg, toL_seq, toL_seq, Mor.seq_assoc, hx])
    rw [e, v.onTail_seq]
    exact Mor.range_seq_le ..

/-- Restricting a stamp to a sector. -/
theorem restrict_stamp {A B : R.Bundle} {f : Mor (u.atL A.inB) (u.atL B.inB)}
    (h : v.SectorOf u) (hc : 0 ≤ c) (hf : u.HasBound f c) :
    u.resLat v (u.stamp A B f c) = v.stamp A B (u.resL v f) c := by
  rw [stamp, stamp, dite_eq_left hf, dite_eq_left (h.hasBound_resL hf)]
  dsimp only
  rw [h.resLat_shift, h.resLat_grow]
  refine congrArg (fun S => shift (v.grow (-(2*c)) 0 B S) c) ?_
  change (u.tailOut v (2*c) (R.obj B.inB)).push (u.onTail _ (lift hf)).range =
    (v.onTail _ (lift (h.hasBound_resL hf))).range
  rw [← range_resF h hc hf, ← Mor.range_seq, ← h.tailOut_resF, (h.tailOut_epic _ _).range_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Aisle
