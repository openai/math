module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt.Fits.StaticLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Dance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalPull

/-!
# Contact with static ramps
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt

open ArithmeticGeometry.Langlands

open Arith Mixed

variable {p : Nat.Primes} {B : Base} [Full B.R]
  [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}]
  {s : Spindle B.R} {L : Belt p s} {d : Flow B s}
  {a : Params p} {e : (B.prime p).Eval} {ι : L.b.F →+* Cp p}

lemma Fits.act_eq_pull (h : L.Fits a) (hq : 0 < (L.b.Q s).rank) {hx y t} :
    (L.stream d ι).act e hx y t =
      e.pull h.sat ((L.b.stream d ι).act e hq y t) :=
  (e.pull_grow (A := L.X.row hx) (B := (L.b.Q s).row hq)
     h.sat 0 t ((L.b.stream d ι).win y t)).symm

variable [HaveCanSpec] [EvalRank] [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
  {T : PlaceTower} (hs : s.Valid B.pal Set.univ 1) (hd : d.QuotLaw T p)
  (h : L.Allows T a e ι)

include hs hd h

lemma Allows.ramp_returns [BoxBranchAPI] (D : Chamber a) (hx) :
    D.Returns (L.ramp d e ι hx) (L.static e hx) := by
  have hf := h.qfulfills hs hd
  apply h.returns
  intro k y t d' hk hy ht hi hv
  rw [h.fits.act_eq_pull hf.pos, hf.hit hy ht hi hv]
  let Y := ((L.b.target s).ramp k (L.b.color k)).win (B.prime p) t
  refine (e.pull_grow (A := L.X.row hx) (B := (L.b.Q s).row hf.pos) h.fits.sat 0 t Y).trans ?_
  exact congrArg (fun Z => e.pt (A := L.X.row hx) ((B.prime p).grow 0 t L.X Z))
    (h.fits.pull_target hs _ hk ht)

omit [HaveCanSpec] [EvalRank] in
lemma Allows.act_rank_le {y t hx} (hy : IsRoot y) (ht : 0 ≤ t) :
    rk ((L.stream d ι).act e hx y t) ≤ t * L.b.mass / L.X.rank := by
  have hf := h.qfulfills hs hd
  have h0 : 0 ≤ (L.b.stream d ι).act e hf.pos y t := by
    rw [← e.pt_zero]
    exact e.pt_mono (Stream.nonneg _ _ ht)
  have h1 : 0 ≤ (L.stream d ι).act e hx y t := by
    rw [← e.pt_zero]
    exact e.pt_mono (Stream.nonneg _ _ ht)
  have hp := e.pull_gap_le (A := L.X.row hx) h.fits.sat
    ((L.b.stream d ι).act e hf.pos y t) 0
  rw [e.pull_zero, ← h.fits.act_eq_pull hf.pos, gap, gap,
    inf_eq_right.mpr h0, inf_eq_right.mpr h1,
    e.system.rk_zero, e.system.rk_zero, sub_zero, sub_zero,
    hf.rank hy ht, Blade.target_mass hs h.fits.blade] at hp
  exact (le_div_iff₀' hx).mpr (hp.trans_eq (mul_div_cancel₀ _ hf.pos.ne'))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt
