module
public import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Crown
public import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Roof
import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Flags
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Geometry

/-! Geometry, fractions and specialization of the score within one sector. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Wind
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Drum Filter

variable {W : Coh} [W.Here] {D : Drum W}
variable {R : Type*} [Fintype R] {rel : Setoid R} {Z : Ridge W R}
variable (z : Z.Good D rel) (h : D.Good) {A : W.C.Ob}
  {x : W.G.Back.NFlag} (u : W.TestF A x) (a : W.Register A)

include z u

theorem roof (r s B w) :
    Roof (jumps (Z.tier r)) (D.S B w) A (Z.sector r B w)
      (fun t => Z.tier r t B w) (fun t => x.cut (s-t)) (Z.branch r x s B w) where
  s := (reg z r _ B w).toBHost
  y _ := (u.free _).toBHost
  ladder := ((z.ladder r).eval B).eval w
  grid := (z.ladder r).step.grid.map (fun U => U B w)
  mono _ _ l := x.anti (sub_le_sub_left l _)
  eq := branch_apply ..

section
variable {M : ℝ} (cap : x.InCap (-M) M)
include cap

theorem b_floor (r) {s} (l : s ≤ -(Z.M + M)) :
    Z.branch r x s = rect (Z.sector r) (W.H A).full := by
  funext B w
  rw [rect_apply]
  apply (roof z u ..).top.antisymm
  have := (roof z u r s B w).lower (-Z.M)
  rw [cap.cut_top (by linarith), u.host] at this
  exact this

omit u in
theorem b_ceil (r) : Ceil (Z.branch r x) (Z.M + M) := by
  intro s hs
  apply bot_unique
  intro B w
  rw [z.branch_le]
  intro t
  rcases le_or_gt t Z.M with le|lt
  · simp [cap.cut_bot (show M < s-t by linarith)]
  · simp [z.ceil r lt]

theorem b_ladder (r) :
    Ladder (rect (Z.sector r) (W.H A).full) (Z.branch r x) where
  step := .of_finset (I := jumps (Z.tier r))
    (fun t _ => (u.simple.ladder u.host).step.shift t)
    (fun _ _ e => Finset.sup_congr rfl fun t ht => congrArg _ (e t ht))
  anti := by
    intro s t l B w
    rw [z.branch_le]
    exact fun j => (mul_le_mul' le_rfl (x.anti (sub_le_sub_right l j))).trans (z.le_branch j)
  full := (eventually_le_atBot _).mono fun _ => b_floor z u cap r
  nil := (eventually_gt_atTop _).mono fun _ g => b_ceil z cap r g

end

omit z u in
@[expose] def mass (D : Drum W) (Z : Ridge W R) (r : R) (t : ℝ) : ℝ :=
  D.frac (Z.tier r t) - D.frac (after (Z.tier r) t)

omit z u in
@[expose] def distn (D : Drum W) (Z : Ridge W R) (A : W.C.Ob) (x : W.G.Back.NFlag) (r : R) (s : ℝ) : ℝ :=
  ∑ t ∈ jumps (Z.tier r), mass D Z r t * (len (x.cut (s-t)) / W.r A)

include h

omit u in
theorem sum_mass (r) : ∑ t ∈ jumps (Z.tier r), mass D Z r t = 1 / Fintype.card R := by
  unfold mass
  rw [(z.ladder r).telescope, sector, (z.stitched r _).frac h, z.frac, frac_bot, sub_zero]

include a in
theorem b_len (r s B w) : len (Z.branch r x s B w) =
    W.r ((D.extend A).S B w) * distn D Z A x r s := by
  have l (t) := ((z.stitched r t).canon h).len B w
  rw [(roof z u ..).length, distn, S_extend, W.r_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨j,_,e⟩ := (z.ladder r).step.exists_after t
  rw [(z.ladder r).step.after_map (fun U => U B w), mass, ← e, l t, l j]
  have := a.pos
  field_simp

variable [BackAPI]

include a in
theorem pay_distn (r) :
    pay (distn D Z A x r) =
      pay (fun t => D.frac (Z.tier r t)) + 1 / Fintype.card R * x.mean := by
  unfold distn
  simp_rw [← bump_apply]
  rw [pay_sum _ (fun t s => mass D Z r t * (len (bump x.cut t s) / W.r A)),
    (z.ladder r).pay_jumps D.frac, ← sum_mass z h r, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [pay_const_mul, pay_div _ _, (u.simple.ladder u.host).pay_bump len,
    u.simple.pay_len u.host, Cut.len_bot, Ob.len_full, W.rk_H, sub_zero,
    add_div, mul_div_cancel_left₀ _ a.pos.ne', mul_div_cancel_right₀ _ a.pos.ne', mass]
  ring

variable [DrumAPI]

include a

theorem b_leeward (r s) : Leeward (D.extend A) (Z.branch r x s) :=
  leeward_sup (h.extend a) fun t =>
    ⟨(leeward z r t).toCalm.rectangle h (u.free _),
      ((z.stitched r t).rectangle h a (u.free _).toRegular).up⟩

theorem b_stitched (r s) : (D.extend A).Stitched (Z.branch r x s)
    (distn D Z A x r s) :=
  (b_leeward z h u a r s).stitched (b_len z h u a r s)

theorem pay_branch (r) :
    pay (fun s => (D.extend A).frac (Z.branch r x s)) =
      pay (fun t => D.frac (Z.tier r t)) + 1 / Fintype.card R * x.mean :=
  (pay_congr (fun s => (b_stitched z h u a r s).frac (h.extend a))).trans
    (pay_distn z h u a r)

theorem b_host (r s B w) : W.BHost (D.S B w * A) (Z.branch r x s B w) :=
  (((b_stitched z h u a r s).stable B).regular w).toBHost

omit a in
theorem b_tight (r s) : (D.extend A).Tight (Z.branch r x s) := by
  intro B B' le w
  rw [up_extend, (roof z u ..).comap (by wt) (h.mono_up le w)]
  exact (Finset.sup_congr rfl (fun t _ => congrArg (· * _) (z.tight r t le w))).trans
    (branch_apply ..).symm

end OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Wind
