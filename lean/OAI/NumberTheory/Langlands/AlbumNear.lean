module

public import OAI.NumberTheory.Langlands.AlbumRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Projector

/-!
# Thin variations of literal shear lattices

The gap cost of a pushfront through a narrow bundle is bounded
by the window length used there. This controls literal shear
variations (on the blue set, the changes factor through narrow
blocks up to negligible errors). It also pays for widening.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open BF BL

namespace Length

variable {C : Ac} [Abel C] [Tau C] {A B Q : FB C} (ℓ : Length C ℝ)

lemma bGap_moves (T : BL A) (x y : ℝ) :
    ℓ.bGap (T.move x) (T.move y) = max (x - y) 0 * ℓ (win 1 A) := by
  rcases le_total y x with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), ← bRank_sub_of_le _ (move_mono le_rfl h),
      bRank_move, bRank_move]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul, bGap_of_le _ (move_mono le_rfl h)]

lemma bGap_through {f : Mor (bd C A) (bd C B)}
    {l : Mor (bd C A) (bd C Q)} {r : Mor (bd C Q) (bd C B)}
    {L : BL A} {M : BL B} {U V : BL Q}
    (hl : Sends l L U) (hr : Sends r V M)
    (he : Sends (f - l ≫ₐ r) L M) :
    ℓ.bGap (push f L M) M ≤ ℓ.bGap U V := by
  have low := le_push r U M
  have hi : push f L M ≤ push r U M := by
    apply (push_le ..).mpr
    refine ⟨?_, low⟩
    simpa using (he.mono le_rfl low).add (hl.seq (sends_push _ _ _))
  apply le_trans (ℓ.bGap_mono hi le_rfl)
  simpa [bGap_of_le _ le_rfl] using ℓ.bGap_push_le r U M hr

lemma bGap_shears (f g : Mor (bd C A) (bd C B)) (L : BL A) (M : BL B) :
    ℓ.bGap (act (bshear f) (L.sum M)) (act (bshear g) (L.sum M)) =
      ℓ.bGap (push (f - g) L M) M := by
  have i : bshear f = (bshear (f - g)).trans (bshear g) := by
    simpa using bip.shear_add (f - g) g
  rw [i, act_trans, bGap_act, bGap_shear]

end Length

namespace ArithmeticIntersections.Reel

open Filter

variable {p : ℕ} [Fact p.Prime] {X Y Z : Block}
  {C : Ac.{0}} [Abel C] [Tau C] {ℓ : Length C ℝ} {d : Shelf p (BF C)}

namespace Shelf.ReadyFor

variable (h : d.ReadyFor ℓ) (a : PosReal)
include h

lemma sends {M : Ink X Y (QpBar p)} (m : M.Small) (x y : ℝ)
    (b : M.Bound (y - x)) :
    Sends (d.arrow a M) ((base _).move (a * x)) ((base _).move (a * y)) := by
  simpa [move_move, mul_sub] using ((bound_iff ..).mp (h.bound a m b)).move (a * x)

lemma through {M : Ink X Y (QpBar p)} {L : Ink X Z (QpBar p)} {R : Ink Z Y (QpBar p)}
    (m : M.Small) (l : L.Small) (r : R.Small)
    (x y : ℝ) {u v : ℝ} (bl : L.Bound u) (br : R.Bound v)
    (be : (M - L.seq R).Bound (y - x)) :
    ℓ.bGap (push (d.arrow a M) ((base _).move (a * x)) ((base _).move (a * y)))
      ((base _).move (a * y)) ≤ max (a * (x + u + v - y)) 0 * Z.rank := by
  have he := h.sends a (m.sub (l.seq r)) _ _ be
  rw [arrow, (h.law a).sub m (l.seq r), (h.law a).seq l r] at he
  apply le_trans (ℓ.bGap_through
    (h.sends a l x (u + x) (by simpa))
    (h.sends a r (y - v) y (by simpa)) he)
  rw [ℓ.bGap_moves, h.win,
    show a * (u + x) - a * (y - v) = a * (x + u + v - y) by ring]

variable {r : Request p} (c : r.f.Clean)
include c

lemma gap_dry {δ ε} (k : r.f.Thin δ (r.s - r.r) ε) {x y}
    (hx : x ∈ r.f.blue) (hy : y ∈ r.f.blue) (he : r.f.sep x y ≤ δ) :
    ℓ.bGap (d.dry r x) (d.dry r y) ≤ max (r.a * (r.r + r.f.cost - r.s)) 0 * ε := by
  obtain ⟨Z, L, R, hz, l, bl, rr, br, be⟩ := k.factor c hy hx he
  rw [← bGap_act (h.axis r.a r.X r.Y), dry, dry,
    h.imprint_eq _ (Request.good_frame c hx) (Request.bound_frame c hx),
    h.imprint_eq _ (Request.good_frame c hy) (Request.bound_frame c hy)]
  erw [h.axis_frame r.a (c.entry_small hx), h.axis_frame r.a (c.entry_small hy),
    ℓ.bGap_shears]
  have m := (c.entry_small hx).sub (c.entry_small hy)
  have t := h.through r.a m l rr r.r r.s bl br be
  rw [arrow, (h.law _).sub (c.entry_small hx) (c.entry_small hy), add_zero] at t
  exact t.trans (mul_le_mul_of_nonneg_left hz (le_max_right _ _))

end Shelf.ReadyFor

namespace Ink.Halo

variable {P : Ink Y Y (QpBar p)} {δ t : ℝ} (k : P.Halo δ) (ht : 0 ≤ t)
include k ht

lemma widen_inv : (P.widen t).inv.Bound 0 :=
  .add (.sub .id k.bound) ((k.bound.seq Twist.shift_inv_bound).mono (by simpa))

omit ht in
lemma widen_factor :
    ∃ (Z : Block) (L : Ink Y Z (QpBar p)) (R : Ink Z Y (QpBar p)),
      Z.rank < δ ∧ L.Small ∧ R.Small ∧ L.Bound 0 ∧ R.Bound t ∧
      ((P.widen t).hom - L.seq R).Bound 0 := by
  obtain ⟨Z, L, R, hz, l, r, bl, br, fac⟩ := k.span
  let F := Twist.shift p Y t
  have g : F.Good := Twist.good_shift
  refine ⟨Z, L, R.seq F.hom, hz, l, r.seq g.small, bl,
    (br.seq Twist.shift_bound).mono (zero_add _).le, ?_⟩
  intro c hc
  filter_upwards [fac, (Bound.id.sub k.bound) c hc] with i hi b
  change Tally i (1 - P i + F.hom i * P i - (F.hom i * R i) * L i) c
  rwa [Matrix.mul_assoc, hi, add_sub_cancel_right]

end Ink.Halo

namespace Shelf.ReadyFor

variable (h : d.ReadyFor ℓ) (a : PosReal)
include h

lemma turn_refl : h.turn a (F := Twist.refl p X) Twist.good_refl = .refl _ :=
  IsoA.ext ((h.law a).id _)

lemma axis_pair {W} {F : Twist p X Y} {G : Twist p Z W} (f : F.Good) (g : G.Good) :
    act (h.axis a Y W) (act (h.turn a (f.pair g)) (base _)) =
      (act (h.turn a f) (base _)).sum (act (h.turn a g) (base _)) := by
  have u : act (h.axis a X Z).symm (base _) = base _ := by
    rw [← h.axis_base a, act_symm_act]
  rewrite [← u, ← act_trans, ← act_trans, sum_act, sum_base]
  refine congrArg (fun i : IsoA (bd C (bip (d.obj a X) (d.obj a Z))) _ => act i (base _)) ?_
  exact IsoA.ext ((h.law a).axis_pair f g)

lemma widen {P : Ink Y Y (QpBar p)} {δ t : ℝ} (k : P.Halo δ) (ht : 0 ≤ t) :
    base _ ≤ act (h.turn a (F := P.widen t) k.good_widen) (base _) ∧
    ℓ.bGap (act (h.turn a (F := P.widen t) k.good_widen) (base _)) (base _) ≤
      a * t * δ := by
  have g : (P.widen t).Good := k.good_widen
  constructor
  · apply (le_act ..).mpr
    simpa using! (bound_iff ..).mp (h.bound a g.inv_small (k.widen_inv ht))
  obtain ⟨Z, L, R, hz, l, r, bl, br, be⟩ := k.widen_factor (t := t)
  have u := h.through a g.small l r 0 0 bl br (by simpa)
  have hn := mul_nonneg a.prop.le ht
  simp [max_eq_left hn] at u
  exact le_trans (ℓ.bGap_mono ((act_le ..).mpr (sends_push _ _ _)) le_rfl)
    (u.trans (mul_le_mul_of_nonneg_left hz.le hn))

lemma gap_blur {r : Request p} (c : r.f.Clean)
    {δ z F} (hF : F ∈ r.blur δ z)
    {x} (hx : x ∈ r.f.blue)
    {P : Ink r.Y r.Y (QpBar p)} (k : P.Halo δ) (e : F = (r.swell P).seq (r.frame x)) :
    d.dry r x ≤ d.imprint r.a F r.blurCost ∧
      ℓ.bGap (d.imprint r.a F r.blurCost) (d.dry r x) ≤ r.a * r.gain * δ := by
  have w : (r.swell P).Good := Twist.good_refl.pair k.good_widen
  have f := Request.good_frame c hx
  obtain ⟨lo, paid⟩ := h.widen r.a k (Request.gain_nonneg c)
  rw [dry, h.imprint_eq _ f (Request.bound_frame c hx),
    h.imprint_eq _ (Request.good_blur c hF) (Request.bound_blur c hF)]
  subst F
  rw [h.turn_seq _ w f, act_trans, bGap_act]
  have core : act (h.axis r.a r.X r.Y) (act (h.turn r.a w) (base _)) =
      (base _).sum (act (h.turn r.a (F := P.widen r.gain) k.good_widen) (base _)) := by
    have g : (Twist.refl p r.X).Good := Twist.good_refl
    have s := h.axis_pair r.a g (show (P.widen r.gain).Good from k.good_widen)
    simpa [turn_refl] using! s
  constructor
  · apply OrderIso.monotone
    rw [← (act (h.axis r.a r.X r.Y)).le_iff_le, core]
    erw [h.axis_base r.a r.X r.Y, ← sum_base]
    exact sum_mono le_rfl lo
  · rw [← bGap_act (h.axis r.a r.X r.Y), core]
    erw [h.axis_base r.a r.X r.Y, ← sum_base, ℓ.bGap_sum_right]
    exact paid

end Shelf.ReadyFor

end ArithmeticIntersections.Reel

end OAI.NumberTheory.Langlands
