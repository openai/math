module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control.Score
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Charged tape estimates

Send a score to the tape. On each page bound the actual word, after
discounting, with an allowance for growth past a suitable edge. On
a stack interval one can interpolate the bound between the two
endpoints; on a fringe the extra shift transfers growth toward the
future. The marker for each estimate will not fall past the last
source.

Uniformly over pages we get both a sensing envelope for each
slot (to constants) and a budget bound relative to the discount
(with a small power loss).

The fact that right multiplication by a power of longitudinal
derivative acts as a shift on monomials will be useful throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow Ultra.UPar

open Ultra Ultra.Budget Param Cal Weyl
open scoped Matrix.Norms.Elementwise

/-! ## Shifts -/

section

variable [UIdx]

lemma coeff_notch (X : EndW) (u : Mono) :
    (X * notch).coeff u = X.coeff (u + Mono.long (-(shiftOrder:ℤ))) :=
  WOp.coeff_mul_long ..

lemma coeff_notch_shift (X : EndW) (u : Mono) :
    (X * notch).coeff (u + Mono.long shiftOrder) = X.coeff u := by
  rw [coeff_notch, add_assoc, ← Mono.long_add, add_neg_cancel, Mono.long_zero, add_zero]

lemma norm_mul_notch (X : EndW) :
    ‖X * notch‖ = ‖X‖ :=
  le_antisymm
    (WOp.norm_le.mpr fun u => by rw [coeff_notch]; apply WOp.norm_coeff_le)
    (WOp.norm_le.mpr fun u => by rw [← coeff_notch_shift]; apply WOp.norm_coeff_le)

lemma move_notch (r : Frame.Rates) (t : ℝ) :
    r.move t notch = r.moveFactor t (Mono.long shiftOrder) • notch := by
  refine WOp.ext fun u => ?_
  rw [r.coeff_move, WOp.coeff_smul, notch, WOp.letter, WOp.coeff_single]
  split
  · rename_i e
    subst u
    rw [Matrix.mul_one, ← r.rot_add, add_neg_cancel, r.rot_zero]
  · simp

lemma norm_notch : ‖notch‖ ≤ 1 := by
  refine WOp.norm_le.mpr fun u => ?_
  rw [notch,WOp.letter,WOp.coeff_single]
  split
  · exact Hue.norm_color_le 0
  · simp

end

lemma tag_cases (t : Hy Tag) : Ev (t = none) ∨
    ∃ (c : Hy ℤ) (u : Hy Mono) (d : Hy (Fin 4)), Ev (t = some (c,u,d)) := by
  by_cases e : Ev (t = none)
  · left; exact e
  right
  let g : Hy (ℤ × Mono × Fin 4) := t.getD (0,0,0)
  refine ⟨g.1,g.2.1,g.2.2,?_⟩
  filter_upwards [ev_not.mpr e] with _ h
  dsimp [g]
  generalize t = t' at h ⊢
  rcases t' with _|_
  · cases h rfl
  · rfl

lemma ev_le_total {α : Type} [LinearOrder α] (a b : Hy α) :
    Ev (a ≤ b) ∨ Ev (b ≤ a) :=
  ev_or.mp (.of_forall (le_total _ _))

section

variable [Device] [Playback] [Scale] {i k p : Hy ℤ} {x : Hy Score} {a t : Hy ℝ}

lemma move_notch_stamp [RatesOk] {z : Hy Plate} (hz : AlivePlate z) (s t : Hy ℝ) :
    Ev ((rates z).move (t-s) notch =
      hh ^ (-(shiftOrder * (stamp z t - stamp z s))) • notch) := by
  filter_upwards [moveFactor_stamp hz (t-s) (Mono.long shiftOrder)] with _ e
  rw [move_notch, e, stamp_sub, Mono.gain_long, Frame.Rates.weight_zero,
    Int.cast_natCast, mul_one, neg_mul]

lemma fee_notch [RatesOk] {z : Hy Plate} (hz : AlivePlate z) (s t : Hy ℝ)
    (X : Hy EndW) :
    Ev (‖X * ((rates z).move (t-s) notch)‖ =
      ‖X‖ * hh ^ (-(shiftOrder * (stamp z t - stamp z s)))) := by
  filter_upwards [move_notch_stamp hz s t, hz.ok.pos] with _ e p
  rw [e, WOp.mul_smul, norm_smul, norm_mul_notch,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos p _).le, mul_comm]

/-! ## Carrying a discounted message -/

/-- Post-discount cost permitted at one time. For each possible
marker (edge at which we can charge), allows growth at twice the
shift rate towards the future; in fact the time won't get far
later than the marker unless it is i itself. -/
structure Permit (i : Hy ℤ) (t a : Hy ℝ) : Prop where
  np : Ev (a ≤ 0)
  last : Ev (stamp (plate i) t ≤ stamp (plate i) (edge i) + 2 * stackUnit) →
    Ev (a ≤ -(2 * shiftOrder * (stamp (plate i) t - stamp (plate i) (edge i))))
  short {k : Hy ℤ} : Slot i k →
    Ev (stamp (plate i) t ≤ stamp (plate i) (edge k) + smudge) →
    Ev (a ≤ -(2 * shiftOrder * (stamp (plate i) t - stamp (plate i) (edge k))))

def freight : Hy (ℤ → Score → ℤ → ℤ → EndW) :=
  fun i x k p => charge i x k (cal.time p) * assign (plate i) k p

variable [DeviceOK] [RatesOk]

namespace Balanced

variable (hx : Balanced i x) (hi : AliveStack i) (s : Slot i k) (hp : Ev (p ∈ pages k))
  (h : Permit i (cal.time p) a)
include hx hi s hp h

private lemma freight_left (e : Ev (p < Low.hi k)) :
    ‖freight i x k p‖ ≲[level YY] hh ^ a := by
  have hz := plate_alive hi
  have g := h.short s (stamp_before_hi hz (s.alive hi) e)
  have w : ‖charge i x k (cal.time p)‖ ≲[level YY] hh ^
      (a + shiftOrder * (stamp (plate i) (cal.time p) - stamp (plate i) (edge k))) := by
    apply hx.charge_bound hi
    intro u d
    have b := excess_start hi.ok i k (cal.time p) u
    have n := net_bound hi d
    rcases ev_le_total (stamp (plate i) (cal.time p)) (stamp (plate i) (edge k)) with l|r
    · upar [b, h.np, cross (n.mono And.left) l]
    · upar [b, g, cross (n.mono And.right) r]
  have f : Ev (‖freight i x k p‖ = ‖charge i x k (cal.time p) *
      ((rates (plate i)).move (cal.time p - edge k) notch)‖) :=
    filter_all _ => by rw [freight, assign_left _ (mem_pages.mp ¡hp).1 ¡e]
  ugrow [f, fee_notch hz (edge k) (cal.time p) (charge i x k (cal.time p)), w, hi.ok.pos]

omit hx in
private lemma right_fare :
    Ev (a ≤ -(2 * shiftOrder *
      (stamp (plate i) (cal.time p) - stamp (plate i) (edge (k+1))))) ∧
    (Ev (k = i) →
      Ev (a ≤ -(2 * shiftOrder *
        (stamp (plate i) (cal.time p) - stamp (plate i) (edge k))))) := by
  have hz := plate_alive hi
  have w := (stamp_pages hz (s.alive hi) hp).mono And.right
  by_cases e : Ev (k = i)
  · have g : Ev (stamp (plate i) (edge k) = stamp (plate i) (edge i)) :=
      e.mono fun e => by rw [e]
    have b := stamp_succ hz (s.alive hi)
    have a := h.last (by upar [w,g,b])
    exact ⟨by upar [a,b,g], fun _ => by upar [a,g]⟩
  · exact ⟨h.short (s.succ (ev_not.mpr e)) w, (e · |>.elim)⟩

private lemma right_charge (e : Ev (Low.hi k ≤ p)) :
    ‖charge i x k (cal.time p)‖ ≲[level YY] hh ^ (a / 2) := by
  apply hx.charge_bound hi
  intro u d
  obtain ⟨f,g⟩ := right_fare hi s hp h
  have t := stamp_after_hi (plate_alive hi) e
  have u₁ := excess_start hi.ok i k (cal.time p) u
  have n := (net_bound hi d).mono And.right
  by_cases endpt : Ev (k = i)
  · upar [u₁, cross n t, g endpt]
  rcases ev_le_total (net i u) 0 with nn|nn
  · upar [u₁, cross nn t, h.np]
  have u₂ := excess_end hi.ok (ev_not.mpr endpt) (cal.time p) u
  rcases ev_le_total (stamp (plate i) (cal.time p))
    (stamp (plate i) (edge (k+1))) with l|r
  · upar [u₂, cross nn l, h.np]
  · upar [u₂, cross n r, f]

private lemma freight_bound :
    ‖freight i x k p‖ ≲[level YY] hh ^ a := by
  by_cases l : Ev (p < Low.hi k)
  · exact hx.freight_left hi s hp h l
  have r := (ev_not.mpr l).mono fun g => le_of_not_gt g
  have c := hx.right_charge hi s hp h r
  have ca := c.trans (rpow_bound hi.ok _ (b := a) (by upar [h.np]))
  by_cases m : Ev (p < lo (k+1))
  · refine Budget.Bound.trans (.of_ev_eq ?_) ca
    exact filter_all _ => by rw [freight, assign_mid _ ¡r ¡m, WOp.mul_one]
  let X : Hy EndW := charge i x k (cal.time p)
  let Y : Hy EndW :=
    X * ((rates (plate i)).move (cal.time p - edge (k+1)) notch)
  have f := (right_fare hi s hp h).1
  have y : ‖Y‖ ≲[level YY] hh ^ a := by
    refine Budget.Bound.trans (.of_ev_eq
      (fee_notch (plate_alive hi) (edge (k+1)) (cal.time p) X)) ?_
    refine (c.mul (rpow_bound hi.ok _ (b := a/2) (by upar [f]))).trans ?_
    ugrow [hi.ok.pos]
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (ca.add y)
  filter_upwards [ev_not.mpr m, hp] with _ m hp
  rw [freight, assign_right _ (le_of_not_gt m) (mem_pages.mp hp).2, WOp.mul_sub, WOp.mul_one]
  exact norm_sub_le X Y

end Balanced

/-! ## Sending the tape -/

def tape : Hy (ℤ → Score →ₗ[ℝ] (ℤ → EndW)) :=
  fun i =>
  { toFun := fun x => Direct (plate i) x.2
    map_add' := by
      intro x y
      funext p
      simp [Direct, WOp.add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro r x
      funext p
      simp [Direct, Finset.smul_sum] }

omit [Scale] [DeviceOK] [RatesOk] in
lemma freight_sum [UIdx] (i : ℤ) (x : Score) (p : ℤ) :
    discount i (cal.time p) • tape i x p = ∑ k ∈ trio p, freight i x k p := by
  change _ • Direct _ _ _ = _
  rw [Direct, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => (WOp.smul_mul ..).symm

namespace Balanced

variable (hx : Balanced i x)
include hx

omit [Scale] [DeviceOK] [RatesOk] in
lemma short : Short (tape i x) :=
  fun p => hx.shape.mono fun h => depth_direct _ _ h.depth p

variable (hi : AliveStack i)
include hi

lemma carry (h : Permit i (cal.time p) a) :
    ‖discount i (cal.time p) • tape i x p‖ ≲[level YY] hh ^ a := by
  simp only [freight_sum]
  apply bound_norm_sum
  · simp only [card_trio]
    exact (Std.const _).level_bound
  intro k _
  by_cases e : Ev (p ∈ pages k)
  · by_cases s : Ev (k ∈ scope i)
    · exact hx.freight_bound hi s e h
    refine .of_abs_le ?_
    filter_upwards [hx.outside (ev_not.mpr s)] with _ g
    simp [freight,charge,g]
  refine .of_abs_le ?_
  filter_upwards [ev_not.mpr e] with _ g
  simp [freight, assign_zero _ g]

lemma budget (p : Hy ℤ) :
    ‖discount i (cal.time p) • tape i x p‖ ≲[level YY] hh ^ (-(q0/100)) := by
  apply hx.carry hi
  exact ⟨by upar, fun h => by upar [h], fun _ h => by upar [h]⟩

end Balanced

/-! ## Slot envelope -/

lemma Balanced.carry_slot (hx : Balanced i x) (hi : AliveStack i)
    (h : Permit i (cal.time p) (a + bill i (cal.time p) - bill i (edge k))) :
    ‖discount i (edge k) • tape i x p‖ ≲[level YY] hh ^ a := by
  have g := hx.carry hi h
  simp only [norm_smul, Real.norm_eq_abs] at g ⊢
  ugrow [g, hi.ok.pos, discount_eq hi.ok i (cal.time p), discount_eq hi.ok i (edge k)]

section

variable (hi : AliveStack i) (s : Slot i k)
include hi s

/-- Beyond this slot the cost can worsen on a somewhat faster
exponential scale. -/
private lemma future_permit (h : Ev (stamp (plate i) (edge k) ≤ stamp (plate i) t)) :
    Permit i t (-((B/2 : ℝ) * (stamp (plate i) t - stamp (plate i) (edge k))) +
      bill i t - bill i (edge k)) := by
  unfold bill
  have hz := plate_alive hi
  refine ⟨by upar [h], fun _ => by upar [h, stamp_edge_le hz s.hi], ?_⟩
  intro j r e
  by_cases l : Ev (j < k)
  · upar [h,e, stamp_gap hz (r.alive hi) l]
  · upar [h, stamp_edge_le hz ((ev_not.mpr l).mono fun e => le_of_not_gt e)]

/-- In the past allow slow growth. The allowance absorbs fringe
costs even if relying on a charge at an earlier slot. -/
private lemma past_permit (h : Ev (stamp (plate i) t ≤ stamp (plate i) (edge k))) :
    Permit i t (q0 * (stamp (plate i) t - stamp (plate i) (edge k)) +
      bill i t - bill i (edge k)) := by
  unfold bill
  have hz := plate_alive hi
  refine ⟨by upar [h], fun _ => by upar [h, stamp_edge_le hz s.hi], ?_⟩
  intro j r e
  by_cases l : Ev (j < k)
  · upar [e, stamp_gap hz (r.alive hi) l]
  · upar [h, stamp_edge_le hz ((ev_not.mpr l).mono fun e => le_of_not_gt e)]

end

omit [Device] [Playback] [Scale] [DeviceOK] [RatesOk] in
lemma q0_le : Ev (q0 ≤ α^9/8) := by upar

lemma Balanced.envelope (hx : Balanced i x) (hi : AliveStack i)
    (s : Slot i k) (p : Hy ℤ) :
    ‖discount i (edge k) • tape i x p‖ ≲[level YY]
      Real.exp (-(α ^ 9 / 2) * (rates (plate i)).κ * (cal.time p - edge k)) +
      Real.exp ((B / 2 : ℝ) * (rates (plate i)).κ * (cal.time p - edge k)) := by
  have hz := plate_alive hi
  rcases ev_le_total (edge k) (cal.time p) with e|e
  · refine (hx.carry_slot hi (future_permit hi s (stamp_le hz e))).trans
      (.of_le ((hi.ok.rpow_pos _).mono le_of_lt) ?_)
    filter_upwards [stamp_scale hi.ok (plate i) ((B : ℝ)/2) (cal.time p-edge k)] with _ g
    rw [g, stamp_sub]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  · refine (hx.carry_slot hi (past_permit hi s (stamp_le hz e))).trans
      (.of_le ((hi.ok.rpow_pos _).mono le_of_lt) ?_)
    have f : Ev (q0 ≤ α^9/2) := by upar
    filter_upwards [stamp_scale hi.ok (plate i) (-q0) (cal.time p-edge k),
      pace_pos hz, f, e] with _ g pκ f e
    rw [stamp_sub, neg_mul q0 (_ - _), neg_neg] at g
    rw [← g]
    refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_right (neg_le_neg f) pκ.le) (sub_nonpos.mpr e))

end

/-! ## Separation at an edge

Observe the discounted charges at the shared edge. Locally one
sees the back charge and a shifted difference of the front and
back charges. Linearly independent: even throwing out glints,
the shift visibly separates them.
-/

section
open scoped RealArith

variable [UIdx] {r : Frame.Rates} (vr : r.Valid invHalf)
  (gap : 2 * rowDepth < shiftOrder)
include vr gap

private lemma shifted_gain {Y : EndW} (b : Y.depth ≤ rowDepth) :
    (Y * notch).On (fun u => u.gain r.weight < -(rowDepth:ℝ)) := by
  refine WOp.on_iff.mpr fun u h => ?_
  rw [coeff_notch]
  refine WOp.on_iff.mp (WOp.depth_le.mp b) _ fun d => h ?_
  have e := (abs_le.mp (vr.abs_gain_le _)).2.trans (Nat.cast_le.mpr d)
  rw [Mono.gain_add, Mono.gain_long, Frame.Rates.weight_zero, Int.cast_neg,
    Int.cast_natCast, neg_neg, mul_one] at e
  have e' : 2 * (rowDepth:ℝ) < shiftOrder := by exact_mod_cast gap
  rarith [e,e']

private lemma separate {X Y : EndW} (a : X.depth ≤ rowDepth) (b : Y.depth ≤ rowDepth) :
    ‖Y‖ ≤ ‖X + Y*notch‖ := by
  rw [← norm_mul_notch Y]
  refine WOp.norm_le.mpr fun u => ?_
  by_cases d : u.depth ≤ rowDepth
  · have h := WOp.on_iff.mp (shifted_gain vr gap b) u
      (not_lt.mpr ((neg_le_neg (Nat.cast_le.mpr d)).trans (abs_le.mp (vr.abs_gain_le _)).1))
    rw [h, norm_zero]
    exact norm_nonneg _
  · apply le_trans _ (WOp.norm_coeff_le _ u)
    rw [WOp.coeff_add, WOp.on_iff.mp (WOp.depth_le.mp a) u d, zero_add]

private lemma distinguish (X Y Z W : EndW)
    (e : W = Z + (Y-X)*notch) (a : X.depth ≤ rowDepth)
    (b : Y.depth ≤ rowDepth) (c : Z.depth ≤ rowDepth)
    (d : (WOp.glint invHalf W).depth ≤ rowDepth) :
    ‖X‖ + ‖Y‖ ≤ 15 * ‖W - WOp.glint invHalf W‖ + 6 * ‖X-Z‖ + 2 * ‖WOp.glint invHalf Y‖ := by
  let G := WOp.glint invHalf
  change _ ≤ 15 * ‖W - G W‖ + _ + 2 * ‖G Y‖
  change (G W).depth ≤ _ at d
  have s : ‖Y-X‖ ≤ ‖W - G W‖ := by
    apply le_trans (separate vr gap (WOp.depth_sub_le c d) (WOp.depth_sub_le b a))
    rw [sub_add_eq_add_sub, ← e]
  have t : ‖Y-W‖ ≤ ‖Y-X‖ + ‖X-Z‖ + ‖Y-X‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) (le_of_eq (by
        rw [e, norm_sub_rev, add_sub_cancel_left, norm_mul_notch]))))
  have u : ‖G W‖ ≤ ‖G Y‖ + 2 * ‖Y-W‖ := by
    have g := norm_sub_le (G Y) (G (Y-W))
    rw [← map_sub, sub_sub_cancel] at g
    exact g.trans (add_le_add_right (WOp.norm_glint ..) _)
  rarith [s,t,u, norm_le_norm_sub_add Y W, norm_le_norm_sub_add W (G W),
    norm_le_norm_sub_add X Y, norm_sub_rev X Y]

end

variable [Device] [Playback]

/-- Incoming charge from right stack at edge k. -/
def rightCharge : Hy (ℤ → Score → ℤ → EndW) :=
  fun i x k => charge i x k (edge k)

/-- Incoming charge from left. -/
def leftCharge : Hy (ℤ → Score → ℤ → EndW) :=
  fun i x k => charge i x (k-1) (edge k)

/-- Dark remainder discarded. -/
def brightLeft : Hy (ℤ → Score → ℤ → EndW) :=
  fun i x k => WOp.cut (bright i) (leftCharge i x k)

/-- Edge signal being tested. -/
def mark : Hy (ℤ → Score → ℤ → EndW) :=
  fun i x k => brightLeft i x k + (rightCharge i x k - leftCharge i x k)*notch

section

variable [UIdx] {p k : ℤ} (l : lo k ≤ p) (r : p < hi k)
include l r

omit [Playback] in
omit l r in
private lemma hi_before_lo {j k : ℤ} (e : j < k) : hi j ≤ lo k := by
  rcases (show j+1 ≤ k by omega).eq_or_lt with e|e
  · rw [← e]; exact hi_lo _
  exact (hi_le_next _).trans
    ((cal.stackCycle_strictMono.monotone (by omega : j+1 ≤ k-1)).trans (prev_le_lo _))

omit [Playback] in
private lemma no_others (j : ℤ) (h : p ∈ pages j) : j = k ∨ j = k - 1 := by
  obtain ⟨u,v⟩ := mem_pages.mp h
  have : k ≤ j+1 := le_of_not_gt fun g => v.not_ge ((hi_before_lo g).trans l)
  have : j ≤ k := le_of_not_gt fun g => r.not_ge ((hi_before_lo g).trans u)
  omega

private lemma only_two (z : Plate) (f : ℤ → EndW) :
    (∑ j ∈ trio p, f j * assign z j p) =
      f k * assign z k p + f (k-1) * assign z (k-1) p := by
  have hk := trio_of_mem (mem_pages.mpr ⟨l, r.trans_le ((hi_lo k).trans (lo_hi _))⟩)
  have hp : p ∈ pages (k-1) := by
    rw [mem_pages, sub_add_cancel]
    exact ⟨(lo_hi _).trans ((hi_before_lo (by omega : k-1 < k)).trans l), r⟩
  rw [← Finset.sum_pair (f := fun j => f j * assign z j p) (by omega : k ≠ k-1)]
  have sub := Finset.insert_subset hk (Finset.singleton_subset_iff.mpr (trio_of_mem hp))
  refine (Finset.sum_subset sub ?_).symm
  intro j _ g
  rw [assign_zero, WOp.mul_zero]
  intro h
  exact g (by simpa using no_others l r j h)

private lemma tape_edge (i : ℤ) (x : Score) :
    discount i (edge k) • tape i x p =
      (rates (plate i)).move (cal.time p - edge k)
        (leftCharge i x k + (rightCharge i x k - leftCharge i x k)*notch) := by
  let R := (rates (plate i)).move (cal.time p - edge k)
  let f (j : ℤ) := (rates (plate i)).move (cal.time p - edge j) (x.2 j)
  have m (j : ℤ) : discount i (edge k) • f j = R (charge i x j (edge k)) := by
    unfold charge R
    rw [map_smul, ← Frame.Rates.move_add, sub_add_sub_cancel]
  change _ • (∑ j ∈ trio p, f j * assign (plate i) j p) = _
  rw [only_two l r, smul_add, ← WOp.smul_mul, ← WOp.smul_mul, m, m,
    assign_left _ l r, assign_right, sub_add_cancel, WOp.mul_sub, WOp.mul_one,
    map_add, Frame.Rates.move_mul, map_sub, WOp.sub_mul, add_comm, sub_add_eq_add_sub]
  · unfold leftCharge rightCharge R
    rw [← add_sub_assoc]
  · simpa
  · simpa

end

variable [Scale] [RatesOk]

omit [Device] [Playback] [Scale] [RatesOk] in
lemma lim_exp {x : Hy ℝ} (h : Lim x) : Lim (Real.exp x) := by
  obtain ⟨c,s,-,e⟩ := bound_level_iff.mp h
  simp only [abs_one, mul_one] at e
  exact Budget.Bound.trans
    (.of_le (.of_forall (Real.exp_pos x).le)
      (e.mono fun g => Real.exp_le_exp.mpr ((le_abs_self _).trans g)))
    (s.map Real.exp).level_bound

lemma lim_moveFactor {z : Hy Plate} (hz : AlivePlate z) {t : Hy ℝ} (ht : Lim t)
    {u : Hy Mono} (hu : Lim u.depth) :
    Lim ((rates z).moveFactor t u) := by
  have g : Lim (u.gain (rates z).weight) :=
    Budget.Bound.trans (.of_abs_le ((RatesOk.valid hz).mono fun v =>
      (v.abs_gain_le _).trans (le_abs_self _))) hu
  refine Budget.Bound.trans (.of_ev_eq ((RatesOk.valid hz).mono fun v =>
    v.moveFactor_eq t u)) (lim_exp ?_)
  exact (ht.mul_left (pace_same hz).1).neg.mul_left g

lemma lim_move {z : Hy Plate} (hz : AlivePlate z) {t : Hy ℝ} (ht : Lim t)
    {X : Hy EndW} (h : Lim X.depth) :
    ‖(rates z).move t X‖ ≲[level YY] ‖X‖ := by
  obtain ⟨u,d,g⟩ := word_coeff_max ((rates z).move t X)
  have du : Lim u.depth :=
    Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (d.mono fun d => Nat.cast_le.mpr (by simpa using d))) h
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (g.mono fun g => g.le.trans ((rates z).norm_coeff_move t X u))).trans
      ((lim_moveFactor hz ht du).mul_left
        ((Std.const 4).level_bound.mul_left
          (.of_le (.of_forall (norm_nonneg _)) (.of_forall (X.norm_coeff_le u)))))

namespace Balanced

variable {i k : Hy ℤ} {x : Hy Score} (hx : Balanced i x)
include hx

omit [Scale] [RatesOk] in
lemma left_depth (k : Hy ℤ) : Ev ((leftCharge i x k).depth ≤ rowDepth) :=
  hx.depth_charge (k-1) (edge k)

omit [Scale] [RatesOk] in
lemma right_depth (k : Hy ℤ) : Ev ((rightCharge i x k).depth ≤ rowDepth) :=
  hx.depth_charge k (edge k)

omit [Scale] [RatesOk] in
lemma brightLeft_depth (k : Hy ℤ) : Ev ((brightLeft i x k).depth ≤ rowDepth) :=
  (hx.left_depth k).mono fun g => (WOp.depth_cut ..).trans g

omit [Scale] [RatesOk] in
lemma mark_depth (k : Hy ℤ) : Ev ((mark i x k).depth ≤ senseDepth) := by
  filter_upwards [hx.left_depth k, hx.right_depth k, hx.brightLeft_depth k] with _ a b c
  exact WOp.depth_add_le (c.trans (Nat.le_add_right ..))
    ((WOp.depth_mul_le ..).trans (Nat.add_le_add (WOp.depth_sub_le b a) depth_notch))

variable (hi : AliveStack i)
include hi

lemma right_lim (k : Hy ℤ) : Lim ‖rightCharge i x k‖ :=
  hx.front hi k

lemma left_lim (s : Slot i k) : Lim ‖leftCharge i x k‖ := by
  have e : Ev (k-1 ≠ i) := s.hi.mono fun _ => by omega
  simpa only [leftCharge,sub_add_cancel] using hx.back hi e

lemma mark_lim (s : Slot i k) : Lim ‖mark i x k‖ := by
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_))
    ((hx.left_lim hi s).add ((hx.right_lim hi k).add (hx.left_lim hi s)))
  intro
  refine (norm_add_le ..).trans (add_le_add (WOp.norm_cut ..) ?_)
  rw [norm_mul_notch]
  exact norm_sub_le ..

omit hi hx [Device] [Playback] [Scale] [RatesOk] in
private lemma bounds :
    Ev (2 * rowDepth < shiftOrder ∧ 1 ≤ invHalf ∧ invHalf + 1 ≤ rowDepth ∧ 0 ≤ q0) :=
  by upar

lemma mark_bright (k : Hy ℤ) :
    Ev ((mark i x k).On
      (fun u => u.gain (rates (plate i)).weight ≤ α ^ 9 / 8)) := by
  filter_upwards [RatesOk.valid (plate_alive hi), hx.left_depth k, hx.right_depth k,
    q0_le, bounds] with _ v a b q g
  have j := shifted_gain v g.1 (WOp.depth_sub_le b a)
  exact ((WOp.on_cut (bright i) _).mono fun _ h => le_trans h q).add
    (j.mono fun _ h => h.le.trans ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans
      (g.2.2.2.trans q)))

variable [DeviceOK]

lemma dark_tiny (s : Slot i k) :
    ‖leftCharge i x k - brightLeft i x k‖ ≺[level YY] 1 := by
  classical
  obtain ⟨u,-,e⟩ := word_coeff_max (leftCharge i x k - brightLeft i x k)
  by_cases b : Ev (bright i u)
  · have z : Ev (‖leftCharge i x k - brightLeft i x k‖ = 0) :=
      filter_all _ => by rw [¡e, WOp.coeff_sub, brightLeft, WOp.coeff_cut,
        ite_eq_left ¡b, sub_self, norm_zero]
    ugrow [z]
  have b := ev_not.mpr b
  have t : ‖(leftCharge i x k).coeff u‖ ≺[level YY] 1 := by
    simpa only [leftCharge, sub_add_cancel] using hx.back_dark hi (prev_alive (s.alive hi)) b
  have g : Ev (‖leftCharge i x k - brightLeft i x k‖ = ‖(leftCharge i x k).coeff u‖) :=
    filter_all _ => by rw [¡e, WOp.coeff_sub, brightLeft, WOp.coeff_cut, ite_eq_right ¡b, sub_zero]
  ugrow [g,t]

/-- The tape normalized for testing at slot k is a sensor test,
with witness the edge signal. -/
lemma test (s : Slot i k) :
    Test (plate i) (edge k) (discount i (edge k) • tape i x) (mark i x k) where
  short p := (hx.short p).mono fun h => (WOp.depth_smul ..).trans h
  growth p := hx.envelope hi s p
  depth := hx.mark_depth k
  bound := hx.mark_lim hi s
  bright := hx.mark_bright hi k
  centered p hp := by
    let D : Hy EndW := leftCharge i x k - brightLeft i x k
    have d : Lim D.depth :=
      Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _))
        (filter_all _ => Nat.cast_le.mpr
          (WOp.depth_sub_le ¡(hx.left_depth k) ¡(hx.brightLeft_depth k))))
        (Std.level_bound (by upar))
    intro g
    refine hx.dark_tiny hi s (g.trans ((Budget.Bound.of_ev_eq ?_).trans
      (lim_move (plate_alive hi) hp d)))
    filter_upwards [in_overlap (s.alive hi) hp] with _ ⟨l,r⟩
    rw [Pi.smul_apply, tape_edge l r, mark, ← map_sub, add_sub_add_right_eq_sub]

/-- If the edge signal disappears modulo glints, both charges vanish. -/
lemma vanish (s : Slot i k) (g :
    ‖mark i x k - WOp.glint invHalf (mark i x k)‖ ≺[level YY] 1) :
    ‖leftCharge i x k‖ ≺[level YY] 1 ∧ ‖rightCharge i x k‖ ≺[level YY] 1 := by
  have e : Ev (‖leftCharge i x k‖ + ‖rightCharge i x k‖ ≤
      15 * ‖mark i x k - WOp.glint invHalf (mark i x k)‖ +
        6 * ‖leftCharge i x k - brightLeft i x k‖ +
        2 * ‖WOp.glint invHalf (rightCharge i x k)‖) := by
    filter_upwards [RatesOk.valid (plate_alive hi), bounds, hx.left_depth k, hx.right_depth k,
        hx.brightLeft_depth k] with _ v b dc dr dl
    exact distinguish v b.1 _ _ _ _ rfl dc dr dl
      ((WOp.depth_glint_le _ _ b.2.1).trans b.2.2.1)
  have r : ‖WOp.glint invHalf (rightCharge i x k)‖ ≺[level YY] 1 :=
    hx.front_glint hi (s.alive hi)
  ugrow [e,g,hx.dark_tiny hi s,r]

end Balanced

/-! ## Slot readout -/

/-- Playback of a score. -/
def bounce : Hy (ℤ → Score →ₗ[ℝ] Pair) :=
  fun i => (wake (plate i)).comp (tape i)

/-- Slot discount on a lane. -/
def rebate : Hy (ℤ → Lane → ℝ) :=
  fun i l => discount i (edge (point i l))

variable [Meter]

/-- Report for one of the lane columns. No linearity assumption. -/
def report : Hy (ℤ → Lane → Score → ℝ) :=
  fun i l x => if l.2 = none then x.1 else
    hear i l (rebate i l • (bounce i x).1)

omit [Scale] [RatesOk] in
lemma report_offset [UIdx] (i : ℤ) (a : TT) (c n : ℕ) (x : Score) :
    report i (a, some (c,n)) x =
      hear i (a, some (c,n))
        (wake (plate i) (discount i (edge (i-c)) • tape i x)).1 := by
  rw [report, ite_eq_right (by simp), map_smul]
  rfl

namespace Balanced

variable [DeviceOK] [MeterOk] {i : Hy ℤ} {x : Hy Score}
  (hx : Balanced i x) (hi : AliveStack i)
include hx hi

lemma report_lim {l : Hy Lane} (h : Ev (l ∈ active)) :
    Lim (report i l x) := by
  by_cases ordinary : Ev (l.2 = none)
  · exact Budget.Bound.trans (.of_ev_eq (ordinary.mono fun g => ite_eq_left g)) hx.nominal
  obtain ⟨a,c,n,e⟩ : ∃ (a : Hy TT) (c n : Hy ℕ), Ev (l = (a, some (c,n))) := by
    refine ⟨l.1,(l.2.getD (0,0)).1,(l.2.getD (0,0)).2,?_⟩
    filter_upwards [ev_not.mpr ordinary] with _ g
    generalize l = l' at g ⊢
    rcases l' with ⟨a,_|⟨c,n⟩⟩
    · cases g rfl
    · rfl
  have g : Ev (c ≤ laneN ∧ n < laneR) :=
    filter_all _ => mem_lanes_dark.mp (show (a, some (c,n)) ∈ active from by rw [← ¡e]; exact ¡h)
  obtain ⟨hc,hn⟩ := ev_and.mp g
  refine Budget.Bound.trans (.of_ev_eq ?_)
    ((MeterOk.rank hi a c hc _ _ (hx.test hi (slot_offset i hc))).1 n hn)
  exact filter_all _ => by rw [¡e]; exact report_offset ..

section
variable {a : Hy TT}
  (silent : ∀ l : Hy Lane, Ev (l ∈ active) → Ev (l.a = a) →
    report i l x ≺[level YY] 1)
include silent

private lemma vanish_at {c : Hy ℕ} (hc : Ev (c ≤ laneN)) :
    ‖leftCharge i x (i-c)‖ ≺[level YY] 1 ∧ ‖rightCharge i x (i-c)‖ ≺[level YY] 1 := by
  have s := slot_offset i hc
  refine hx.vanish hi s ((MeterOk.rank hi a c hc _ _ (hx.test hi s)).2 ?_)
  intro n hn h
  exact silent (a, some (c,n))
    (filter_all _ => mem_lanes_dark.mpr ⟨¡hc,¡hn⟩) (.of_forall rfl)
    (h.trans (.of_ev_eq (.of_forall (report_offset ..).symm)))

private lemma vanish_at_slot {k : Hy ℤ} (s : Slot i k) :
    ‖leftCharge i x k‖ ≺[level YY] 1 ∧ ‖rightCharge i x k‖ ≺[level YY] 1 := by
  obtain ⟨c,hc,e⟩ := s.offset
  obtain ⟨l,r⟩ := hx.vanish_at hi silent hc
  exact ⟨fun g => l (g.trans (.of_ev_eq (e.mono fun e => by rw [e]))),
    fun g => r (g.trans (.of_ev_eq (e.mono fun e => by rw [e])))⟩

/-- The bank of lanes on any single axis already separates the
balanced scores in the residue test. -/
lemma detect {t : Hy Tag} (mt : Ev (t ∈ deck)) :
    coord i t x ≺[level YY] 1 := by
  rcases tag_cases t with e | ⟨c,u,d,e⟩
  · intro g
    refine silent (a, none) (.of_forall (mem_lanes_ordinary ..))
      (.of_forall rfl) (g.trans (.of_ev_eq ?_))
    exact filter_all _ => by rw [¡e, report, ite_eq_left rfl]; rfl
  have s : Slot i (i-c) := by
    filter_upwards [mt,e] with _ h e
    rw [e, token_mem i] at h
    exact h.1
  have v : coord i (some (c,u,d)) x ≺[level YY] 1 := by
    apply coord_detect hi (hx.vanish_at_slot hi silent s).2
    intro ne
    simpa only [leftCharge,add_sub_cancel_right] using
      (hx.vanish_at_slot hi silent (s.succ ne)).1
  exact fun g => v (g.trans (.of_ev_eq (e.mono fun e => by rw [e])))

end

end Balanced

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control
