module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CadenceSchedule
import OAI.Analysis.AsymptoticField.Thicken
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Piece
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Verification of the full-path depth clocks

Read the second itinerary additively: second winding; then the
neck; then first winding, subtracting the common boundary prices.
Thus despite using wider collars on the neck, it suffices to check
the neighboring values at its ends are held constant sufficiently
long by the windings.

We verify a bounded-ratio intermediate value property separately
for any of the three clocks, using discrete interpolation. The
pieces fit end-to-end. Local constancy implies a stronger version:
one actually visits any intermediate scale (up to that ratio) for
a while.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
namespace PressureFeedback.Cadence
open Analysis.AsymptoticField LaunchDepth WindingPlacement
variable [w : Params]

theorem le_buckle_mul {x : ℝ} (h : 1 ≤ x) : x ≤ buckle * x :=
  le_mul_of_one_le_left (zero_le_one.trans h) (Real.one_le_exp (w.S_pos _).le)

theorem Gearing.priceStep [Scale] [Separated w] {c : LaunchDepth.Track} {R W ε}
    (g : Gearing c R) (a : Timed c W ε) {i} (hi : i < c.m) :
    R i ≤ buckle * R (i+1) := by
  rw [g.step hi, mul_comm buckle]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt a.mesh).trans (by tfast))
    (zero_le_one.trans (g.one_le _))

end PressureFeedback.Cadence

namespace PressureFeedback.WindingPlacement.Reel.Timing

open Analysis.AsymptoticField Cadence Set
open BufferedCylinder (Day Hall)
open scoped FastCol

variable [w : Params]

theorem small : neckT < 1 := Real.exp_lt_one_iff.mpr <| neg_lt_zero.mpr <| w.S_pos _

variable [Scale] [BufferedCylinder.Day] [Act] [Encore] [BufferedCylinder.Hall] [Interlude]
variable (p : reel.Timing) {i j : ℕ} {t : 𝓡}
include p

theorem turn : reel.turn < reel.m := p.turn_lt.trans p.exit_lt

theorem enter : reel.enter < reel.m := p.enter_lt.trans p.turn

theorem pos : 0 < reel.m := p.enter_pos.trans p.enter

theorem cut_le (h : i ≤ j) (hj : j ≤ reel.m) :
    reel.cut i ≤ reel.cut j :=
  h.eq_or_lt.elim (fun e => (congrArg _ e).le) fun a => (p.cut_lt a hj).le

theorem cut_mem (hi : i ≤ reel.m) :
    reel.cut i ∈ Icc neck t1.launch :=
  ⟨p.first.symm.trans_le (p.cut_le (Nat.zero_le i) hi), (p.cut_le hi le_rfl).trans_eq p.last⟩

theorem band (hi : i < reel.m) :
    reel.band i ⊆ neckBand :=
  thicken_mono le_rfl (Icc_subset_Icc (p.cut_mem hi.le).1 (p.cut_mem hi).2)

theorem cover (a : t ∈ neckBand) : ∃ i, i < reel.m ∧ t ∈ reel.band i := by
  obtain ⟨s, ⟨h, k⟩, d⟩ := a
  obtain ⟨i, hi, b⟩ : ∃ i, i < reel.m ∧ s ∈ Icc (reel.cut i) (reel.cut (i+1)) := by
    rw [← p.first] at h
    rw [← p.last] at k
    suffices ∀ n, 0 < n → s ≤ reel.cut n →
        ∃ i, i < n ∧ s ∈ Icc (reel.cut i) (reel.cut (i+1)) from this _ p.pos k
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun u => ⟨0, Nat.zero_lt_one, h, u⟩
    | succ n _ ih =>
      intro u
      rcases le_total s (reel.cut n) with v | v
      · obtain ⟨i, hi, b⟩ := ih v
        exact ⟨i, Nat.lt_succ_of_lt hi, b⟩
      exact ⟨n, Nat.lt_succ_self _, v, u⟩
  exact ⟨i, hi, s, b, d⟩

/-! ## Knots (depths at cuts) -/

theorem depth_eq_base (h : i ∉ Ioo reel.enter reel.exit) :
    reel.depth i = reel.base i := by
  unfold Reel.base
  split
  next a =>
    rcases a.1.eq_or_lt with rfl | k
    · exact p.depth_enter
    rcases a.2.eq_or_lt with rfl | l
    · exact p.depth_exit
    exact (h ⟨k, l⟩).elim
  exact rfl

theorem depth_le_base : reel.depth i ≤ reel.base i := by
  unfold Reel.base
  split
  next a =>
    rcases le_total i reel.turn with h | h
    · exact (p.down p.enter_lt.le h a.1).trans_eq p.depth_enter
    exact (p.up ⟨h, a.2⟩ ⟨p.turn_lt.le, le_rfl⟩ a.2).trans_eq p.depth_exit
  exact le_rfl

theorem base_first : reel.base 0 = R₂ t2.m :=
  (p.depth_eq_base (fun h => Nat.not_lt_zero _ h.1)).symm.trans p.depth_first

theorem base_last : reel.base reel.m = R₁ 0 :=
  (p.depth_eq_base (fun h => p.exit_lt.asymm h.2)).symm.trans p.depth_last

theorem knot_first (b) : knot b 0 = R₂ t2.m := by
  cases b
  · exact p.depth_first
  exact p.base_first

theorem knot_last (b) : knot b reel.m = R₁ 0 := by
  cases b
  · exact p.depth_last
  exact p.base_last

theorem launch_le : R₁ 0 ≤ R₂ t2.m := by
  rw [← p.base_last, ← p.base_first]
  exact p.base (Nat.zero_le _) self_mem_Iic (Nat.zero_le _)

theorem base_bounds (hi : i ≤ reel.m) : reel.base i ∈ Icc (R₁ 0) (R₂ t2.m) := by
  rw [← p.base_last, ← p.base_first]
  exact ⟨p.base hi self_mem_Iic hi, p.base (Nat.zero_le _) hi (Nat.zero_le _)⟩

section
variable [HarmonicTransfer.FarApart] [GridOK]

theorem depth_lo (hi : i ≤ reel.m) : dipDepth ≤ reel.depth i := by
  rcases le_total i reel.turn with h | h
  · exact p.depth_turn.symm.trans_le (p.down h self_mem_Iic h)
  rcases le_total i reel.exit with k | k
  · exact p.depth_turn.symm.trans_le (p.up ⟨le_rfl, p.turn_lt.le⟩ ⟨h, k⟩ h)
  apply le_trans _ (p.tail ⟨k, hi⟩ ⟨k.trans hi, le_rfl⟩ hi)
  rw [p.depth_last, GridOK.top₁]
  tfast

theorem knot_bounds (b) (hi : i ≤ reel.m) :
    knot b i ∈ Icc 1 (R₂ t2.m) := by
  have l : 1 ≤ reel.depth i := le_trans (by tfast) (p.depth_lo hi)
  have r := (p.base_bounds hi).2
  cases b
  · exact ⟨l, p.depth_le_base.trans r⟩
  exact ⟨l.trans p.depth_le_base, r⟩

theorem knotStep (b) (hi : i < reel.m) :
    knot b i ≤ buckle * knot b (i+1) ∧ knot b (i+1) ≤ buckle * knot b i := by
  cases b
  · exact ⟨p.depth_prev hi, p.depth_next hi⟩
  exact ⟨p.base_prev hi, (p.base hi.le hi (Nat.le_succ i)).trans
    (le_buckle_mul (p.knot_bounds true hi.le).1)⟩

end

end PressureFeedback.WindingPlacement.Reel.Timing

namespace PressureFeedback.Cadence

/-! ## Stop (time index) -/

open Analysis.AsymptoticField WindingPlacement Set
open BufferedCylinder (Day Hall)
open scoped FastCol

variable [Scale] [Params] [Interlude]

private theorem stop_le_m (t) : stop t ≤ reel.m :=
  CutIndex.cap

variable {i : ℕ} {t u : 𝓡}

private theorem stop_mono : Monotone stop :=
  CutIndex.mono

private theorem stop_near (d : ‖t - u‖ < neckT) : stop t = stop u :=
  CutIndex.near d

variable [BufferedCylinder.Day] [Act] [Encore] [BufferedCylinder.Hall] (p : reel.Timing)
include p

private theorem stop_cut (hi : i ≤ reel.m) : stop (reel.cut i) = i := by
  refine le_antisymm (CutIndex.upper (subset_thicken (Real.exp_pos _) self_mem_Iic)) ?_
  refine CutIndex.lower hi fun j hj h => ?_
  have d := thicken_close_Iic h (p.cut_le hj.le hi)
  rw [p.cut_norm hj hi] at d
  exact d.asymm Reel.Timing.small

private theorem stop_band (hi : i < reel.m) (h : t ∈ reel.band i) :
    stop t = i ∨ stop t = i+1 := by
  obtain ⟨s, hs, d⟩ := h
  rw [stop_near d]
  have a := stop_mono hs.1
  have b := stop_mono hs.2
  rw [stop_cut p hi.le] at a
  rw [stop_cut p hi] at b
  exact a.eq_or_lt.elim (fun e => .inl e.symm) fun k => .inr (b.antisymm k)

private theorem stop_first : stop neck = 0 :=
  p.first ▸ stop_cut p (Nat.zero_le _)

private theorem stop_last : stop t1.launch = reel.m :=
  p.last ▸ stop_cut p le_rfl

private theorem low {k} (hk : k ≤ reel.m) (h : t ≤ reel.cut k) :
    stop t ≤ k :=
  (stop_mono h).trans_eq (stop_cut p hk)

private theorem high {k} (hk : k ≤ reel.m) (h : reel.cut k ≤ t) :
    k ≤ stop t :=
  (stop_cut p hk).symm.trans_le (stop_mono h)

private theorem span {k j} (hk : k ≤ reel.m) (hj : j ≤ reel.m)
    (h : t ∈ Icc (reel.cut k) (reel.cut j)) :
    t ∈ neckBand ∧ stop t ∈ Icc k j :=
  ⟨subset_thicken (Real.exp_pos _)
    ⟨(p.cut_mem hk).1.trans h.1, h.2.trans (p.cut_mem hj).2⟩,
    high p hk h.1, low p hj h.2⟩

private theorem away (h : t ∉ Ioo dipStart dipEnd) :
    d₂ false i t = d₂ true i t := by
  have e : knot false (stop t) = knot true (stop t) :=
    p.depth_eq_base fun b => h
      ⟨not_le.mp (fun k => b.1.not_ge (low p p.enter.le k)),
        not_le.mp (fun k => b.2.not_ge (high p p.exit_lt.le k))⟩
  rw [d₂, d₂, e]

end PressureFeedback.Cadence

end

namespace PressureFeedback.Cadence

open Analysis.AsymptoticField WindingPlacement Set LaunchDepth
open BufferedCylinder (Day Hall)
open scoped FastCol

section

variable [Scale] [w : Params] [HarmonicTransfer.FarApart]

section

variable [BufferedCylinder.Day] [Act] [Encore] [BufferedCylinder.Hall] [GridOK]

variable [Routes] {t : 𝓡} {i : ℕ}

/-- The last T2 site is already frozen under the wide neck fringe,
even though the T2 gates use smaller collars. -/
private theorem parked (hi : i ≤ t2.m) (h : t ∈ thicken neckT (Ici neck)) :
    (Track.site t2) i t = t2.m := by
  refine le_antisymm (Routes.routes₂.site_bounds hi t).2 (le_max_of_le_right ?_)
  rw [← GridOK.finish₂] at h
  refine CutIndex.lower le_rfl fun k hk a => ?_
  have d := thicken_gap_ray (thicken_radius_mono Sloop.wind_le a) h
    (GridOK.timed₂.laws.gate_lt hk le_rfl).le
  rw [GridOK.timed₂.laws.norm_gate hk le_rfl, GridOK.timed₂.speed] at d
  exact d.not_ge (by tfast)

private theorem at_start (h : t ∈ Sloop.half) : d₁ 0 t = R₁ 0 :=
  congrArg R₁ (Nat.eq_zero_of_le_zero (Routes.routes₁.site_to le_rfl
    (subset_thicken (Real.exp_pos _) (Sloop.half_before h).le)))

variable [Interlude] (p : reel.Timing)

private theorem lead (b) (hi : i ≤ t2.m) (h : t ∈ neckBand) :
    d₂ b i t = knot b (stop t) := by
  rw [d₂, parked hi (thicken_mono le_rfl Icc_subset_Ici_self h),
    at_start (thicken_mono le_rfl Icc_subset_Iic_self h),
    sub_self, sub_self, zero_add, add_zero]

include p

private theorem early (b i) (h : t ∈ (Track.early t2)) :
    d₂ b i t = R₂ (Track.site t2 i t) := by
  have e : stop t = 0 := by
    obtain ⟨s, hs, d⟩ := h
    rw [stop_near (d.trans_le Sloop.wind_le)]
    exact Nat.eq_zero_of_le_zero
      ((stop_mono (le_trans hs GridOK.finish₂.le)).trans_eq (stop_first p))
  rw [d₂, e, p.knot_first, at_start (Sloop.early_through h), sub_add_cancel, sub_self, add_zero]

private theorem late (b) (hi : i ≤ t2.m) (h : t ∈ (Track.path t1) 0) :
    d₂ b i t = d₁ 0 t := by
  obtain ⟨s, hs, d⟩ := h
  have l : t1.launch ≤ s := GridOK.timed₁.laws.start_zero.symm.trans_le hs
  have e : stop t = reel.m := by
    rw [stop_near (d.trans_le Sloop.wind_le)]
    exact le_antisymm (stop_le_m _) ((stop_last p).symm.trans_le (stop_mono l))
  rw [d₂, e, p.knot_last,
    parked hi ⟨s, Sloop.neck_lt_launch.le.trans l, d.trans_le Sloop.wind_le⟩,
    sub_self, zero_add, add_sub_cancel]

omit p [HarmonicTransfer.FarApart] [Routes] [Interlude] in
private theorem after (h : t1.launch ≤ t) : t ∈ (Track.path t1) 0 :=
  subset_thicken (Real.exp_pos _) (GridOK.timed₁.laws.start_zero.trans_le h)

private theorem cut (b) (hi : i ≤ t2.m) {k} (hk : k ≤ reel.m) (d : ‖t - reel.cut k‖ < neckT) :
    d₂ b i t = knot b k := by
  rw [lead b hi ⟨_, p.cut_mem hk, d⟩, stop_near d, stop_cut p hk]

variable [Depth₁]

private theorem line (b) : GaugeLine t2 R₂ (d₂ b) := by
  refine gaugeLine Routes.routes₂ gear₂ ?_ (fun {_ _} _ => early p b _) ?_
  · intro i s t _ d
    rw [d₂, d₂, Routes.routes₂.site_local i d, stop_near (d.trans_le Sloop.wind_le),
      Depth₁.line.nearby (Nat.zero_le _) d]
  intro i t hi h
  rcases le_total t1.launch t with k | k
  · rw [late p b hi (after k), late p b (Nat.zero_le _) (after k)]
    exact ⟨⟨Depth₁.line.one_le (Nat.zero_le _) t,
      (Depth₁.line.ceiling (Nat.zero_le _) t).trans p.launch_le⟩, rfl⟩
  have w : t ∈ thicken neckT (Ici neck) := by
    rw [← GridOK.finish₂]
    exact thicken_mono Sloop.wind_le Subset.rfl h
  rw [d₂, d₂, parked hi w, parked (Nat.zero_le _) w,
    at_start (subset_thicken (Real.exp_pos _) k), sub_self, zero_add, sub_self, add_zero]
  exact ⟨p.knot_bounds b (stop_le_m t), rfl⟩

omit p [HarmonicTransfer.FarApart] in
private theorem anti_pair {b i} {s t} (h : s ≤ t)
    (k : knot b (stop t) ≤ knot b (stop s)) :
    d₂ b i t ≤ d₂ b i s :=
  add_le_add
    (add_le_add (sub_le_sub (gear₂.anti (Routes.routes₂.site_mono i h)) le_rfl) k)
    (sub_le_sub (Depth₁.anti 0 h) le_rfl)

omit [Depth₁] in
private theorem up (hi : i ≤ t2.m) :
    MonotoneOn (d₂ false i) (Icc dipTurn dipEnd) := by
  intro s hs t ht h
  obtain ⟨a, x⟩ := span p p.turn.le p.exit_lt.le hs
  obtain ⟨b, y⟩ := span p p.turn.le p.exit_lt.le ht
  rw [lead _ hi a, lead _ hi b]
  exact p.up x y (stop_mono h)

end

/-! ## Visiting all intermediate scales

`Chain f x y`: a one-interval test in a time domain. Coarse analogue
of crossing all intermediate values; we only demand one-sided
relative precision. Transitive even with reversals in the price.
-/

section

variable {X : Type} [LinearOrder X] {x y z : X} {f g : X → ℝ}

private def Chain (f : X → ℝ) (x y : X) : Prop :=
  ∀ d ∈ uIcc (f x) (f y), ∃ t ∈ Icc x y, f t ∈ Icc d (buckle*d)

omit [Scale] [HarmonicTransfer.FarApart]

private theorem Chain.trans (a : Chain f x y) (b : Chain f y z)
    (h : x ≤ y) (k : y ≤ z) : Chain f x z := by
  intro d hd
  rcases uIcc_subset_uIcc_union_uIcc (b := f y) hd with e | e
  · obtain ⟨t, ht, ht'⟩ := a d e
    exact ⟨t, ⟨ht.1, ht.2.trans k⟩, ht'⟩
  obtain ⟨t, ht, ht'⟩ := b d e
  exact ⟨t, ⟨h.trans ht.1, ht.2⟩, ht'⟩

private theorem Chain.congr (a : Chain f x y) (h : x ≤ y)
    (eqn : EqOn g f (Icc x y)) : Chain g x y := by
  intro d hd
  rw [eqn (left_mem_Icc.mpr h), eqn (right_mem_Icc.mpr h)] at hd
  obtain ⟨t, ht, ht'⟩ := a d hd
  exact ⟨t, ht, eqn ht ▸ ht'⟩

private theorem one_step (h : x ≤ y) (a : f x ≤ buckle * f y) (b : f y ≤ buckle * f x) :
    Chain f x y := by
  intro d hd
  rcases mem_uIcc.mp hd with k | k
  · exact ⟨y, right_mem_Icc.mpr h, k.2,
      b.trans (mul_le_mul_of_nonneg_left k.1 (Real.exp_pos _).le)⟩
  exact ⟨x, left_mem_Icc.mpr h, k.2,
    a.trans (mul_le_mul_of_nonneg_left k.1 (Real.exp_pos _).le)⟩

private theorem discrete {r : ℕ → ℝ} {s : X → ℕ} (sm : Monotone s)
    (h : x ≤ y) (hx : 1 ≤ r (s x))
    (step : ∀ i, i < s y → r i ≤ buckle * r (i+1) ∧ r (i+1) ≤ buckle * r i)
    (hits : ∀ i ∈ Icc (s x) (s y), ∃ t, s t = i) :
    Chain (fun t => r (s t)) x y := by
  have n (k) (a : s x ≤ k) (b : k ≤ s y) : Chain r (s x) k := by
    induction k, a using Nat.le_induction with
    | base =>
      have l := le_buckle_mul hx
      exact one_step le_rfl l l
    | succ k a ih =>
      exact (ih (Nat.le_of_succ_le b)).trans
        (one_step (Nat.le_succ k) (step k b).1 (step k b).2) a (Nat.le_succ _)
  intro d hd
  obtain ⟨k, hk, v⟩ := n _ (sm h) le_rfl d hd
  rcases hk.1.eq_or_lt with rfl | a
  · exact ⟨x, left_mem_Icc.mpr h, v⟩
  rcases hk.2.eq_or_lt with rfl | b
  · exact ⟨y, right_mem_Icc.mpr h, v⟩
  obtain ⟨t, rfl⟩ := hits k hk
  exact ⟨t, ⟨(sm.reflect_lt a).le, (sm.reflect_lt b).le⟩, v⟩

end

private theorem winding {c : LaunchDepth.Track} {W ε R} (r : (Track.Routing c) W ε)
    (a : Timed c W ε) (g : Gearing c R) {i} (hi : i ≤ c.m) {x y} (h : x ≤ y) :
    Chain (fun t => R (Track.site c i t)) x y := by
  refine discrete (r.site_mono i) h (g.one_le _) ?_ ?_
  · intro k hk
    exact ⟨g.priceStep a (hk.trans_le (r.site_bounds hi y).2),
      (g.anti (Nat.le_succ k)).trans (le_buckle_mul (g.one_le k))⟩
  · intro k hk
    have l := (r.site_bounds hi x).1.trans hk.1
    have u := hk.2.trans (r.site_bounds hi y).2
    exact ⟨c.gate k, le_antisymm
      (r.site_to l (subset_thicken (Real.exp_pos _) self_mem_Iic))
      (r.site_from _ u (subset_thicken (Real.exp_pos _) self_mem_Ici))⟩

private theorem neckChain [BufferedCylinder.Day] [Act]
    [Encore] [BufferedCylinder.Hall] [GridOK] [Interlude]
    (p : reel.Timing) (b) {x y} (h : x ≤ y) :
    Chain (fun t => knot b (stop t)) x y := by
  refine discrete stop_mono h (p.knot_bounds _ (stop_le_m _)).1 ?_
    (fun k hk => ⟨_, stop_cut p (hk.2.trans (stop_le_m y))⟩)
  intro k hk
  exact p.knotStep b (hk.trans_le (stop_le_m y))

omit [HarmonicTransfer.FarApart] in
private theorem split {f : 𝓡 → ℝ} (z : 𝓡) {x y : 𝓡} (h : x ≤ y)
    (left : ∀ b, x ≤ b → b ≤ y → b ≤ z → Chain f x b)
    (right : ∀ a, x ≤ a → a ≤ y → z ≤ a → Chain f a y) :
    Chain f x y := by
  rcases le_total z x with k | k
  · exact right x le_rfl h k
  rcases le_total y z with l | l
  · exact left y h le_rfl l
  exact (left z k l le_rfl).trans (right z k l le_rfl) k l

private theorem visits {d : 𝓡 → ℝ} (chain : ∀ {x y}, x ≤ y → Chain d x y)
    (near : ∀ {x y}, ‖x-y‖ < collar → d x = d y) : DepthVisits d := by
  let l := cpowN (-w.S 209)
  have lp : 0 < l := cpowN_pos _
  have n : ‖l‖ = Real.exp (-w.S 209) := norm_cpowN _
  have small : ‖l‖ < collar := by rw [n]; tfast
  intro x y h r hr
  wlog k : x ≤ y generalizing x y
  · rw [uIcc_comm] at hr ⊢
    exact this h.symm hr (le_of_not_ge k)
  rw [uIcc_of_le k]
  obtain ⟨t, ht, v⟩ := chain k r hr
  rcases lt_or_ge ‖t-x‖ collar with a | a
  · have b : collar ≤ ‖y-t‖ := not_lt.mp fun b => h ((near b).trans (near a)).symm
    have fits : t+l ≤ y := by
      refine le_of_not_gt fun u => small.not_ge (b.trans ?_)
      exact norm_mono (sub_nonneg.mpr ht.2) (sub_le_iff_le_add'.mpr u.le)
    refine ⟨t, t+l, le_add_of_nonneg_right lp.le, Icc_subset_Icc ht.1 fits,
      by rw [add_sub_cancel_left, n], fun s hs => ?_⟩
    rw [near ((norm_mono (sub_nonneg.mpr hs.1) (sub_le_iff_le_add'.mpr hs.2)).trans_lt small)]
    exact v
  have fits : x ≤ t-l := by
    refine le_of_not_gt fun u => small.not_ge (a.trans ?_)
    exact norm_mono (sub_nonneg.mpr ht.1) (sub_le_comm.mp u.le)
  refine ⟨t-l, t, sub_le_self _ lp.le, Icc_subset_Icc fits ht.2,
    by rw [sub_sub_cancel, n], fun s hs => ?_⟩
  rw [← near ((norm_mono (sub_nonneg.mpr hs.2) (sub_le_comm.mp hs.1)).trans_lt small)]
  exact v

variable [BufferedCylinder.Day] [Act] [Encore] [BufferedCylinder.Hall] [GridOK] [Routes] [Depth₁]
variable [Interlude] (p : reel.Timing)
include p

private theorem chain (b) {i} (hi : i ≤ t2.m) {x y} (h : x ≤ y) :
    Chain (d₂ b i) x y := by
  apply split neck h
  · intro z a _ k
    refine (winding Routes.routes₂ GridOK.timed₂ gear₂ hi a).congr a ?_
    exact fun _ s => early p b i (subset_thicken (Real.exp_pos _)
      ((s.2.trans k).trans_eq GridOK.finish₂.symm))
  intro z _ a k
  apply split t1.launch a
  · intro v f _ g
    exact (neckChain p b f).congr f fun _ s =>
      lead b hi (subset_thicken (Real.exp_pos _) ⟨k.trans s.1, s.2.trans g⟩)
  intro v _ f g
  exact (winding Routes.routes₁ GridOK.timed₁ Depth₁.gear (Nat.zero_le _) f).congr f
    fun _ s => late p b hi (after (g.trans s.1))

private theorem reach {i} (hi : i ≤ t2.m) {d} (hd : d ∈ Icc 1 (R₂ i)) :
    ∃ t, d₂ true i t ∈ Icc d (buckle*d) := by
  have a := GridOK.timed₁.laws.launch_lt (i := t1.m) le_rfl
  have b : t2.gate i ≤ neck :=
    (Track.Laws.gate_le GridOK.timed₂.laws hi le_rfl).trans_eq GridOK.finish₂
  have c : d ∈ uIcc (d₂ true i (t2.gate i)) (d₂ true i (t1.gate t1.m)) := by
    rw [(line p true).gate Routes.routes₂ le_rfl hi collar_self, late p true hi (after a.le),
      Depth₁.line.gate Routes.routes₁ (Nat.zero_le _) le_rfl collar_self, Depth₁.endR]
    exact mem_uIcc.mpr (.inr hd)
  obtain ⟨t, _, v⟩ := chain p true hi (b.trans (Sloop.neck_lt_launch.trans a).le) _ c
  exact ⟨t, v⟩

private theorem depth : Depth₂ where
  gear := gear₂
  endR := R₂_end
  line := line p
  anti _ _ _ h := anti_pair h
    (p.base (stop_le_m _) (stop_le_m _) (stop_mono h))
  down _ _ hs _ ht h := anti_pair h
    (p.down (low p p.turn.le hs) (low p p.turn.le ht) (stop_mono h))
  up := up p
  tail _ _ hs _ ht h := anti_pair h
    (p.tail ⟨high p p.exit_lt.le hs, stop_le_m _⟩
      ⟨high p p.exit_lt.le ht, stop_le_m _⟩ (stop_mono h))
  base_dist _ _ := add_le_add (add_le_add le_rfl p.depth_le_base) le_rfl
  away _ _ := away p
  dock hi _ h := by
    obtain ⟨a, b⟩ := span p p.enter.le p.exit_lt.le h
    rw [lead _ hi a]
    exact ite_eq_left b
  dip hi := by
    rw [dipTurn, cut p _ hi p.turn.le (by rw [sub_self, norm_zero]; exact Real.exp_pos _)]
    exact p.depth_turn
  late b _ _ := late p b
  lead b _ _ := lead b
  cut b _ _ _ hi := cut p b hi
  band b _ _ _ hi hk h := by
    rw [lead _ hi (p.band hk h)]
    exact (stop_band p hk h).imp (congrArg (knot b)) (congrArg (knot b))
  reach hi _ hd := reach p hi hd
  visits₁ hi := visits (winding Routes.routes₁ GridOK.timed₁ Depth₁.gear hi) (Depth₁.line.nearby hi)
  visits₂ b _ hi := visits (chain p b hi) ((line p b).nearby hi)

end

public theorem depthSecond :
    WStep (Depth₁ HarmonicTransfer.FarApart GridOK Routes Recorded) (: Depth₂) := by
  filter_upwards
  intros
  exact depth Recorded.timing

end PressureFeedback.Cadence

end OAI.MathematicalPhysics.NavierStokes
