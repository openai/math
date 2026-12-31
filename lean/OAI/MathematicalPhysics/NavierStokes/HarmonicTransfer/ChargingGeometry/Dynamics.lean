module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Gauges

/-!
# Geodesic dynamics (Paper II A4.2, A4.10)

Active speeds first (sharp estimates), then the passive stability result.

## Non-folding at the selected speeds

We send geodesics backwards from time 1 (quiet), with safe
velocity V.

* They run at high speed (or during pauses) to a scheduled
  switch, then are low-speed. Their velocity P follows a
  profile given below. This uses the length-corrected momentum,
  then local freezing of the metric ratio.
* For the angular Jacobi field, its arclength X stays positive
  and grows in inverse proportion to P. Indeed in the
  high speed gauge then the low speed gauge, its second,
  velocity-like component stays tiny and the first component
  grows according to the expansion factor; we switch during
  a pause when the two slopes match.

These results are expressed here for paths; next they will be
reformulated for the geodesic charts.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.ChargingGeometry
open Analysis.AsymptoticField MovingLoop Set

section
open Timed

private lemma one_le_diskCost : 1 ≤ diskCost := by unfold diskCost; trop

variable [Scale]

/-- Closed time window for geodesic estimates. -/
abbrev span : Set 𝓡 := Icc start 1

variable {s t V W : 𝓡}

private lemma pos_tiny {a b : 𝓡} (h : a - b ≺ₚ b) (hb : 0 < b) : 0 < a :=
  (sub_lt_self_iff b).mp (by rw [← neg_sub]; ctrop [h, hb])

private lemma rev_tiny {a b : 𝓡} (h : a - b ≺ₚ b) : b ≼ₚ a := by ctrop [h]

lemma calm_mem : calm ∈ span :=
  ⟨(start_lt.trans (entry_lt_join.trans join_lt_calm)).le, calm_lt_one.le⟩

lemma span_end : 1 ∈ span :=
  ⟨calm_mem.1.trans calm_mem.2, le_rfl⟩

private lemma join_le_one : join ≤ 1 := (join_lt_calm.trans calm_lt_one).le

lemma span_sub (hs : s ∈ span) (ht : t ∈ span) : uIcc s t ⊆ span :=
  ordConnected_Icc.uIcc_subset hs ht

variable [MovingLoop] [Selected] [Timed]

abbrev sw := schedule.switch

namespace Grid.Safe

lemma sw_mem (v : grid.Safe V) : sw V ∈ span :=
  ⟨(schedule.switch_mem v).1, (schedule.switch_mem v).2.trans join_le_one⟩

lemma sw_join (v : grid.Safe V) : sw V ≤ join :=
  (schedule.switch_mem v).2

lemma sw_mid (v : grid.Safe V) : ‖V / len (sw V)‖ = 1 := by
  ctrop (mode := fine) [schedule.switch_mid v, len_le (sw V), len_ge (sw V)]

lemma sw_tiny (v : grid.Safe V) : h (sw V) * (V / len (sw V)) ≺ₚ 1 := by
  ctrop [schedule.switch_slow v, len_ge (sw V), len_one (sw V), len_le (sw V)]

lemma fast_norm (v : grid.Safe V) (ht : sw V ≤ t) : 1 ≤ ‖V / len t‖ := by
  ctrop (mode := fine) [v.sw_mid, len_anti ht, len_one t]

/-- After the switch (in forward time) the model speed is high.
On the neck side we can use the same duration as on the disk,
as there the speed wins by a power. -/
lemma high (v : grid.Safe V) (ht : t ∈ span) (k : sw V ≤ t) :
    High t (diskH t) (V / len t) where
  norm_ge := v.fast_norm k
  long := by ctrop [h_le_diskH (diskH_lower ht.1), h_pos t]
  fast := by
    rcases le_total t join with r | r
    · rcases schedule.faster v k r with f | p
      · left
        ctrop [f, v.pos, len_anti k, len_le (sw V), len_one t, h_disk ⟨ht.1, r⟩]
      · exact Or.inr (paused_of p)
    · left
      ctrop (mode := fine) [v.norm_lower, norm_diskH ht, norm_h t, len_unit r]

lemma sep (v : grid.Safe V) (w : grid.Safe W) (h : sw W < sw V) :
    V / len (sw V) ≺ₚ W / len (sw W) := by
  ctrop [schedule.switch_sep v w h, len_le (sw W), len_ge (sw V), w.pos, len_one (sw W)]

end Grid.Safe

/-! ## The speed profile -/

/-- Time down to which global length governs the profile;
going earlier from there, it's local metric. -/
@[expose] def edge (V t : 𝓡) := max t (sw V)

abbrev scaled (V t x : 𝓡) :=
  g (edge V t, x) * (V / len (edge V t))

/-- Rule for P at an Eulerian point (up to polylogarithmic factors):
P times metric is comparable to `scaled`. -/
structure Profile (V t x w : 𝓡) : Prop where
  safe : grid.Safe V
  pos : 0 < w
  scale : g (t, x) * w ≼ₚ scaled V t x ∧ scaled V t x ≼ₚ g (t, x) * w

namespace Profile
variable {x y z : 𝓡}

/-- Separation of speed scales persists even across the switches. -/
lemma order (p : Profile V t x y) (q : Profile W t x z) (hw : V ≺ₚ W) :
    y ≺ₚ z := by
  suffices k : scaled V t x ≺ₚ scaled W t x by
    ctrop [k, p.scale.1, q.scale.2]
  have hs : sw W ≤ sw V := by
    by_contra! h
    ctrop (mode := polylog) [q.safe.sep p.safe h, hw, len_anti h.le, len_one (sw W)]
  have he : edge W t ≤ edge V t := max_le_max le_rfl hs
  rcases he.eq_or_lt with e | e
  · unfold scaled; rw [e]
    ctrop [hw, g_pos (edge V t, x), len_one (edge V t)]
  -- If switches differ and the smaller speed has passed its
  -- switch, compare lengths at the two switches. The local
  -- factor can only pay in favor of the higher speed.
  have lo : sw W ≤ edge W t := le_max_right ..
  have k := (lt_max_iff.mp e).resolve_left (not_lt.mpr (le_max_left t (sw W)))
  have m : edge V t = sw V := max_eq_right ((le_max_left ..).trans k.le)
  unfold scaled
  rw [m]
  ctrop [p.safe.sep q.safe (lo.trans_lt k), len_anti lo, len_one (edge W t),
    g_expand k.le p.safe.sw_join x, g_pos (edge W t, x)]

lemma lower (p : Profile V t x y) : 1 ≤ ‖y‖ * ‖g (t, x)‖ := by
  ctrop (mode := fine) [p.scale.2, one_le_g (edge V t, x),
    p.safe.fast_norm (show sw V ≤ edge V t from le_max_right ..)]

lemma diluted (p : Profile V t x y) (ht : t ≤ join) :
    ‖g (t, x)‖ * (‖y‖ / ‖V‖) ≤ diskCost := by
  have h : edge V t ≤ join := max_le ht p.safe.sw_join
  ctrop (mode := fine) [p.scale.1, g_bound h x, one_le_diskCost]

lemma size (p : Profile V t x y) :
    max 1 ‖y‖ = max 1 (‖V‖ / ‖len t‖) := by
  have h := p.scale
  unfold scaled edge at h
  rcases le_total (sw V) t with k | k
  · rw [max_eq_left k] at h
    ctrop (mode := fine) [h, g_pos (t, x)]
  · rw [max_eq_right k] at h
    ctrop (mode := fine) [h.1, p.safe.sw_mid, len_anti k, g_expand k p.safe.sw_join x, g_pos (t, x)]

end Profile

/-! ## The active geodesic -/

structure Active (V : 𝓡) (x P : 𝓡 → 𝓡) : Prop where
  safe : grid.Safe V
  path : Path span x P
  initial : P 1 = V

variable {x P X Y : 𝓡 → 𝓡}

namespace Active

private lemma fast (a : Active V x P) (ht : t ∈ span) (k : sw V ≤ t) :
    0 < P t ∧ P t ≼ₚ V / len t ∧ V / len t ≼ₚ P t := by
  have u := len_unit join_le_one
  have sub := span_sub span_end ht
  have h : len t * P t - len 1 * P 1 ≺ₚ V := by
    apply (a.path.near.mono sub).action (diskH_duration sub) _ (by ctrop [a.initial, u])
    intro r hr
    apply a.safe.high (sub hr)
    rw [uIcc_of_ge ht.2] at hr
    exact k.trans hr.1
  rw [a.initial] at h
  refine ⟨pos_of_mul_pos_right
    (pos_tiny (by ctrop [h, u]) (mul_pos (len_pos 1) a.safe.pos)) (len_pos t).le, ?_, ?_⟩
  all_goals ctrop [h, u, len_pos t]

private lemma low (a : Active V x P) (ht : t ∈ span) (k : t ≤ sw V) :
    Low (sw V) t x P := by
  have hs := a.safe.sw_mem
  apply (a.path.near.mono (span_sub hs ht)).low (.inl ⟨ht.1, k, a.safe.sw_join⟩)
  ctrop [(a.fast hs le_rfl).2.1, a.safe.sw_tiny]

lemma seen (a : Active V x P) (ht : t ∈ span) : Profile V t (x t) (P t) := by
  rcases le_total (sw V) t with k | k
  · obtain ⟨pos, f⟩ := a.fast ht k
    refine ⟨a.safe, pos, ?_⟩
    rw [scaled, edge, max_eq_left k]
    constructor <;> ctrop [f]
  · have l := a.low ht k
    have hs := a.safe.sw_mem
    obtain ⟨pos, f⟩ := a.fast hs le_rfl
    have b := l.carried (a.path.mono (span_sub hs ht)) pos.ne'
    refine ⟨a.safe, pos_of_mul_pos_right (pos_tiny b (mul_pos (g_pos _) pos)) (g_pos _).le, ?_⟩
    rw [scaled, edge, max_eq_right k]
    constructor <;> ctrop [f, b, l.freeze]

/-- Along an active path, velocity cannot increase (in sharp
norm), running the motion backwards as usual. -/
lemma norm_le (a : Active V x P) (ht : t ∈ span) (hs : s ∈ span) (k : t ≤ s) :
    ‖P t‖ ≤ ‖P s‖ := by
  rcases le_total (sw V) s with h | h
  · ctrop (mode := fine) [(a.seen ht).size, len_anti k, (a.fast hs h).2.2,
      a.safe.fast_norm h, len_pos s]
  · have l := (a.low ht (k.trans h)).tail (mem_uIcc.mpr (.inr ⟨k, h⟩))
    have b := l.carried (a.path.mono (span_sub hs ht)) (a.seen hs).pos.ne'
    ctrop (mode := fine) [b, l.forward.growing t right_mem_uIcc s left_mem_uIcc]

/-! ## Angular field -/

private lemma forward (a : Active V x P) (ht : t ∈ span) (k : sw V ≤ t) :
    Forward 1 t diskH x (slope x P) len where
  toGauge := by
    have sub := span_sub span_end ht
    apply (a.path.near.mono sub).high_gauge (diskH_duration sub)
    intro u hu
    have hu' := sub hu
    rw [uIcc_of_ge ht.2] at hu
    have h := k.trans hu.1
    exact (a.safe.high hu' h).mono (a.fast hu' h).2.2
  shrinks := diskH_shrinks ht.1 ht.2
  growing v hv _ hu := by
    rw [uIcc_of_ge ht.2] at hv
    rw [uIcc_of_ge hv.2] at hu
    exact len_anti hu.1

/-- Nonfolding and sharp expansion of the angular field. -/
lemma angular (a : Active V x P) (v : NearVariation span x X Y)
    (x0 : 0 < X 1) (y0 : Y 1 = 0) (ht : t ∈ span) :
    0 < X t ∧ ‖Y t‖ ≤ ‖X t‖ ∧ ‖X t‖ * ‖P t‖ = ‖X 1‖ * ‖V‖ := by
  have high (s) (hs : s ∈ span) (k : sw V ≤ s) :
      diskH s * (Y s - slope x P s * X s) ≺ₚ X s ∧
      0 < X s ∧ ‖Y s‖ ≤ ‖X s‖ ∧ ‖X s‖ * ‖P s‖ = ‖X 1‖ * ‖V‖ := by
    obtain ⟨d, e, n⟩ := (a.forward hs k).sharp (v.mono (span_sub span_end hs))
      (by rw [y0, (paused_calm calm_lt_one.le).zero_slope]; ctrop [x0])
    refine ⟨e, (div_pos_iff_of_pos_right (len_pos s)).mp
      (pos_tiny d (div_pos x0 (len_pos 1))), n, ?_⟩
    ctrop (mode := fine) [d, rev_tiny d, (a.fast hs k).2, len_unit join_le_one]
  rcases le_total (sw V) t with k | k
  · exact (high t ht k).2
  have hs := a.safe.sw_mem
  obtain ⟨e, xs, _, n⟩ := high _ hs le_rfl
  -- Propagate sharp expansion through the low speed stretch:
  -- pause allows passing the smallness directly to the next gauge.
  have ps := paused_switch a.safe
  rw [ps.zero_slope] at e
  have l := a.low ht k
  have b := l.carried (a.path.mono (span_sub hs ht)) (a.seen hs).pos.ne'
  obtain ⟨d, _, ny⟩ := l.forward.sharp (v.mono (span_sub hs ht))
    (by rw [h_disk ⟨hs.1, a.safe.sw_join⟩, strain, ps.zero]; exact e)
  refine ⟨(div_pos_iff_of_pos_right (g_pos _)).mp (pos_tiny d (div_pos xs (g_pos _))), ny, ?_⟩
  ctrop (mode := fine) [d, rev_tiny d, b, rev_tiny b, n]

end Active
end

/-!
# Stability for all speeds

We prove the Jacobi estimate of `Stability` for approximate
geodesics and approximate variations. This uses the two gauges,
and a short transition argument for paths between their regimes.

Going outward on either side from the join:

* Use the high-speed estimate as long as speed (in local units)
  stays at least exp(jump/16).
* Upon hitting this threshold we must be in the low-speed
  regime by the end of the next substantial quiet lag (if any),
  by the action estimate.
* In between we have a short transition of only O(jump)
  in log-duration, allowing Gronwall-type estimates.
-/

section

variable [Scale]

private abbrev boost : 𝓡 := crpow clogN 0.9

variable {s t : 𝓡} {X Y x : 𝓡 → 𝓡}

/-! ## Threshold -/

private def threshold : 𝓡 := cexp (jump / 16)

private lemma tp : 0 < threshold := exp_pos_of_arch (by unfold jump; ctrop)

private lemma tl : clog threshold = jump / 16 := log_exp_of_arch (by unfold jump; ctrop)

private lemma tall : 1 ≺ₚ threshold :=
  poly_gap zero_lt_one tp (by rw [tl, clog_one, sub_zero])

private lemma shrink {a b : 𝓡} (lag : clog (h a) - clog (h b) = jump / 4) :
    h b * threshold ≺ₚ h a := by
  apply poly_gap (mul_pos (h_pos _) tp) (h_pos _)
  rw [clog_mul (h_pos _).ne' tp.ne', tl]
  rw [← sub_sub, lag]
  linear_combination jump_pos / 8

variable [MovingLoop] [Selected] [Timed]
variable {P : 𝓡 → 𝓡} {G : ℝ}

/-! ## Short transitions -/

private def energy (ε : 𝓡) (X Y : 𝓡 → 𝓡) (u : 𝓡) :=
  ε ^ 2 + (boost * X u) ^ 2 + (h u * Y u) ^ 2

private lemma energy_deriv {I} (d : Duration I h) (v : NearVariation I x X Y)
    {ε : 𝓡} (he : ε ≠ 0) {u} (hu : u ∈ I) :
    ∃ e, HasDerivWithinAt (energy ε X Y) e I u ∧
      h u * e ≼ₐ boost * energy ε X Y u := by
  obtain ⟨_, dc, hc⟩ := d.deriv u hu
  obtain ⟨a, b, dx, dy, err⟩ := v.rate u hu he
  refine ⟨_, (((dx.const_mul boost).pow 2).const_add _).add ((dc.mul dy).pow 2), ?_⟩
  have small : max |h u * (a - Y u)| |h u ^ 2 * (b - jacobi (u, x u) * X u)| ≼ₐ
      max |ε| (max |boost * X u| |h u * Y u|) := by
    ctrop (mode := fine) [d.unit u hu, err]
  unfold energy
  norm_num
  ctrop [small, Timed.b_bound (u, x u), hc]

/-- On a short transition, the log of an anisotropically scaled
energy changes by o(clogN), so the sharp norm is preserved. -/
private lemma short_out (v : NearVariation (uIcc s t) x X Y) (o : Outward s t)
    (k : clog (h s) - clog (h t) ≤ 2 * jump) : Stable X Y s t 1 := by
  have d := o.duration
  have short : clog (h t) - clog (h s) ≼ₐ jump := by
    rw [← neg_sub (clog (h s))]
    ctrop [k, sub_nonneg.mpr (clog_le_clog (h_pos _) o.decrease)]
  suffices ‖(X s, Y s)‖ = ‖(X t, Y t)‖ by exact ⟨by rw [one_mul, this], by rw [one_mul, this]⟩
  -- Regularize the log by tossing in a constant ε² on an
  -- irrelevant scale relative to the larger endpoint.
  by_contra bad
  have hn : 0 < max ‖(X s, Y s)‖ ‖(X t, Y t)‖ := by
    rcases lt_or_gt_of_ne bad with k | k <;> trop [k]
  obtain ⟨ε, he, ne⟩ := NormedField.exists_norm_lt 𝓡 hn
  have nz := norm_pos_iff.mp he
  have pos (u) : 0 < energy ε X Y u := by unfold energy; ctrop [nz]
  have en : NearlyInternalOn (energy ε X Y) (uIcc s t) :=
    ((NearlyInternalOn.const _).add (((NearlyInternalOn.const boost).mul v.X_ni).pow 2)).add
      ((d.ni.mul v.Y_ni).pow 2)
  have eq : ‖energy ε X Y s‖ = ‖energy ε X Y t‖ := by
    apply (norm_eq_iff_clog (pos s) (pos t)).mpr
    obtain ⟨_, _, _, a, b⟩ := d.mean (en.clog (fun u _ => (pos u).ne')) Subset.rfl
      (P := fun u y => h u * y ≼ₐ boost) (fun u hu => by
        obtain ⟨_, de, b⟩ := energy_deriv d v nz hu
        exact ⟨_, (hasDerivAt_clog (pos u).ne').comp_hasDerivWithinAt u de, by ctrop [b]⟩)
    unfold jump at short
    ctrop [short, a, b]
  have en_norm (u) : ‖energy ε X Y u‖ = max ‖ε‖ ‖(X u, Y u)‖ ^ 2 := by
    have e : energy ε X Y u = ε ^ 2 + (boost * X u) ^ 2 + (h u * Y u) ^ 2 := rfl
    ctrop (mode := fine) [norm_h u, e]
  exact bad (by trop [eq, ne, en_norm s, en_norm t])

/-! ## High / low split -/

private lemma high_out (p : NearPath (uIcc s t) x P) (v : NearVariation (uIcc s t) x X Y)
    (o : Outward s t) (g : Ceiling G) (k : ∀ u ∈ uIcc s t, threshold ≤ |h u * P u|) :
    Stable X Y s t G := by
  have f : Forward s t h x (slope x P) len :=
    ⟨p.high_gauge o.duration (fun u hu => High.of_fast (by ctrop [tall, tp, k u hu])),
      o.shrinks, o.grow_len⟩
  exact f.stable v (by trop [g.len_le t, one_le_len s])

private lemma low_out (p : NearPath (uIcc s t) x P) (v : NearVariation (uIcc s t) x X Y)
    (o : Outward s t) (g : Ceiling G) (k : h s * P s ≺ₚ 1) :
    Stable X Y s t G :=
  (p.low o k).forward.stable v (by trop [g (t, x t), one_le_g (s, x s)])

/-- At the end of a long pause, the action scale `len t / h t`
there is high throughout: back before the pause the duration
is so much larger that this is true even upon division by threshold.
Thus if we started below threshold, we end in the low regime. -/
private lemma fall (p : NearPath (uIcc s t) x P) (o : Outward s t)
    (k : |h s * P s| ≤ threshold) {a} (ha : a ∈ uIcc s t)
    (lag : clog (h a) - clog (h t) = jump / 4)
    (pause : ∀ u ∈ uIcc a t, Paused u) : h t * P t ≺ₚ 1 := by
  have small : len s * P s ≺ₚ len t / h t := by
    ctrop [k, shrink lag, (o.first ha).decrease, h_pos a, h_pos t, o.len, len_one t]
  have d : len t * P t - len s * P s ≺ₚ len t / h t := by
    apply p.action o.duration _ (by ctrop [small])
    intro u hu
    have l := (o.tail hu).len
    rcases uIcc_subset_uIcc_union_uIcc (b := a) hu with r | r
    · apply High.of_fast
      ctrop [tall, shrink lag, ((o.first ha).tail r).decrease,
        h_pos a, l, len_one u, h_pos t]
    · exact ⟨by ctrop (mode := fine) [l, len_one u, norm_h t], by ctrop, Or.inr (pause u r)⟩
  ctrop [small, d]

/-- From the threshold on: short transition followed by low speed. -/
private lemma finish (p : NearPath (uIcc s t) x P) (v : NearVariation (uIcc s t) x X Y)
    (o : Outward s t) (g : Ceiling G) (k : |h s * P s| ≤ threshold) :
    Stable X Y s t G := by
  rcases le_total (clog (h s) - clog (h t)) (2 * jump) with q | q
  · exact (short_out v o q).mono g.one
  obtain ⟨a, ha, b, hb, short, lag, r⟩ := Timed.schedule.rest o q
  have hb' := uIcc_subset_uIcc_right ha hb
  have ab := earlier ha hb
  have sub := uIcc_subset_uIcc_left hb'
  have ob := o.first hb'
  have v₁ := short_out (v.mono sub) ob short
  have slow := fall (p.mono sub) ob k ab lag (fun u hu => paused_of (r u hu))
  have sub' := uIcc_subset_uIcc_right hb'
  have v₂ := low_out (p.mono sub') (v.mono sub') (o.tail hb') g slow
  simpa only [one_mul] using v₁.trans v₂ zero_le_one g.nonneg

private lemma outward (p : NearPath (uIcc s t) x P) (v : NearVariation (uIcc s t) x X Y)
    (o : Outward s t) (g : Ceiling G) : Stable X Y s t (G ^ 2) := by
  have c : G ≤ G ^ 2 := by trop [g.one]
  rcases le_total |h s * P s| threshold with k | k
  · exact (finish p v o g k).mono c
  by_cases hi : ∀ u ∈ uIcc s t, threshold ≤ |h u * P u|
  · exact (high_out p v o g hi).mono c
  push Not at hi
  obtain ⟨u, hu, ku⟩ := hi
  obtain ⟨r, hr, e, early⟩ := ((o.duration.ni.mul p.P_ni).abs.neg.mono (uIcc_subset_uIcc_left hu)).hit
    (neg_le_neg k) (neg_le_neg ku.le)
  have hr' := uIcc_subset_uIcc_left hu hr
  have l := uIcc_subset_uIcc_left hr'
  have h := uIcc_subset_uIcc_right hr'
  have a := high_out (p.mono l) (v.mono l) (o.first hr') g
    (fun _ hx => neg_le_neg_iff.mp (early _ hx))
  have b := finish (p.mono h) (v.mono h) (o.tail hr') g (neg_inj.mp e).le
  rw [sq]
  exact a.trans b g.nonneg g.nonneg

/-! ## Composition -/

private lemma quiet (v : NearVariation (uIcc s t) x X Y)
    (hs : calm ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Stable X Y s t 1 := by
  have h0 := calm_mem.1.trans hs
  have sub : uIcc t s ⊆ Icc start 1 := by
    rw [uIcc_of_ge hst]; exact Icc_subset_Icc h0 ht
  have f : Forward t s diskH x (fun _ => 0) (fun _ => 1) := {
    duration := diskH_duration sub
    niK := NearlyInternalOn.const _
    niE := NearlyInternalOn.const _
    nz := fun _ _ => one_ne_zero
    normK := fun _ _ => by trop []
    approx := by
      intro u hu
      refine ⟨_, _, hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _, ?_⟩
      rw [uIcc_of_ge hst] at hu
      rw [(paused_calm (hs.trans hu.1)).b_zero]
      constructor <;> ctrop
    shrinks := diskH_shrinks h0 hst
    growing := fun _ _ _ _ => by ctrop
  }
  rw [uIcc_comm] at v
  exact (f.stable v (by simp)).symm

private lemma neck (p : NearPath (uIcc s t) x P) (v : NearVariation (uIcc s t) x X Y)
    (hs : join ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (g : Ceiling G) :
    Stable X Y s t (G ^ 2) := by
  rcases le_total t calm with h | h
  · exact outward p v (.inr ⟨hs, hst, h⟩) g
  rcases le_total calm s with k | k
  · exact (quiet v k hst ht).mono (by trop [g.one])
  have hc := Icc_subset_uIcc ⟨k, h⟩
  have l := uIcc_subset_uIcc_left hc
  have a := outward (p.mono l) (v.mono l) (.inr ⟨hs, k, le_rfl⟩) g
  have b := quiet (v.mono (uIcc_subset_uIcc_right hc)) le_rfl h ht
  simpa only [mul_one] using a.trans b (sq_nonneg _) zero_le_one

private lemma all_speeds (p : NearPath (uIcc s t) x P) (v : NearVariation (uIcc s t) x X Y)
    (hs : s ∈ Icc start 1) (ht : t ∈ Icc start 1) (g : Ceiling G) :
    Stable X Y s t (G ^ 4) := by
  wlog st : s ≤ t generalizing s t
  · rw [uIcc_comm] at p v
    exact (this p v ht hs (not_le.mp st).le).symm
  have c : G ^ 2 ≤ G ^ 4 := by trop [g.one]
  rcases le_total join s with k | k
  · exact (neck p v k st ht.2 g).mono c
  rcases le_total t join with h | h
  · rw [uIcc_comm] at p v
    exact (outward p v (.inl ⟨hs.1, st, h⟩) g).symm.mono c
  have hj := Icc_subset_uIcc ⟨k, h⟩
  have l := uIcc_subset_uIcc hj (left_mem_uIcc)
  have r := uIcc_subset_uIcc_right hj
  have a := outward (p.mono l) (v.mono l) (.inl ⟨hs.1, k, le_rfl⟩) g
  have b := neck (p.mono r) (v.mono r) le_rfl h ht.2 g
  rw [show 4 = 2 + 2 from rfl, pow_add]
  exact a.symm.trans b (sq_nonneg _) (sq_nonneg _)

theorem stability : Stability where
  jacobi_bound := by
    intro _ g _ _ hs ht _ _ _ _ p v
    exact (all_speeds p v hs ht g).fwd

end
end HarmonicTransfer.ChargingGeometry

end

end OAI.MathematicalPhysics.NavierStokes
