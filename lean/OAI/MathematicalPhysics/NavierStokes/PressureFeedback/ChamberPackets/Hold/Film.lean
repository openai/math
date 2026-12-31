module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Hold.Booking
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.Calculus.JetBounds.Mollify
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.LocallyConvex.Separation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Definition

/-!
# Blurring rough data

From a `Booking` construct a **joint smooth model** of the rough label
packet by mollification (`film`). Thus we will get an actionable
spacetime field upstairs in Col. But we're not content with crude
estimates on this smoothed field, nor can we grant that the raw packet
is continuous in time to full accuracy.

Instead:

* First exploit the primitive to show approximate continuity at
  angular offset zero, on very short intervals but intrinsically
  meaningful scales. Error: the ticket fare times small losses.
* At **each time**, approximate the mollification arbitrarily
  accurately on compacts by the slice of a proxy packet (here the
  requested accuracy is far better than the fare). Indeed, all the
  little spacetime shifts we're averaging are already slices of
  such proxies (even with time clipped); so work in the convex
  set of such slices.
* Include in that convex set *also* the constraint from approximate
  continuity above: at offset zero the slice should be close to the
  raw packet with error essentially the fare. (See `frost`.)

We can thus use a new proxy at every instant, for both good packet
properties and agreement with raw data. See Stamp.lean (loaded calls:
choice of physical density; launch estimate), Relief.lean (passage to Col).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Hold

open Set Filter
open Cargo
open scoped FastNormed FastVector FastPacket Topology ContDiff

variable {p : CostBounds} {c : Camera p} {f : Staff} {q : Ticket}

/-! ## Shorter paid intervals in the real packet law -/

section

open intervalIntegral

/-- Subtract two charges despite independent integrable stand-ins. -/
lemma splice {a b t l e : ℝ} {x y : R3} {F G : ℝ → R3}
    (ab : a ≤ b) (bt : b ≤ t) (len : |b - a| ≤ 2)
    (f : Charge a t x F e) (g : Charge a b y G e)
    (eq : ∀ s, F s = l • G s) (le : |l| ≤ 1) :
    Charge b t (x - l • y) F (64 * e) := by
  obtain ⟨u, i, d, r⟩ := f
  obtain ⟨v, j, h, q⟩ := g
  have i' : IntervalIntegrable u MeasureTheory.volume a b :=
    i.mono_set (by rw [uIcc_of_le ab, uIcc_of_le (ab.trans bt)]; exact Icc_subset_Icc_right bt)
  have i'' : IntervalIntegrable u MeasureTheory.volume b t :=
    i.mono_set (by rw [uIcc_of_le bt, uIcc_of_le (ab.trans bt)]; exact Icc_subset_Icc_left ab)
  refine ⟨u, i'', fun _ hs => ?_, ?_⟩
  · spend [d _ ⟨ab.trans hs.1, hs.2⟩]
  let B := ∫ s in a..b, u s
  let C := ∫ s in a..b, v s
  have p : ‖B - l • C‖ ≤ 2 * e * |b - a| := by
    unfold C B
    rw [← integral_smul, ← integral_sub (g := fun x => l • v x) i' (j.smul l)]
    apply norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ab]
    intro s hs
    rw [← sub_add_sub_cancel (u s) (F s)]
    have bound := d s ⟨hs.1.le, hs.2.trans bt⟩
    rw [eq] at bound
    rw [eq, ← smul_sub]
    have c := h s ⟨hs.1.le, hs.2⟩
    rw [norm_sub_rev] at c
    spend [bound, c, le]

  rw [← integral_add_adjacent_intervals i' i''] at r
  let A := ∫ s in b..t, u s
  change ‖x - l • y - A‖ ≤ _
  rw [show x - l • y - A = x - (B + A) - l • (y - C) + (B - l • C) by rw [smul_sub]; abel]
  spend [r, q, p, le, len]

lemma charge_bound {a b e r : ℝ} {x : R3} {F : ℝ → R3} (ab : a ≤ b)
    (f : Charge a b x F e)
    (g : ∀ u ∈ Icc a b, ‖F u‖ ≤ r) :
    ‖x‖ ≤ e + (e + r) * |b - a| := by
  obtain ⟨u, _, h, j⟩ := f
  rw [← sub_add_cancel x (∫ s in a..b, u s)]
  refine (norm_add_le ..).trans (add_le_add j (norm_integral_le_of_norm_le_const ?_))
  rw [uIoc_of_le ab]
  intro s hs
  rw [← sub_add_cancel (u s) (F s)]
  exact (norm_add_le ..).trans (add_le_add (h s ⟨hs.1.le, hs.2⟩) (g s ⟨hs.1.le, hs.2⟩))

lemma charge_zero {a e : ℝ} {x : R3} {F : ℝ → R3} (f : Charge a a x F e) : ‖x‖ ≤ e :=
  let ⟨_, _, _, h⟩ := f
  by simpa using h

namespace Booking

variable {d : Draft} {x : R3} {s t : ℝ}
variable (g : Booking c f d)
include g

lemma at_launch (hx : x ∈ c.C 800) :
    ‖d.k f.a (x, 0) - d.launch x‖ ≤ d.fare :=
  charge_zero (g.charge f.a ⟨le_rfl, g.woven.duration.le⟩ x hx)

lemma disc_le (st : s ≤ t) (x) :
    |d.disc c t s x| ≤ 1 := by
  unfold Draft.disc Ticket.discount
  split
  · exact abs_one.le
  · have a := g.ok.weights.law d.q.tier
    spend [a.time st (x 2) d.q.n, a.one_le t (x 2) d.q.n]

lemma row_eq (x s t u) :
    d.row c f t x u = d.disc c t s x • d.row c f s x u := by
  unfold Draft.row Draft.disc Ticket.discount
  rw [smul_smul]
  split
  · rw [one_mul]
  · rw [div_mul_div_cancel₀]
    exact (zero_lt_one.trans_le ((g.ok.weights.law _).one_le ..)).ne'

/-- Rebook from later time, obeying the same discount rule. -/
lemma ticket (hs : s ∈ f.period) (st : s ≤ t) (ht : t ∈ f.period) (hx : x ∈ c.C 800) :
    Charge s t (d.k t (x, 0) - d.disc c t s x • d.k s (x, 0)) (d.row c f t x) (64 * d.fare) := by
  have len : |s - f.a| ≤ 2 := (abs_of_nonneg (sub_nonneg.mpr hs.1)).trans_le
    ((sub_le_self _ g.woven.start).trans (hs.2.trans g.woven.stop))
  have h := splice hs.1 st len (g.charge t ht x hx) (g.charge s hs x hx)
    (g.row_eq x s t) (g.disc_le st x)

  by_cases hi : d.q.n = 0
  · simpa only [Draft.disc, Ticket.discount, ite_eq_left hi,
      one_smul, sub_sub_sub_cancel_right] using h
  · simpa only [(g.high hi).1, Pi.zero_apply, sub_zero] using h

end Booking

end

/-! ## Short-time fluctuation bound before smoothing -/

section

variable [p.Ready] {t s : ℝ} {x : R3}

namespace Bead

variable {v : StaffView} {b : Ang} {k : Cargo.Field} {m : Fiber} {e : ℝ}
variable (g : Bead c v k t b m e)
include g

omit [p.Ready] in
lemma supported (o : c.Ok) (a : f.Panel c v) {y} (hy : m y ≠ 0) :
    ‖y‖ ≤ p.a 879 := by
  obtain ⟨x, hx, rfl⟩ := g.compact hy
  exact y_norm o a (o.cabins_inside (by norm_num) (by norm_num) hx) t b

lemma curl_bound (y) : ‖curl m y‖ ≤ p.V ^ 51 := by
  refine (curl_op.norm_le ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (p.V ^ 50) ?_).trans ?_
  · intro i _
    rw [one_mul]
    exact (norm_partialDeriv_le i).trans (g.deriv y)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    spend []

end Bead

/-- Afford the real projection constant. -/
abbrev Floats (p : CostBounds) := |directionC| ≤ p.V

/-- Shift scale for smoothing (all variables). -/
abbrev slip (p : CostBounds) (d : Draft) := d.fare / p.V ^ 100

namespace Booking

variable {d : Draft}
variable (g : Booking c f d)
include g

lemma slip_small : slip p d ≤ (p.V ^ 9)⁻¹ := by spend [g.pos, g.limit]

variable [ImpulseTheory] (r : Floats p)
include r

lemma air_cost (hx : x ∈ c.C 800) (ht : t ∈ f.period) :
    ‖pn (d.m t) (d.y f t x)‖ ≤ p.V ^ 56 := by
  have b := g.bead t ht
  have h : 0 < p.V := by spend []
  refine (biotSavart_curl_value b.smooth (.inr ?_) h le_rfl
    (fun _ _ => b.norm _) (fun _ _ => b.curl_bound _)).trans ?_
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    spend [b.supported g.ok g.panel hy, y_norm g.ok g.panel (big g.ok hx) t 0]
  · rw [div_self h.ne', Real.log_one, add_zero]
    unfold Floats at r
    spend [r]

lemma turn_cost (hx : x ∈ c.C 800) (ht : t ∈ f.period) :
    ‖d.turn f t x‖ ≤ p.V ^ 58 := by
  have i := g.panel.trim.inv t (x, 0) (big g.ok hx)
  have j : ‖(d.car f).η (x, 0)‖ ≤ p.a 879 :=
    (g.panel.trim.eta 0 x trivial).norm_le
  unfold Draft.turn Draft.total
  refine (norm_cross_le ..).trans ?_
  spend [i, j, g.air_cost r hx ht, g.wind t ht (d.y f t x)]

omit r [ImpulseTheory] in
lemma shift_cost (len : |t - s| ≤ slip p d) (x) :
    ‖(d.disc c t s x - 1) • d.k s (x, 0)‖ ≤ d.fare := by
  unfold Draft.disc Ticket.discount
  split
  · rw [sub_self, zero_smul, norm_zero]
    exact g.pos.le
  · rename_i h
    spend [g.toll.slow d.q.tier (x 2) d.q.n (len.trans g.slip_small),
      (g.high h).2, g.pass.norm g.ok s (x, 0)]

lemma short_forward (hs : s ∈ f.period) (st : s ≤ t) (ht : t ∈ f.period)
    (len : |t - s| ≤ slip p d) (hx : x ∈ c.C 800) :
    ‖d.k t (x, 0) - d.k s (x, 0)‖ ≤ p.L * d.fare := by
  have u := charge_bound st (g.ticket hs st ht hx) (r := p.V ^ 58) (by
    intro l hl
    unfold Draft.row
    spend [g.turn_cost r hx ⟨hs.1.trans hl.1, hl.2.trans ht.2⟩, g.disc_le hl.2 x])
  have v := g.shift_cost len x
  rw [sub_smul, one_smul] at v
  rw [← sub_add_sub_cancel _ (d.disc c t s x • d.k s (x, 0))]
  spend [u, v, len, g.pos, g.limit]

lemma short_time (hs : s ∈ f.period) (ht : t ∈ f.period)
    (len : |t - s| ≤ slip p d) (x) :
    ‖d.k t (x, 0) - d.k s (x, 0)‖ ≤ p.L * d.fare := by
  by_cases i : x ∈ cabins c 100
  · have hx : x ∈ c.C 800 := g.ok.cabins_inside (by norm_num) (by norm_num) i
    rcases le_total s t with st | ts
    · exact g.short_forward r hs st ht len hx
    · rw [norm_sub_rev]
      exact g.short_forward r ht ts hs ((abs_sub_comm ..).trans_le len) hx
  · rw [g.parcel.lives t x i, g.parcel.lives s x i, sub_self]
    spend [g.pos]

lemma short (hs : s ∈ f.period) (ht : t ∈ f.period)
    (len : |t - s| ≤ slip p d) {z} (near : ‖z - (x, 0)‖ ≤ slip p d) :
    ‖d.k t z - d.k s (x, 0)‖ ≤ p.a 700 * d.fare := by
  rw [← sub_add_sub_cancel _ (d.k t (x, 0))]
  spend [g.pass.lip g.ok t z (x, 0), near, g.short_time r hs ht len x, g.pos]

end Booking

end

/-! ## Shifting a parcel -/

section

variable [p.Ready]

omit [p.Ready] in
lemma nest_back {n : Nest} (h : n.Ok c) {x r : R3}
    (hr : ‖r‖ ≤ (p.a 814)⁻¹) (hx : r + x ∈ n 100) :
    x ∈ n (100 + p.tick) := by
  apply h.margin (by constructor <;> norm_num) hx
  rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm, add_sub_cancel_right]

lemma weight_near (g : c.Ok) (q : Ticket) {r : ℝ}
    (h : |r| ≤ (p.a 814)⁻¹ / 2)
    (t z : ℝ) (m) (hm : m ≤ 4 * p.M) :
    q.weight c t z m ≤ 2 * q.weight c t (r + z) m := by
  unfold Ticket.weight
  split
  · refine g.weights.near ?_ _ _ (by omega)
    rw [abs_sub_comm, add_sub_cancel_right]
    spend [h]
  · norm_num

lemma weight_time (g : f.Primed c) (q : Ticket) {r : ℝ}
    (h : |r| ≤ (p.V ^ 9)⁻¹) (t z : ℝ) (m) :
    q.weight c t z m ≤ 2 * q.weight c (t + r) z m := by
  unfold Ticket.weight
  split
  · have j := le_of_abs_le <| g.toll.slow q.tier z m
      (show |t - (t + r)| ≤ _ by simpa using h)
    spend [(g.toll.law q.tier).one_le (t + r) z m, sub_le_iff_le_add.mp j]
  · norm_num

lemma shift_time (g : f.Primed c) {k : Cargo.Field} {N A B}
    (a : Packet c 2 (q.weight c) N k B A) {r : ℝ}
    (h : |r| ≤ (p.V ^ 9)⁻¹) :
    Packet c 2 (q.weight c) N (fun t => k (t + r)) (2 * B) A where
  nonneg := by spend [a.nonneg]
  good := a.good.time
    (fun _ _ => (continuous_id.add continuous_const).continuousAt.continuousWithinAt)
    (fun _ _ j => add_le_add_left j _)
  cyclic _ := a.cyclic _
  through _ := a.through _
  ultra _ := a.ultra _
  priced t z m b := (a.priced (t + r) z m b).weaken (by
    spend [a.nonneg, weight_time g q h t z m, (weight g.ok q).one_le t z m])

/-- Small shift budget enlargement of the packet. -/
abbrev Proxy (c : Camera p) (d : Draft) :=
  fun k => Parcel c d.q 110 k (p.a 921) (p.x 27)

lemma Booking.proxy {d : Draft} (g : Booking c f d) {z : World} {r : ℝ}
    (ht : |r| ≤ slip p d) (hz : ‖z‖ ≤ slip p d) :
    Proxy c d (fun t x => d.k (t + r) (z + x)) := by
  have l := (norm_fst_le z).trans hz
  have m : ‖z.1‖ ≤ (p.a 814)⁻¹ := by spend [l, g.slip_small]
  have j : |z.1 2| ≤ (p.a 814)⁻¹ / 2 :=
    (PiLp.norm_apply_le z.1 2).trans (by spend [l, g.slip_small])
  have o := g.ok

  have tick_step : 100 + p.tick ≤ 110 := p.tick_room (by norm_num)
  have rate := weight o d.q
  have zon t := (g.parcel.zoned t).mono
    (o.A_into_W (by norm_num) (show 0 ≤ 1000 by norm_num))
  have a := shift_time g.toPrimed
    (g.parcel.shift_custom o.toFlatOk zon rate z j (weight_near o d.q j))
    (ht.trans g.slip_small)
  refine ⟨a.weaken rate (by spend []) (by spend []), ?_, ?_, ?_⟩
  · intro t x hx b
    refine g.parcel.lives (t + r) _ ?_ _
    rintro (h | h)
    · exact hx (Or.inl (o.A.mono tick_step (nest_back o.A m h)))
    · exact hx (Or.inr (o.B.mono tick_step (nest_back o.B m h)))
  · exact fun t => ((g.parcel.zoned _).shift o.A (by constructor <;> norm_num) m).mono
      (o.A.mono tick_step)
  · intro hi t
    rw [mode_translate, g.parcel.pure hi]

end

/-! ## Approximation set for smoothing -/

section

/-- Candidate slices on one time fiber. -/
def frost (c : Camera p) (d : Draft) (t : ℝ) : Set (World → R3) :=
  {f | (∃ k, Proxy c d k ∧ k t = f) ∧
    ∀ x, ‖f (x, 0) - d.k t (x, 0)‖ ≤ p.a 700 * d.fare}

variable {d : Draft} {t : ℝ} {k : Cargo.Field}

lemma convex_proxy (o : c.Ok) : Convex ℝ {k | Proxy c d k} := by
  intro k f l g a b ha hb e
  change Proxy c d k at f
  change Proxy c d l at g
  have r := weight o d.q
  have h := (f.const_smul r a).add (g.const_smul r b)
  rw [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, ← add_mul, e, one_mul, one_mul] at h
  let L : R3 →L[ℝ] R3 := a • .id ℝ R3
  let M : R3 →L[ℝ] R3 := b • .id ℝ R3
  refine ⟨h, ?_, ?_, ?_⟩
  · exact fun t => ((f.lives t).map L).add ((g.lives t).map M)
  · exact fun t => ((f.zoned t).map L).add ((g.zoned t).map M)
  · intro hi t
    change mode _ (fun z => L (k t z) + M (l t z)) = _
    rw [mode_add, mode_map L _ (f.cont t), mode_map M _ (g.cont t), f.pure hi, g.pure hi]
    · rfl
    · exact L.continuous.comp (f.cont t)
    · exact M.continuous.comp (g.cont t)

lemma convex_frost (o : c.Ok) : Convex ℝ (frost c d t) := by
  rintro _ ⟨⟨k, f, rfl⟩, h⟩ _ ⟨⟨l, g, rfl⟩, j⟩ a b ha hb e
  refine ⟨⟨_, convex_proxy o f g ha hb e, rfl⟩, fun x => ?_⟩
  rw [← mem_closedBall_iff_norm]
  exact convex_closedBall _ _ (mem_closedBall_iff_norm.mpr (h x))
    (mem_closedBall_iff_norm.mpr (j x)) ha hb e

variable [p.Ready]

lemma Proxy.pass (a : Proxy c d k) (o : c.Ok) : Pass c d.q k :=
  Hold.pass o a (by spend []) (by spend [])

lemma frost_lip (o : c.Ok) :
    ∀ k ∈ frost c d t, ∀ x y, dist (k x) (k y) ≤ p.V ^ 2 * dist x y := by
  rintro _ ⟨⟨k, f, rfl⟩, _⟩ x y
  rw [dist_eq_norm, dist_eq_norm]
  exact (f.pass o).lip o t x y

/-- Here we can take any nearby time: reindex the packet by translation. -/
lemma Booking.frost_mem [ImpulseTheory] (g : Booking c f d)
    (r : Floats p) (ht : t ∈ f.period) {s} (hs : s ∈ f.period)
    (l : |s - t| ≤ slip p d) {z : World} (hz : ‖z‖ ≤ slip p d) :
    (fun x => d.k s (z + x)) ∈ frost c d t :=
  ⟨⟨_, g.proxy l hz, by rw [add_sub_cancel]⟩,
    fun _ => g.short r ht hs l (by rwa [add_sub_cancel_right])⟩

end

/-! ## Mollification through an equicontinuous convex set -/

section

open Metric _root_.MeasureTheory

variable {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A mollifier average in the closed convex hull. -/
lemma bary_mem (S : Set F) (h : Convex ℝ S) (u : E → F)
    (mem : ∀ y, ‖y‖ ≤ 1 → u y ∈ S)
    (i : Integrable (fun y => mollifier y • u y)) :
    ∫ y, mollifier y • u y ∈ closure S := by
  by_contra n
  obtain ⟨L, r, e, w⟩ := geometric_hahn_banach_point_closed h.closure isClosed_closure n
  refine e.not_ge ?_
  rw [← L.integral_comp_comm i, ← one_mul r, ← integral_mollifier (E := E), ← integral_mul_const]
  refine integral_mono (integrable_mollifier.mul_const r) (L.integrable_comp i) ?_
  intro y
  dsimp only
  rw [map_smul, smul_eq_mul]
  by_cases a : ‖y‖ ≤ 1
  · exact mul_le_mul_of_nonneg_left (w _ (subset_closure (mem y a))).le (mollifier_nonneg y)
  · rw [mollifier_eq_zero (lt_of_not_ge a).le, zero_mul, zero_mul]

variable {S : Set (X → F)} {u : E → X → F} {v : X → F}

lemma bary_finite (h : Convex ℝ S)
    (mem : ∀ y, ‖y‖ ≤ 1 → u y ∈ S)
    (i : ∀ x, Integrable (fun y => mollifier y • u y x))
    (e : ∀ x, (∫ y, mollifier y • u y x) = v x)
    (J : Finset X) {δ : ℝ} (p : 0 < δ) :
    ∃ f ∈ S, ∀ x ∈ J, dist (v x) (f x) < δ := by
  let L : (X → F) →ₗ[ℝ] (J → F) := ⟨⟨fun f x => f x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have ig : Integrable (fun y => mollifier y • L (u y)) := by
    exact integrable_pi_iff.2 fun x => i x

  have lim : L v ∈ closure (L '' S) := by
    have a := bary_mem _ (h.linear_image L) _ (fun y hy => ⟨_, mem y hy, rfl⟩) ig
    have eq : (∫ y, mollifier y • L (u y)) = L v := by
      ext x : 1
      exact ((ContinuousLinearMap.proj x : (J → F) →L[ℝ] F).integral_comp_comm ig).symm.trans (e x)
    exact eq ▸ a
  obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ := Metric.mem_closure_iff.mp lim δ p
  exact ⟨_, hf, fun x hx => (dist_le_pi_dist (L v) (L f) ⟨x, hx⟩).trans_lt h⟩

/-- Approximate even uniformly on any compact, using uniform continuity. -/
lemma bary_uniform [PseudoMetricSpace X] (h : Convex ℝ S)
    (mem : ∀ y, ‖y‖ ≤ 1 → u y ∈ S)
    (i : ∀ x, Integrable (fun y => mollifier y • u y x))
    (e : ∀ x, (∫ y, mollifier y • u y x) = v x)
    (c : Continuous v) {C : ℝ} (p : 0 < C)
    (lip : ∀ f ∈ S, ∀ x y, dist (f x) (f y) ≤ C * dist x y)
    {K : Set X} (a : IsCompact K) {δ} (d : 0 < δ) :
    ∃ f ∈ S, ∀ x ∈ K, dist (v x) (f x) ≤ δ := by
  have q : 0 < δ / 3 := by positivity
  obtain ⟨r, t, hv⟩ := uniformContinuousOn_iff.mp
    (a.uniformContinuousOn_of_continuous c.continuousOn) _ q
  obtain ⟨_, sub, j, b⟩ := a.finite_cover_balls (lt_min t (div_pos q p))
  obtain ⟨f, hf, g⟩ := bary_finite h mem i e j.toFinset q
  refine ⟨f, hf, fun x hx => ?_⟩
  obtain ⟨y, hy, m⟩ := mem_iUnion₂.mp (b hx)
  have n := lt_min_iff.mp (mem_ball.mp m)
  refine (dist_triangle4 (v x) (v y) (f y) (f x)).trans ?_
  refine (add_le_add (add_le_add (hv _ hx _ (sub hy) n.1).le
    (g _ (j.mem_toFinset.mpr hy)).le) ((lip _ hf y x).trans ?_)).trans
    (le_of_eq (add_thirds δ))
  rw [dist_comm]
  exact (le_div_iff₀' p).mp n.2.le

end

/-! ## Blurring raw spacetime fields -/

open _root_.MeasureTheory

abbrev Strip := ℝ × World
abbrev Grain := EuclideanSpace ℝ (Fin (Module.finrank ℝ Strip))

/-- Coordinates for mollification. -/
def stock : Strip ≃L[ℝ] Grain :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

/-- Clip the time input. -/
def negative (f : Staff) (d : Draft) (z : Strip) : R3 :=
  d.k (clip f.a f.b z.1) z.2

lemma measurable_negative {d : Draft} (g : Good d.k) :
    Measurable (negative f d) := by
  have m := measurable_uncurry_of_continuous_of_measurable (u := fun z t => d.k t z)
    (fun t => (g.smooth t).continuous)
      (fun z => (g.continuousOnR z univ).stronglyMeasurable.measurable)
  exact m.comp (continuous_snd.prodMk (continuous_clip.comp continuous_fst)).measurable

abbrev lensWidth (p : CostBounds) (d : Draft) := d.fare / p.V ^ 101
abbrev press (p : CostBounds) (d : Draft) := d.fare / p.V ^ 103

/-- Joint model. -/
def film (p : CostBounds) (f : Staff) (d : Draft) : Strip → R3 :=
  mollify (lensWidth p d) (negative f d ∘ stock.symm) ∘ stock

/-- Afford fixed costs of our smoothing coordinates. -/
structure Printing (p : CostBounds) : Prop where
  forward : ‖stock.toContinuousLinearMap‖ ≤ p.V
  fro : ‖stock.symm.toContinuousLinearMap‖ ≤ p.V
  count : (4 : ℝ) ^ Module.finrank ℝ Grain ≤ p.V

namespace Booking

variable [p.Ready] {d : Draft} (g : Booking c f d)
include g

lemma width_pos : 0 < lensWidth p d := by spend [g.pos]

lemma negative_norm (z) : ‖negative f d z‖ ≤ p.a 931 := g.pass.norm g.ok _ _

lemma negative_integrable : LocallyIntegrable (negative f d ∘ stock.symm) volume :=
  (locallyIntegrable_const (p.a 931)).mono
    (((measurable_negative g.parcel.good).comp stock.symm.continuous.measurable).aestronglyMeasurable)
    (Eventually.of_forall (fun _ => (g.negative_norm _).trans (le_abs_self _)))

lemma smooth : ContDiff ℝ ∞ (film p f d) :=
  (contDiff_mollify g.width_pos g.negative_integrable).comp stock.contDiff

/-- Crude price, but any order. -/
lemma press_jet (pr : Printing p) (n : ℕ) :
    JetBoundOn n 2 (press p d) (film p f d) univ (p.V ^ 2) := by
  intro z _
  have a := jetOn_mollify_bounded (k := n) g.width_pos g.negative_integrable
    (fun _ => g.negative_norm _) (stock z) trivial
  exact (a.precomp stock.toContinuousLinearMap (by spend [pr.forward, g.pos])).weaken
    (by spend [pr.count])

variable {t : ℝ}

private abbrev grain (p : CostBounds) (f : Staff) (d : Draft) (t : ℝ) (y : Grain) (x : World) :=
  negative f d (stock.symm (stock (t, x) + lensWidth p d • y))

private lemma grain_integrable (t x) :
    Integrable (fun y => mollifier y • grain p f d t y x) := by
  have m : Measurable (fun y => grain p f d t y x) :=
    (measurable_negative g.parcel.good).comp (by fun_prop)
  refine (integrable_mollifier.mul_const (p.a 931)).mono
    (continuous_mollifier.measurable.smul m).aestronglyMeasurable (.of_forall ?_)
  intro y
  rw [norm_smul, norm_mul]
  exact mul_le_mul_of_nonneg_left ((g.negative_norm _).trans (le_abs_self _)) (norm_nonneg _)

variable [ImpulseTheory] (pr : Printing p) (r : Floats p)
include pr r

private lemma grain_frost (ht : t ∈ f.period) (y : Grain) (hy : ‖y‖ ≤ 1) :
    grain p f d t y ∈ frost c d t := by
  let h := stock.symm (lensWidth p d • y)
  have b : ‖h‖ ≤ slip p d :=
    (stock.symm.toContinuousLinearMap.le_opNorm _).trans (by spend [hy, g.pos, pr.fro])
  have l : |clip f.a f.b (h.1 + t) - t| ≤ slip p d := by
    suffices |clip f.a f.b (h.1 + t) - clip f.a f.b t| ≤ |h.1 + t - t| by
      rw [clip_eq ht, add_sub_cancel_right] at this
      exact this.trans ((norm_fst_le h).trans b)
    rw [clip, min_comm, clip, min_comm t]
    exact abs_projIcc_sub_projIcc g.woven.duration.le
  have a := g.frost_mem r ht (clip_mem g.woven.duration.le _) l ((norm_snd_le h).trans b)
  have e : grain p f d t y = fun x => d.k (clip f.a f.b (h.1 + t)) (h.2 + x) := by
    ext x : 1
    rw [grain, map_add, stock.symm_apply_apply, add_comm]
    rfl
  exact e.symm ▸ a

/-- Proxy as promised. -/
lemma proxy_slice (ht : t ∈ f.period) :
    ∃ k, Proxy c d k ∧
      (∀ x, ‖k t (x, 0) - d.k t (x, 0)‖ ≤ p.a 700 * d.fare) ∧
      (∀ z, ‖z‖ ≤ p.x 1 → ‖film p f d (t, z) - k t z‖ ≤ (p.x 1)⁻¹) := by
  have m : Continuous (fun z => film p f d (t, z)) :=
    g.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨_, ⟨⟨k, h, rfl⟩, j⟩, e⟩ := bary_uniform (convex_frost g.ok)
    (g.grain_frost pr r ht) (g.grain_integrable t) (fun _ => rfl)
    m (by spend []) (frost_lip g.ok)
    (isCompact_closedBall 0 (p.x 1)) (show 0 < (p.x 1)⁻¹ from by spend [])
  exact ⟨k, h, j, fun z l => (dist_eq_norm ..).symm.trans_le
    (e z (mem_closedBall_zero_iff.mpr l))⟩

end Booking

end PressureFeedback.ChamberPackets.Hold

end

end OAI.MathematicalPhysics.NavierStokes
