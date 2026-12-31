module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AJProduct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterLift

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterAvoidMeasure

/-!
# Visitors of the tip: affine and orbit estimates

Work in the shrinking cylinder on a geodesic with finite forward parameter
end at tip. We will read its Jacobi exponent if null, and compare clocks for
the timelike and null red emitters.

We give:

* Asymptotic profiles on windows: the fixed limiting orbit at seams,
  and limits along any converging window fraction. This uses trapping
  as in `Emitter.Avoid`; the affine clock and slope coordinates use
  `Emitter.Shoot`.
* Precise tracking at red. The seam estimate compares any limiting-red
  orbit to the predicted one or to a limiting-red null orbit. Since
  fixed points are hyperbolic at red, the error in tracking is bounded
  at the scale of the errors of the prediction and of mismatch normal
  to the null shell. For the two emitters this mismatch is exponentially
  small; hence we also compare their clocks.
* Contact growth. The slope return derivatives restrict to a sequence
  of converging contact planes. Use the log growth theorem of `Product`
  and, for red, its precision version with leading row given by the score.
  These apply first at seams; we also show that for any final fraction,
  the log growth only changes by a bounded amount.

See Ih2, Ih3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

set_option autoImplicit false

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped Asymptotics FastInstances FastInstances.Normed

variable {p : Profile} {s : Station p} {g : MatField}

/-! ## Seams, final fractions, and compactness -/

def Profile.index (p : Profile) (t : ℝ) : ℕ := ⌊t / p.P⌋₊

def Profile.frac (p : Profile) (t : ℝ) : ℝ := t - p.a (p.index t)

def Profile.shift (p : Profile) (t : ℝ) : ℝ := p.a (p.index t)

lemma Profile.shift_frac (p : Profile) (t : ℝ) : p.shift t + p.frac t = t :=
  add_sub_cancel _ _

lemma Good.index (h : Good p s g) : Tendsto p.index atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const h.period)

lemma Good.shift (h : Good p s g) : Tendsto p.shift atTop atTop :=
  h.a_tendsto.comp h.index

lemma Good.frac (h : Good p s g) : ∀ᶠ t in atTop, p.frac t ∈ uIcc 0 p.P := by
  rw [uIcc_of_le h.period.le]
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hl := (le_div_iff₀ h.period).mp (Nat.floor_le (div_nonneg ht h.period.le))
  have hu := (div_lt_iff₀ h.period).mp (Nat.lt_floor_add_one (t / p.P))
  rw [add_mul, one_mul, add_comm] at hu
  exact ⟨sub_nonneg.mpr hl, sub_le_iff_le_add.mpr hu.le⟩

/-- Late times converging to a window fraction. -/
structure Phase (p : Profile) (l : Filter ℝ) (u : ℝ) : Prop where
  late : l ≤ atTop
  mem : u ∈ uIcc 0 p.P
  tendsto : Tendsto p.frac l (𝓝 u)

lemma Good.phase (h : Good p s g) (l : Ultrafilter ℝ) (hl : l.toFilter ≤ atTop) : ∃ u, Phase p l u := by
  obtain ⟨u, hu, ht⟩ := compact_lim isCompact_uIcc (h.frac.filter_mono hl)
  exact ⟨u, hl, hu, ht⟩

lemma Good.by_phase (h : Good p s g) {α : Type*} {f : ℝ → α} {L : Filter α}
    (k : ∀ {l : Filter ℝ} {u : ℝ} [l.NeBot], Phase p l u → Tendsto f l L) :
    Tendsto f atTop L := by
  rw [tendsto_iff_ultrafilter]
  intro l hl
  obtain ⟨u, hu⟩ := h.phase l hl
  exact k hu

lemma Good.bd_phase (h : Good p s g) {Q : ℝ → ℝ → Prop}
    (mono : ∀ {c d t : ℝ}, 0 < c → c ≤ d → Q c t → Q d t)
    (k : ∀ {l : Filter ℝ} {u : ℝ} [l.NeBot], Phase p l u → ∃ C > 0, ∀ᶠ t in l, Q C t) :
    ∃ C > 0, ∀ᶠ t in atTop, Q C t := by
  apply bd_ultra
  intro v hf hs
  obtain ⟨u, hu⟩ := h.phase (v.map Prod.snd) hs
  obtain ⟨c, cp, hc⟩ := k hu
  have hc' : ∀ᶠ a : ℝ × ℝ in v, Q c a.2 := hc
  filter_upwards [hc', hf.eventually (eventually_ge_atTop c)] with a ha hca using mono cp hca ha

lemma Good.bound (h : Good p s g) {f : ℝ → ℝ}
    (k : ∀ {l : Filter ℝ} {u : ℝ} [l.NeBot], Phase p l u → ∃ C, ∀ᶠ t in l, f t ≤ C) :
    ∃ C, ∀ᶠ t in atTop, f t ≤ C := by
  have : ∃ C > 0, ∀ᶠ t in atTop, f t ≤ C := by
    refine h.bd_phase (fun _ le a => a.trans le) fun hu => ?_
    obtain ⟨c, hc⟩ := k hu
    exact ⟨max c 1, zero_lt_one.trans_le (le_max_right ..),
      hc.mono fun _ a => le_max_of_le_left a⟩
  exact this.imp fun _ => And.right

lemma Good.bound_pos (h : Good p s g) {f : ℝ → ℝ}
    (k : ∀ {l : Filter ℝ} {u : ℝ} [l.NeBot], Phase p l u → ∃ x > 0, Tendsto f l (𝓝 x)) :
    ∃ C > 0, ∀ᶠ t in atTop, f t ∈ Icc C⁻¹ C := by
  refine h.bd_phase (fun cp le a => Icc_subset_Icc (inv_anti₀ cp le) le a) fun hu => ?_
  obtain ⟨x, xp, hx⟩ := k hu
  obtain ⟨C, hC⟩ := exists_gt (max x x⁻¹)
  obtain ⟨hi, lo⟩ := max_lt_iff.mp hC
  have cp := xp.trans hi
  exact ⟨C, cp, hx.eventually (Icc_mem_nhds ((inv_lt_comm₀ cp xp).mpr lo) hi)⟩

lemma Good.calendar (h : Good p s g) :
    Tendsto (fun t => t / p.index t) atTop (𝓝 p.P) := by
  refine h.by_phase fun {l u} _ hu => ?_
  have idx := h.index.mono_left hu.late
  have cv := (hu.tendsto.div_atTop (tendsto_natCast_atTop_atTop.comp idx)).add_const p.P
  rw [zero_add] at cv
  refine cv.congr' ?_
  filter_upwards [idx.eventually (eventually_gt_atTop 0)] with t ht
  change (t - p.index t * p.P) / p.index t + p.P = _
  have : 0 < (p.index t : ℝ) := Nat.cast_pos.mpr ht
  rw [sub_div, mul_div_cancel_left₀ _ this.ne', sub_add_cancel]

namespace AJ
open scoped RealArith

open Slope

lemma log_shift {ι : Type*} {l : Filter ι} {f g n : ι → ℝ} {a : ℝ}
    (nf : ∀ᶠ i in l, 0 < g i) (cmp : ∃ r > 0, Tendsto (fun i => f i / g i) l (𝓝 r))
    (cn : Tendsto n l atTop)
    (cg : Tendsto (fun i => Real.log (g i) / n i) l (𝓝 a)) :
    Tendsto (fun i => Real.log (f i) / n i) l (𝓝 a) := by
  obtain ⟨r, rp, hr⟩ := cmp
  have cv := ((hr.log rp.ne').div_atTop cn).add cg
  rw [zero_add] at cv
  refine cv.congr' ?_
  filter_upwards [nf, hr.eventually (lt_mem_nhds rp)] with i hi hip
  have fp : 0 < f i := (div_pos_iff_of_pos_right hi).mp hip
  rw [Real.log_div fp.ne' hi.ne', sub_div, sub_add_cancel]

/-- Coordinate geodesic on an affine tail [a,L). -/
structure Tail where
  a : ℝ
  L : ℝ
  x : ℝ → V 4
  v : ℝ → V 4

namespace Tail

variable (T : Tail)

def I := Ico T.a T.L

def τ (b : ℝ) := T.x b 0

/-- Cylinder time at remaining affine parameter s. -/
def time (s : ℝ) := T.τ (T.L - s)

/-- Affine parameter at cylinder time t -/
def r : ℝ → ℝ := Function.invFunOn T.τ T.I

def σ (t : ℝ) := T.L - T.r t

/-- Derivative of r, inverse of calendar velocity. -/
def speed (t : ℝ) := (T.v (T.r t) 0)⁻¹

def η (t : ℝ) := state (T.x (T.r t)) (T.v (T.r t))

def dom := Ici (T.τ T.a)

lemma late : ∀ᶠ t in atTop, t ∈ T.dom := eventually_ge_atTop _

lemma L_sub (t : ℝ) : T.L - T.σ t = T.r t := sub_sub_cancel _ _

end Tail

lemma remaining (L : ℝ) : Tendsto (fun s => L - s) (𝓝[>] 0) (𝓝[<] L) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have c : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [sub_zero] using c.const_sub L
  · exact eventually_mem_nhdsWithin.mono fun s hs => sub_lt_self L (show 0 < s from hs)

/-- A tail approaching tip; squared norm `-m`. -/
structure Visitor (s : Station p) (g : MatField) (m : ℝ) (T : Tail) : Prop
    extends TipGeo p g T.I T.x T.v, Good p s g where
  lt : T.a < T.L
  norm : ∀ b ∈ T.I, bil (g (T.x b)) (T.v b) (T.v b) = -m

/-- Limit orbit on the stationary window. -/
structure Orbit (s : Station p) (g : MatField) (m : ℝ) (T : Tail) (z : Z) : Prop
    extends Visitor s g m T where
  stay_lim : Stays s.g 0 z p.P p.D
  null_lim : b s.g 0 z = 0
  fixed_lim : s.step z = z
  orbit : Tendsto (T.η ∘ p.a) atTop (𝓝 z)

namespace Visitor

variable {T : Tail} {m : ℝ} (h : Visitor s g m T)
include h

lemma base : T.a ∈ T.I := ⟨le_rfl, h.lt⟩

lemma late_seam : ∀ᶠ n in atTop, p.a n ∈ T.dom :=
  h.a_tendsto.eventually T.late

lemma time : Tendsto T.time (𝓝[>] 0) atTop :=
  h.tends.comp (by rw [Tail.I, upperEnd_Ico h.lt]; exact remaining T.L)

lemma strict : StrictMonoOn T.τ T.I := by
  have d (b) (hb : b ∈ T.I) : HasDerivWithinAt T.τ (T.v b 0) T.I b :=
    (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt b
      (h.geo b hb).2.1
  refine strictMonoOn_of_deriv_pos (convex_Ico ..) (fun b hb => (d b hb).continuousWithinAt)
    fun b hb => ?_
  rw [((d b (interior_subset hb)).hasDerivAt (mem_interior_iff_mem_nhds.mp hb)).deriv]
  exact h.forward _ (interior_subset hb)

lemma left {b} (hb : b ∈ T.I) : T.r (T.τ b) = b :=
  h.strict.injOn.leftInvOn_invFunOn hb

lemma right {t} (ht : t ∈ T.dom) : T.r t ∈ T.I ∧ T.x (T.r t) 0 = t := by
  obtain ⟨b, hb, -, he⟩ := h.hit h.base ht
  exact Function.invFunOn_pos (f := T.τ) ⟨b, hb, he⟩

lemma σ_pos {t} (ht : t ∈ T.dom) : 0 < T.σ t :=
  sub_pos.mpr (h.right ht).1.2

lemma σ_anti : AntitoneOn T.σ T.dom := by
  intro t ht u hu le
  apply sub_le_sub_left
  apply (h.strict.le_iff_le (h.right ht).1 (h.right hu).1).mp
  rwa [Tail.τ, Tail.τ, (h.right ht).2, (h.right hu).2]

lemma rightInv : ∀ᶠ s in 𝓝[>] (0 : ℝ), T.σ (T.time s) = s := by
  filter_upwards [(remaining T.L).eventually (Ico_mem_nhdsLT h.lt)] with s hs
  rw [Tail.σ, Tail.time, h.left hs, sub_sub_cancel]

lemma limit : Tendsto T.σ atTop (𝓝[>] 0) := by
  have hp := T.late.mono (fun _ => h.σ_pos)
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun _ ha => hp.mono fun _ => ha.trans,
    fun a ap => ?_⟩, hp⟩
  obtain ⟨s, he, hm, hs⟩ :=
    (h.rightInv.and ((h.time.eventually T.late).and (Ioo_mem_nhdsGT ap))).exists
  filter_upwards [eventually_ge_atTop (T.time s), T.late] with t le ht
  exact (h.σ_anti hm ht le).trans_lt (he.trans_lt hs.2)

lemma map : Filter.map T.σ atTop = 𝓝[>] 0 := by
  refine le_antisymm h.limit ?_
  have le := Filter.map_mono (m := T.σ) h.time
  rwa [Filter.map_map, map_congr (show T.σ ∘ T.time =ᶠ[_] id from h.rightInv),
    Filter.map_id] at le

lemma speed_pos {t} (ht : t ∈ T.dom) : 0 < T.speed t :=
  inv_pos.mpr (h.forward _ (h.right ht).1)

variable [Slope.GeoAPI]

lemma pos_eq {t} (ht : t ∈ T.dom) : pos t (T.η t) = T.x (T.r t) := by
  exact ((congrArg (pos · (T.η t)) (h.right ht).2).symm).trans (pos_state ..)

lemma vel_eq {t} (ht : t ∈ T.dom) : T.v (T.r t) = (T.speed t)⁻¹ • vec (T.η t) := by
  have ne := (h.forward _ (h.right ht).1).ne'
  rw [Tail.η, Tail.speed, vec_state _ ne, inv_inv, smul_inv_smul₀ ne]

lemma b_eq {t} (ht : t ∈ T.dom) : b g t (T.η t) = T.speed t ^ 2 * m := by
  have e := h.b_state (h.right ht).1
  rw [(h.right ht).2, h.norm _ (h.right ht).1, mul_neg, neg_neg] at e
  exact e

lemma transfer {t u} (ht : t ∈ T.dom) (hu : u ∈ T.dom) :
    Lives g t (T.η t) u ∧ flow g t (T.η t) u = T.η u ∧
    theta g t (T.η t) u = T.speed u / T.speed t ∧
    T.speed t * aff g t (T.η t) u = T.σ t - T.σ u := by
  have sub := h.ord.uIcc_subset (h.right ht).1 (h.right hu).1
  have q := h.geo.toSlope sub (fun r hr => h.forward r (sub hr))
  rw [(h.right ht).2, (h.right hu).2] at q
  unfold Tail.η Tail.speed Tail.σ
  rw [inv_div_inv, q.2.2.2, inv_mul_cancel_left₀ (h.forward _ (h.right ht).1).ne']
  exact ⟨q.1, q.2.1, q.2.2.1, (sub_sub_sub_cancel_left ..).symm⟩

lemma next :
    ∀ᶠ n in atTop, p.step g n (T.η (p.a n)) = T.η (p.a (n + 1)) :=
  h.late_seam.mono fun n hn =>
    (h.transfer hn (le_trans hn (h.a_strict (Nat.lt_succ_self n)).le)).2.1

lemma deriv [Slope.AffAPI] : ∀ᶠ t in atTop, HasDerivAt T.σ (-T.speed t) t := by
  filter_upwards [eventually_gt_atTop (T.τ T.a)] with t ht
  have d := ((h.transfer ht.le ht.le).1.aff_deriv.const_mul (T.speed t)).const_sub (T.σ t)
  rw [theta_refl, mul_one] at d
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [le_mem_nhds ht] with u hu
  rw [(h.transfer ht.le hu).2.2.2, sub_sub_cancel]

lemma mass_window [Slope.API] {n : ℕ} (hn : p.a n ∈ T.dom) :
    b (s.window g n) 0 (T.η (p.a n)) = (T.speed (p.a n) / s.L n) ^ 2 * m := by
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (h.scale n).ne'),
    mul_comm, ← h.b_window, h.b_eq hn]

end Visitor

variable {T : Tail} {m : ℝ} {z : Z}

/-! ## Asymptotic profiles -/

lemma stolz {f v : ℕ → ℝ} {r a : ℝ} (rv : Ratio v r) (lt : r < 1)
    (hf : Tendsto f atTop (𝓝 0)) (ap : 0 < a)
    (cg : Tendsto (fun n => (f n - f (n + 1)) / v n) atTop (𝓝 a)) :
    Tendsto (fun n => f n / v n) atTop (𝓝 (a / (1 - r))) := by
  have rf : Ratio f r := by
    have d := (Ratio.of_tendsto ap cg).mul rv
    rw [one_mul] at d
    obtain ⟨c, hc⟩ := Ratio.exists_ratio_of_diff (f := fun n => -f n)
      (d.congr (rv.pos.mono fun n hn => by beta_reduce; rw [div_mul_cancel₀ _ hn.ne', neg_sub_neg])) lt
    simp only [sub_neg_eq_add] at hc
    have eq := tendsto_nhds_unique (hf.const_add c) (hc.tendsto_zero lt)
    rw [add_zero] at eq
    simpa only [eq, zero_add] using hc
  refine (cg.div (tendsto_const_nhds.sub rf.tends) (sub_pos.mpr lt).ne').congr' ?_
  filter_upwards [rf.pos, rf.tends.eventually (gt_mem_nhds lt)] with n hn hi
  simp only [Pi.div_apply]
  rw [div_eq_iff (sub_pos.mpr hi).ne', div_mul_eq_mul_div, mul_sub, mul_one,
    mul_div_cancel₀ _ hn.ne']

section
variable [Slope.API] [Slope.GeoAPI]

lemma Visitor.converges [Slope.CompactAPI] (h : Visitor s g 0 T) :
    ∃ z, Orbit s g 0 T z := by
  obtain ⟨z, hs, hb, hf, ht⟩ := h.converges_null h.next (h.late_seam.mono fun n hn => by
    rw [h.mass_window hn, mul_zero, h.stays_window]
    obtain ⟨hr, he⟩ := h.right hn
    have stay := h.stays hr (p.a (n + 1)) (he.trans_lt (h.a_strict (Nat.lt_succ_self n)))
    rw [he] at stay
    exact ⟨stay, rfl⟩)
  exact ⟨z, h, hs, hb, hf, ht⟩

variable [Slope.AffAPI]

lemma Visitor.window (h : Visitor s g m T) {n : ℕ} {t v : ℝ}
    (he : p.a n + v = t) (hn : p.a n ∈ T.dom) (ht : t ∈ T.dom) :
    flow (s.window g n) 0 (T.η (p.a n)) v = T.η t ∧
    theta (s.window g n) 0 (T.η (p.a n)) v = T.speed t / T.speed (p.a n) ∧
    aff (s.window g n) 0 (T.η (p.a n)) v = (T.σ (p.a n) - T.σ t) / T.speed (p.a n) := by
  rw [h.flow_window, Station.window, theta_window (h.scale n).ne', aff_window (h.scale n).ne',
    add_zero, he]
  obtain ⟨-, hy, hs, hd⟩ := h.transfer hn ht
  exact ⟨hy, hs, (eq_div_iff (h.speed_pos hn).ne').mpr ((mul_comm _ _).trans hd)⟩

lemma Visitor.speed_succ (h : Visitor s g m T) :
    ∀ᶠ n in atTop, theta (s.window g n) 0 (T.η (p.a n)) p.P =
      T.speed (p.a (n + 1)) / T.speed (p.a n) :=
  h.late_seam.mono fun n hn =>
    (h.window (p.a_succ n).symm hn (le_trans hn (h.a_strict (Nat.lt_succ_self n)).le)).2.1

end

namespace Orbit
variable (h : Orbit s g m T z)
include h

lemma rate_lt : theta s.g 0 z p.P < 1 :=
  (h.freq _ h.stay_lim h.null_lim).trans (by norm_num)

variable [Slope.API] [Slope.GeoAPI] [Slope.AffAPI]

lemma ratio_speed : Ratio (T.speed ∘ p.a) (theta s.g 0 z p.P) :=
  ⟨h.late_seam.mono fun _ => h.speed_pos, theta_pos ..,
    (h.stay_lim.lives.tendsto_theta (h.stay_lim.along h.conv) tendsto_const_nhds
      h.orbit tendsto_const_nhds).congr' h.speed_succ⟩

lemma σ_div_speed :
    Tendsto (fun n => T.σ (p.a n) / T.speed (p.a n)) atTop
      (𝓝 (aff s.g 0 z p.P / (1 - theta s.g 0 z p.P))) := by
  apply stolz h.ratio_speed h.rate_lt ((tendsto_nhdsWithin_iff.mp h.limit).1.comp h.a_tendsto)
    (h.stay_lim.lives.aff_pos h.period)
  apply (h.stay_lim.lives.tendsto_aff (h.stay_lim.along h.conv) tendsto_const_nhds
    h.orbit tendsto_const_nhds).congr'
  exact h.late_seam.mono fun n hn =>
    (h.window (p.a_succ n).symm hn (le_trans hn (h.a_strict (Nat.lt_succ_self n)).le)).2.2

variable {l : Filter ℝ} {u : ℝ}

/-- Limits on a final partial window. -/
lemma partial_limit (ph : Phase p l u) :
    Tendsto T.η l (𝓝 (flow s.g 0 z u)) ∧
    Tendsto (fun t => T.speed t / T.speed (p.shift t)) l (𝓝 (theta s.g 0 z u)) ∧
    ∃ a > 0, Tendsto (fun t => T.σ t / T.speed (p.shift t)) l (𝓝 a) := by
  have idx := h.index.mono_left ph.late
  have hl := h.stay_lim.lives.sub ph.mem
  have ha := ((h.stay_lim.along h.conv).sub ph.mem).reindex idx
  have hz := h.orbit.comp idx
  have hw := ((idx.eventually h.late_seam).and (T.late.filter_mono ph.late)).mono
    fun t ht => h.window (p.shift_frac t) ht.1 ht.2
  refine ⟨(hl.tendsto_flow ha tendsto_const_nhds hz ph.tendsto).congr' (hw.mono fun _ => And.left),
    (hl.tendsto_theta ha tendsto_const_nhds hz ph.tendsto).congr' (hw.mono fun _ a => a.2.1), ?_⟩
  refine ⟨_, ?_, ((h.σ_div_speed.comp idx).sub
    (hl.tendsto_aff ha tendsto_const_nhds hz ph.tendsto)).congr' ?_⟩
  · apply sub_pos.mpr
    have le : aff s.g 0 z u ≤ aff s.g 0 z p.P := by
      have um := ph.mem
      rw [uIcc_of_le h.period.le] at um
      rcases um.2.eq_or_lt with rfl' | lt
      · rw [rfl']
      rw [hl.aff_comp h.stay_lim.lives]
      exact le_add_of_nonneg_right (mul_pos (theta_pos ..)
        ((hl.move h.stay_lim.lives).aff_pos lt)).le
    exact le.trans_lt ((lt_div_iff₀ (sub_pos.mpr h.rate_lt)).mpr
      (mul_lt_of_lt_one_right (h.stay_lim.lives.aff_pos h.period) (sub_lt_self _ (theta_pos ..))))
  · filter_upwards [hw] with t ht
    change T.σ (p.shift t) / T.speed (p.shift t) - aff _ _ (T.η (p.a (p.index t))) _ = _
    rw [ht.2.2, sub_div]
    exact sub_sub_cancel _ _

lemma σ_speed_limit (ph : Phase p l u) :
    ∃ c > 0, Tendsto (fun t => T.σ t / T.speed t) l (𝓝 c) := by
  obtain ⟨-, hs, a, ap, ha⟩ := h.partial_limit ph
  refine ⟨_, div_pos ap (theta_pos ..), (ha.div hs (theta_pos ..).ne').congr' ?_⟩
  filter_upwards [((h.index.mono_left ph.late).eventually h.late_seam)] with t ht
  exact div_div_div_cancel_right₀ (h.speed_pos ht).ne' _ _

lemma vel_limit (ph : Phase p l u) :
    ∃ v, Tendsto (fun t => T.σ t • T.v (T.r t)) l (𝓝 v) := by
  obtain ⟨c, -, hc⟩ := h.σ_speed_limit ph
  have cv := (Slope.contDiff_vec (k := 0)).continuous.continuousAt.tendsto
    |>.comp (h.partial_limit ph).1
  refine ⟨_, (hc.smul cv).congr' ?_⟩
  filter_upwards [T.late.filter_mono ph.late] with t ht
  rw [h.vel_eq ht, smul_smul, ← div_eq_mul_inv]
  rfl

lemma speed_bound :
    ∃ C > 0, ∀ᶠ t in atTop, T.σ t * T.v (T.r t) 0 ∈ Icc C⁻¹ C := by
  apply h.bound_pos
  intro l u _ ph
  simpa only [Tail.speed, div_inv_eq_mul] using h.σ_speed_limit ph

lemma vel_bound : ∃ C, ∀ᶠ t in atTop, T.σ t * ‖T.v (T.r t)‖ ≤ C := by
  apply h.bound
  intro l u _ ph
  obtain ⟨v, hv⟩ := h.vel_limit ph
  refine ⟨‖v‖ + 1, ?_⟩
  filter_upwards [hv.norm.eventually (ge_mem_nhds (lt_add_one ‖v‖)), T.late.filter_mono ph.late]
    with t he ht
  rwa [norm_smul, Real.norm_of_nonneg (h.σ_pos ht).le] at he

lemma σ_rate : Tendsto (fun t => Real.log (T.σ t) / p.index t) atTop
    (𝓝 (Real.log (theta s.g 0 z p.P))) := by
  apply h.by_phase
  intro l u _ ph
  have idx := h.index.mono_left ph.late
  exact log_shift (idx.eventually h.ratio_speed.pos) (h.partial_limit ph).2.2
    (tendsto_natCast_atTop_atTop.comp idx) (h.ratio_speed.log_div.comp idx)

omit [Slope.API] [Slope.GeoAPI] [Slope.AffAPI] in
lemma partial_metric (ph : Phase p l u) :
    Coord.TendsMetricAt 2 l (s.window g ∘ p.index) s.g (pos u (flow s.g 0 z u)) :=
  ((h.stay_lim.along h.conv) u ph.mem).reindex (h.index.mono_left ph.late)

end Orbit

open scoped Matrix Matrix.Norms.Elementwise

lemma cov_ne {v : V 4} {G : Mat 4 4} (hv : v 0 = 1) (hg : G.det ≠ 0)
    (hn : -bil G v v = 0) : sp (G *ᵥ v) ≠ 0 := by
  intro he
  have eq := tx_sp (G *ᵥ v)
  rw [he, tx_single_zero] at eq
  rw [neg_eq_zero, bil, ← eq, dotProduct_single, hv, one_mul] at hn
  rw [hn, Pi.single_zero] at eq
  have : v = 0 := by
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg))
    rw [Matrix.mulVec_zero]
    exact eq.symm
  exact zero_ne_one ((congrFun this 0).symm.trans hv)

def Tail.cov (T : Tail) (g : MatField) (t : ℝ) :=
  sp (g (T.x (T.r t)) *ᵥ T.v (T.r t))

section
variable [Slope.API] [Slope.GeoAPI] [Slope.AffAPI]

lemma Orbit.cov (h : Orbit s g m T z) {l : Filter ℝ} {u} (ph : Phase p l u) :
    ∃ x > 0, Tendsto (fun t => ‖T.cov g t‖ / (s.L (p.index t) ^ 2 / T.speed (p.shift t)))
      l (𝓝 x) := by
  obtain ⟨he, hv, -⟩ := h.partial_limit ph
  have hg := h.partial_metric ph
  have x := (contDiff_pos (k := 0)).continuous.tendsto _ |>.comp (ph.tendsto.prodMk_nhds he)
  have v := (contDiff_vec (k := 0)).continuous.tendsto _ |>.comp he
  have ct : Continuous (fun q : Mat 4 4 × V 4 => sp (q.1 *ᵥ q.2)) :=
    continuous_sp.comp (continuous_fst.matrix_mulVec continuous_snd)
  have cv := ((ct.tendsto _).comp ((hg.tends.tendsto_apply x).prodMk_nhds v)).norm
  have bn := (h.stay_lim.lives.sub ph.mem).b_flow
  rw [h.null_lim, zero_mul] at bn
  refine ⟨_, ?_, (cv.div hv (theta_pos ..).ne').congr' ?_⟩
  · exact div_pos (norm_pos_iff.mpr (cov_ne rfl hg.metric.det_ne bn)) (theta_pos ..)
  filter_upwards [T.late.filter_mono ph.late] with t ht
  change ‖sp (Coord.window g (p.shift t) _ (pos (p.frac t) (T.η t)) *ᵥ vec (T.η t))‖ /
    (T.speed t / T.speed (p.shift t)) = _
  rw [Tail.cov, h.vel_eq ht, ← h.pos_eq ht, Coord.window, pos, pos, ← tx_add,
    zero_add, p.shift_frac, Matrix.smul_mulVec, Matrix.mulVec_smul, sp_smul, sp_smul,
    norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
    Real.norm_of_nonneg (inv_nonneg.mpr (h.speed_pos ht).le)]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  have eq (x y z w : ℝ) : x * z * (w * y) = y * z * (w * x) := by ac_rfl
  exact eq _ _ _ _

lemma Orbit.cov_rate (h : Orbit s g m T s.z) :
    Tendsto (fun t => Real.log ‖T.cov g t‖ / t) atTop (𝓝 (-(2 - p.d))) := by
  have ra := (h.ratio_L.pow 2).div h.ratio_speed
  have ht : Tendsto (fun t => Real.log ‖T.cov g t‖ / p.index t) atTop
      (𝓝 (Real.log (p.ρ ^ 2 / s.θ))) := by
    apply h.by_phase
    intro l u _ ph
    have idx := h.index.mono_left ph.late
    exact log_shift (idx.eventually ra.pos) (h.cov ph)
      (tendsto_natCast_atTop_atTop.comp idx) (ra.log_div.comp idx)
  have cv := ht.div h.calendar h.period.ne'
  rw [Real.log_div (pow_pos p.ρ_pos _).ne' h.θ_pos.ne', Real.log_pow,
    Profile.ρ, Real.log_exp, sub_div, h.d_eq, mul_neg, neg_div, mul_div_cancel_right₀ _ h.period.ne',
    Nat.cast_ofNat, neg_sub_neg, ← neg_sub] at cv
  refine cv.congr' ?_
  filter_upwards [h.index.eventually (eventually_gt_atTop 0)] with t ht
  exact div_div_div_cancel_right₀ (Nat.cast_pos.mpr ht).ne' _ _

lemma Orbit.inner (h : Orbit s g m T s.z) (hd : p.D = World.disk) :
    ∃ δ > 0, ∀ᶠ t in atTop, rad (sp (T.x (T.r t))) ≤ World.rim - δ := by
  suffices ∃ C > 0, ∀ᶠ t in atTop,
      (World.rim - rad (T.η t).1) ∈ Icc C⁻¹ C by
    obtain ⟨C, cp, hc⟩ := this
    refine ⟨_, inv_pos.mpr cp, ?_⟩
    filter_upwards [hc] with t ht
    exact le_sub_comm.mp ht.1
  apply h.bound_pos
  intro l u _ ph
  refine ⟨_, ?_, ((continuous_rad.tendsto _).comp (h.partial_limit ph).1.fst_nhds).const_sub _⟩
  let y := (flow s.g 0 s.z u).1
  have hy : World.disk ∈ 𝓝 y :=
    mem_interior_iff_mem_nhds.mp (hd ▸ h.stay.mem u ph.mem)
  have cy : Tendsto (fun r : ℝ => r • y) (𝓝[>] 1) (𝓝 y) := by
    simpa only [one_smul] using
      (show Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul_const y
  obtain ⟨r, hr, he⟩ := (eventually_mem_nhdsWithin.and (cy.eventually hy)).exists
  have rp : 0 < r := zero_lt_one.trans hr
  change rad (r • y) ≤ World.rim at he
  rw [rad_smul, abs_of_pos rp] at he
  exact sub_pos.mpr ((mul_lt_mul_iff_right₀ rp).mp
    (he.trans_lt (lt_mul_of_one_lt_left World.rim_pos hr)))

end

/-! ## Red tracking, including precision -/

open Asymptotics

lemma absorb {d e f r : ℕ → ℝ} {q : ℝ} (qp : 0 ≤ q) (ql : q < 1)
    (dec : ∀ᶠ n in atTop, ‖r (n + 1)‖ ≤ ‖r n‖)
    (pos : ∀ n, 0 ≤ d n) (lim : Tendsto d atTop (𝓝 0))
    (he : e =o[atTop] d) (hf : f =O[atTop] r)
    (step : ∀ᶠ n in atTop, d n ≤ q * d (n + 1) + e n + f n) :
    d =O[atTop] r := by
  let t := (1 - q) / 2
  have tp : 0 < t := half_pos (sub_pos.mpr ql)
  obtain ⟨C, cp, hc⟩ := hf.exists_pos
  have pull : ∀ᶠ n in atTop, C / t * ‖r n‖ < d n → d n ≤ d (n + 1) := by
    filter_upwards [step, he.def tp, hc.bound] with n hs h₁ h₂ lt
    rw [Real.norm_of_nonneg (pos n)] at h₁
    rw [div_mul_eq_mul_div, div_lt_iff₀' tp] at lt
    have he' := (le_abs_self (e n)).trans h₁
    have hf' := ((le_abs_self (f n)).trans h₂).trans_lt lt
    by_contra! h
    have hq := mul_le_mul_of_nonneg_left h.le qp
    dsimp only [t] at he' hf'
    rarith [hs, he', hf', hq]
  refine isBigO_iff.mpr ⟨C / t, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr (dec.and pull)] with n hn
  rw [Real.norm_of_nonneg (pos n)]
  by_contra! ht
  have c := (div_pos cp tp).le
  apply not_le_of_gt ((mul_nonneg c (norm_nonneg _)).trans_lt ht)
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  suffices d n ≤ d k ∧ C / t * ‖r k‖ < d k from this.1
  induction k, hk using Nat.le_induction with
  | base => exact ⟨le_rfl, ht⟩
  | succ k hk ih =>
    have up := (hn k hk).2 ih.2
    exact ⟨ih.1.trans up,
      (mul_le_mul_of_nonneg_left (hn k hk).1 c).trans_lt (ih.2.trans_le up)⟩

section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Squeeze two asymptotic orbits, if their scalar normal variables match.
This is backward contraction with forcing. -/
lemma squeeze {F : ℕ → X → X} {G : ℕ → X → ℝ} {f : X → X} {g : X → ℝ} {z : X}
    (cf : TendsCAt 1 atTop F f z) (cg : TendsCAt 1 atTop G g z)
    (E : X ≃L[ℝ] Y) {q : ℝ} (qp : 0 ≤ q) (ql : q < 1)
    (back : ∀ v, ‖E v‖ ≤ q * ‖E (fderiv ℝ f z v)‖ + ‖fderiv ℝ g z v‖)
    {x y : ℕ → X} (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z))
    {r : ℕ → ℝ} (dec : ∀ᶠ n in atTop, ‖r (n + 1)‖ ≤ ‖r n‖)
    (cx : ∀ᶠ n in atTop, F n (x n) = x (n + 1))
    (cy : (fun n => F n (y n) - y (n + 1)) =O[atTop] r)
    (bd : (fun n => G n (x n) - G n (y n)) =O[atTop] r) :
    (fun n => x n - y n) =O[atTop] r := by
  let d n := ‖E (x n - y n)‖
  have lt := ((E.continuous.tendsto _).comp (hx.sub hy)).norm
  rw [sub_self, map_zero, norm_zero] at lt
  have td : (fun n => x n - y n) =O[atTop] d := by
    refine isBigO_iff.mpr ⟨‖E.symm.toContinuousLinearMap‖, Eventually.of_forall fun n => ?_⟩
    dsimp only [d]
    rw [norm_norm]
    exact (congrArg (‖·‖) (E.symm_apply_apply _)).symm.trans_le
      (E.symm.toContinuousLinearMap.le_opNorm _)
  have e1 := ((E.toContinuousLinearMap.isBigO_comp _ _).trans_isLittleO
    (cf.isLittleO hy hx)).norm_left.const_mul_left q
  have e2 := (cg.isLittleO hy hx).norm_left
  have f1 := ((E.toContinuousLinearMap.isBigO_comp _ _).trans cy).norm_left.const_mul_left q
  refine td.trans (absorb qp ql dec (fun _ => norm_nonneg _) lt
    ((e1.add e2).trans_isBigO td) (f1.add bd.norm_left) ?_)
  filter_upwards [cx] with n hn
  refine (back _).trans ?_
  have a := norm_le_norm_add_norm_sub (E (F n (x n) - F n (y n))) (E (fderiv ℝ f z (x n - y n)))
  have b := norm_le_norm_add_norm_sub (E (x (n + 1) - y (n + 1))) (E (F n (x n) - F n (y n)))
  have c := norm_le_norm_add_norm_sub (G n (x n) - G n (y n)) (fderiv ℝ g z (x n - y n))
  rw [← map_sub] at a b
  have eq : x (n + 1) - y (n + 1) - (F n (x n) - F n (y n)) = F n (y n) - y (n + 1) := by
    rw [hn, sub_sub_sub_cancel_left]
  rw [eq] at b
  dsimp only [d, ContinuousLinearEquiv.coe_coe]
  rarith [mul_le_mul_of_nonneg_left a qp, mul_le_mul_of_nonneg_left b qp, c]

end

namespace Orbit

variable [Slope.API] [Slope.GeoAPI]

lemma track (h : Orbit s g m T s.z) {y : ℕ → Z} (hy : Tendsto y atTop (𝓝 s.z))
    {r : ℕ → ℝ} (dec : ∀ᶠ n in atTop, ‖r (n + 1)‖ ≤ ‖r n‖)
    (cy : (fun n => p.step g n (y n) - y (n + 1)) =O[atTop] r)
    (bd : (fun n => b (s.window g n) 0 (T.η (p.a n)) - b (s.window g n) 0 (y n)) =O[atTop] r) :
    (fun n => T.η (p.a n) - y n) =O[atTop] r := by
  have cg : TendsCAt 1 atTop (fun n => b (s.window g n) 0) (b s.g 0) s.z :=
    ((tendsCAt_const (tendsto_const_nhds (x := 0))).prodMk tendsCAt_id).andThen
      ((tendsCAt_b (h.conv 0 left_mem_uIcc _ h.stay_lim.start)).of_le (by decide))
  obtain ⟨e, A, B, -, ql, df, db⟩ := h.hyperbolic
  have qp := norm_nonneg B.symm.toContinuousLinearMap
  refine squeeze (h.tends_step h.stay_lim) cg e.symm qp ql ?_ h.orbit hy dec h.next cy bd
  intro v
  obtain ⟨w, rfl⟩ := e.surjective v
  rw [e.symm_apply_apply, df, db, e.symm_apply_apply, Prod.norm_def]
  refine max_le (le_add_of_nonneg_left (mul_nonneg qp (norm_nonneg _))) ?_
  apply le_add_of_le_of_nonneg _ (norm_nonneg _)
  refine (congrArg (‖·‖) (B.symm_apply_apply _)).symm.trans_le
    ((B.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ qp))
  rw [Prod.norm_def]
  exact le_max_right _ _

variable {U : Tail}

lemma track_null (h : Orbit s g m T s.z) (k : Orbit s g 0 U s.z)
    {r : ℕ → ℝ} (dec : ∀ᶠ n in atTop, ‖r (n + 1)‖ ≤ ‖r n‖)
    (bd : (fun n => (T.speed (p.a n) / s.L n) ^ 2 * m) =O[atTop] r) :
    (fun n => T.η (p.a n) - U.η (p.a n)) =O[atTop] r := by
  apply h.track k.orbit dec
  · exact IsBigO.of_bound 0 (k.next.mono fun n hn => by
      simp [hn])
  · refine bd.congr' ?_ .rfl
    filter_upwards [h.late_seam, k.late_seam] with n hn kn
    rw [h.mass_window hn, Function.comp_apply, k.mass_window kn, mul_zero, sub_zero]

/-- Two null tips limiting to red are the same tail. -/
lemma same (h : Orbit s g 0 T s.z) (k : Orbit s g 0 U s.z) :
    ∃ c > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), T.x (T.L - s) = U.x (U.L - c * s) ∧
      T.v (T.L - s) = c • U.v (U.L - c * s) := by
  have track := h.track_null k (r := fun _ => 0)
    (Eventually.of_forall fun _ => le_rfl) (by simp only [mul_zero]; exact isBigO_zero ..)
  obtain ⟨C, bd⟩ := isBigO_iff.mp track
  obtain ⟨t, ht, hu, he⟩ : ∃ t ∈ T.dom, t ∈ U.dom ∧ T.η t = U.η t := by
    obtain ⟨n, hn, kn, bn⟩ := (h.late_seam.and (k.late_seam.and bd)).exists
    exact ⟨_, hn, kn, by simpa [sub_eq_zero] using bn⟩
  let c := U.speed t / T.speed t
  have ct : c * T.speed t = U.speed t := div_mul_cancel₀ _ (h.speed_pos ht).ne'
  have cp : 0 < c := div_pos (k.speed_pos hu) (h.speed_pos ht)
  -- Compare σ by passing to the limit.
  have sub {a} (ha : a ∈ T.dom) (ka : a ∈ U.dom) :
      c * (T.σ t - T.σ a) = U.σ t - U.σ a := by
    rw [← (h.transfer ht ha).2.2.2, ← mul_assoc, ct, he, (k.transfer hu ka).2.2.2]
  have eq : c * T.σ t = U.σ t := by
    have l := tendsto_nhds_unique_of_eventuallyEq
      (((tendsto_nhdsWithin_iff.mp h.limit).1.const_sub (T.σ t)).const_mul c)
      ((tendsto_nhdsWithin_iff.mp k.limit).1.const_sub (U.σ t))
      ((T.late.and U.late).mono fun _ ha => sub ha.1 ha.2)
    rwa [sub_zero, sub_zero] at l
  refine ⟨c, cp, ?_⟩
  rw [← h.map, eventually_map]
  filter_upwards [T.late, U.late] with a ha ka
  have ea := sub ha ka
  rw [mul_sub, eq, sub_right_inj] at ea
  have en : T.η a = U.η a := by
    rw [← (h.transfer ht ha).2.1, he, (k.transfer hu ka).2.1]
  have sp : c * T.speed a = U.speed a := by
    rw [← div_mul_cancel₀ (T.speed a) (h.speed_pos ht).ne', ← (h.transfer ht ha).2.2.1,
      he, mul_left_comm, ct, (k.transfer hu ka).2.2.1, div_mul_cancel₀ _ (k.speed_pos hu).ne']
  rw [ea, T.L_sub, U.L_sub, ← h.pos_eq ha, ← k.pos_eq ka,
    h.vel_eq ha, k.vel_eq ka, en, ← sp, smul_smul, mul_inv, mul_inv_cancel_left₀ cp.ne']
  exact ⟨rfl, rfl⟩

end Orbit

open Obs

lemma rr_rate {f : ℕ → ℝ} {r : ℝ} [YearAPI] (h : Ratio f r) (hr : r < 1) :
    f =O[atTop] rr := by
  have step : (fun n => rr (n + 1)) ~[atTop] rr := by
    simpa only [mul_one, add_comm 1] using YearAPI.rr_scale 1 1 Nat.zero_lt_one
  have rp := Eventually.of_forall (f := atTop) rr_pos
  have rate : Ratio rr 1 := ⟨rp, zero_lt_one,
    (isEquivalent_iff_tendsto_one (rp.mono fun _ => ne_of_gt)).mp step⟩
  have t := (h.div rate).tendsto_zero (by rwa [div_one])
  exact isBigO_of_div_tendsto_nhds (rp.mono fun _ hp he => (hp.ne' he).elim) _ t

namespace Orbit

variable [Slope.API] [Slope.GeoAPI] [Slope.AffAPI] (h : Orbit s g m T s.z)
include h

lemma mass_rate (d : 1 < p.d) :
    ∃ r, r < 1 ∧ Ratio (fun n => (T.speed (p.a n) / s.L n) ^ 2) r := by
  refine ⟨_, ?_, (h.ratio_speed.div h.ratio_L).pow 2⟩
  apply pow_lt_one₀ (div_pos h.θ_pos p.ρ_pos).le _ (by decide)
  rw [div_lt_one p.ρ_pos, ← Real.log_lt_log_iff h.θ_pos p.ρ_pos, Profile.ρ, Real.log_exp,
    (div_eq_iff h.period.ne').mp h.d_eq]
  simpa using mul_lt_mul_of_pos_right (neg_lt_neg d) h.period

variable {c : Score} {r : ℕ → ℝ}

lemma precision [YearAPI] (d : 1 < p.d) (score : OnScore s g c r) :
    ((T.η ∘ p.a) - c.center) =O[atTop] rr := by
  apply h.track score.approach
  · refine Eventually.of_forall fun n => ?_
    rw [Real.norm_of_nonneg (rr_pos _).le, Real.norm_of_nonneg (rr_pos _).le]
    exact YearAPI.rr_antitone (Nat.le_succ n)
  · simp_rw [h.step_window]
    exact score.step
  · refine (show (fun n => b (s.window g n) 0 (T.η (p.a n))) =O[atTop] rr from ?_).sub score.null
    obtain ⟨r', lt, ra⟩ := h.mass_rate d
    refine ((rr_rate ra lt).const_mul_left m).congr' ?_ .rfl
    filter_upwards [h.late_seam] with n hn
    rw [h.mass_window hn, mul_comm]

lemma strip [YearAPI] {τ : ℝ → ℝ}
    (d : 1 < p.d) (score : OnScore s g c r) (ht : τ =ᶠ[𝓝[>] 0] T.time) :
    StripRaw p.d p.P τ T.σ T.speed := by
  refine ⟨h.time.congr' ht.symm, ?_, h.limit, h.deriv, ?_, ?_⟩
  · filter_upwards [ht, h.rightInv] with _ he ha using he ▸ ha
  · suffices ∃ C > 0, ∀ᶠ t in atTop, T.speed t / T.σ t ∈ Icc C⁻¹ C by
      obtain ⟨C, cp, hc⟩ := this
      exact ⟨_, inv_pos.mpr cp, _, hc⟩
    apply h.bound_pos
    intro l u _ ph
    obtain ⟨x, xp, hx⟩ := h.σ_speed_limit ph
    exact ⟨_, inv_pos.mpr xp, (hx.inv₀ xp.ne').congr fun _ => inv_div ..⟩
  · have err : (fun n => T.speed (p.a (n + 1)) / T.speed (p.a n) - s.θ) =O[atTop] rr := by
      refine (score.affine _ (h.precision d score)).congr' ?_ .rfl
      filter_upwards [h.speed_succ] with n hn
      rw [Function.comp_apply, hn]
    obtain ⟨x, xp, xl⟩ := exists_between h.θ_pos
    have l := log_error xp (h.ratio_speed.tends.eventually (le_mem_nhds xl))
      (Eventually.of_forall fun _ => xl.le) err
    refine l.congr' ?_ .rfl
    filter_upwards [h.ratio_speed.pos, h.ratio_speed.pos_succ] with n hp hq
    rw [Real.log_div hq.ne' hp.ne', (div_eq_iff h.period.ne').mp h.d_eq, neg_mul, sub_neg_eq_add]
    rfl

end Orbit

lemma lipschitz {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℕ → X → Y} {f : X → Y} {z : X} (cf : TendsCAt 1 atTop F f z)
    {x y : ℕ → X} (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z)) :
    (fun n => F n (x n) - F n (y n)) =O[atTop] (fun n => x n - y n) :=
  ((cf.isLittleO hy hx).isBigO.add ((fderiv ℝ f z).isBigO_comp _ _)).congr
    (fun _ => sub_add_cancel ..) (fun _ => rfl)

/-- Positive sequences with summably close ratios have a positive limiting quotient. -/
lemma positive_limit {f g : ℕ → ℝ} {a : ℝ} (hf : Ratio f a) (hg : Ratio g a)
    {e : ℕ → ℝ} (se : Summable e)
    (err : (fun n => f (n + 1) / f n - g (n + 1) / g n) =O[atTop] e) :
    ∃ x > 0, Tendsto (fun n => f n / g n) atTop (𝓝 x) := by
  obtain ⟨c, cp, cl⟩ := exists_between hf.rate_pos
  have l := log_error cp (hf.tends.eventually (le_mem_nhds cl))
    (hg.tends.eventually (le_mem_nhds cl)) err
  let d n := Real.log (f n) - Real.log (g n)
  have dif : Summable (fun n => d (n + 1) - d n) := by
    obtain ⟨B, bd⟩ := isBigO_iff.mp l
    apply (se.norm.mul_left B).of_norm_bounded_eventually_nat
    filter_upwards [hf.pos, hg.pos, hf.pos_succ, hg.pos_succ, bd] with n fn gn fn' gn' hn
    rw [Real.log_div fn'.ne' fn.ne', Real.log_div gn'.ne' gn.ne', sub_sub_sub_comm] at hn
    exact hn
  have ht := dif.hasSum.tendsto_sum_nat.add_const (d 0)
  simp only [Finset.sum_range_sub, sub_add_cancel] at ht
  refine ⟨_, Real.exp_pos _, ((Real.continuous_exp.tendsto _).comp ht).congr' ?_⟩
  filter_upwards [hf.pos, hg.pos] with n fn gn
  change Real.exp (Real.log _ - Real.log _) = _
  rw [Real.exp_sub, Real.exp_log fn, Real.exp_log gn]

section
variable [Slope.API] [Slope.GeoAPI] [Slope.AffAPI]

/-- Null and timelike red affine speeds stay comparable (even have
a ratio limit). The small normal parameter of the timelike orbit
produces only summable deviations. -/
lemma Orbit.comparable {U : Tail} (h : Orbit s g m T s.z) (k : Orbit s g 0 U s.z)
    (d : 1 < p.d) :
    ∃ c > 0, ∃ C, ∀ᶠ t in atTop, T.speed t / U.speed t ∈ Icc c C := by
  obtain ⟨r, lt, ra⟩ := h.mass_rate d
  let e n := (T.speed (p.a n) / s.L n) ^ 2
  have track : (fun n => T.η (p.a n) - U.η (p.a n)) =O[atTop] e := by
    refine h.track_null k ?_ ?_
    · filter_upwards [ra.tends.eventually (ge_mem_nhds lt), ra.pos, ra.pos_succ] with n hn hp hq
      rw [Real.norm_of_nonneg hq.le, Real.norm_of_nonneg hp.le]
      exact (div_le_one hp).mp hn
    · simpa only [mul_comm m] using (isBigO_refl e atTop).const_mul_left m
  have err : (fun n => T.speed (p.a (n + 1)) / T.speed (p.a n) -
      U.speed (p.a (n + 1)) / U.speed (p.a n)) =O[atTop] e := by
    have cf : TendsCAt 1 atTop (fun n z => theta (s.window g n) 0 z p.P)
        (fun z => theta s.g 0 z p.P) s.z :=
      ((tendsCAt_const (tendsto_const_nhds (x := 0))).prodMk
        (tendsCAt_id.prodMk (tendsCAt_const (tendsto_const_nhds (x := p.P))))).andThen
          (h.stay_lim.lives.tendsCAt_theta (h.stay_lim.along h.conv))
    refine ((lipschitz cf h.orbit k.orbit).trans track).congr' ?_ .rfl
    filter_upwards [h.speed_succ, k.speed_succ] with n hn kn
    rw [← hn, ← kn]
    rfl
  obtain ⟨x, xp, hx⟩ := positive_limit h.ratio_speed k.ratio_speed (ra.summable lt) err
  have cv : Tendsto (fun t => T.speed t / U.speed t) atTop (𝓝 x) := by
    apply h.by_phase
    intro l u _ ph
    have idx := h.index.mono_left ph.late
    have part := (h.partial_limit ph).2.1.div (k.partial_limit ph).2.1 (theta_pos ..).ne'
    have cv := part.mul (hx.comp idx)
    rw [div_self (theta_pos ..).ne', one_mul] at cv
    refine cv.congr' ?_
    filter_upwards [idx.eventually h.ratio_speed.pos, idx.eventually k.ratio_speed.pos]
      with t ht kt
    simp only [Pi.div_apply]
    rw [div_div_div_comm]
    exact div_mul_cancel₀ _ (div_ne_zero ht.ne' kt.ne')
  obtain ⟨c, cp, cl⟩ := exists_between xp
  exact ⟨c, cp, _, cv.eventually (Icc_mem_nhds cl (lt_add_one x))⟩

end

/-! ## Contact growth (null tails) -/

def multiplier (s : Station p) (z : Z) : ℝ :=
  radius (fderiv ℝ s.step z) (contact s.g 0 z)

/-- Log of contact transfer norm from the initial point. -/
def Tail.magn (T : Tail) (g : MatField) (t : ℝ) :=
  Real.log (contactNorm g (T.τ T.a) (T.η (T.τ T.a)) t)

/-- Approximate log scale of a Jacobi transfer up to seam n. -/
def Tail.gain (T : Tail) (s : Station p) (g : MatField) (n : ℕ) : ℝ :=
  Real.log (s.L n) + T.magn g (p.a n)

lemma Tail.start (T : Tail) : T.τ T.a ∈ T.dom := le_refl (T.τ T.a)

lemma contact_le {a t : ℝ} :
    contactNorm g a z t ≤ ‖Dflow g a z t‖ :=
  contactNorm_le (norm_nonneg _) (fun x _ => (Dflow g a z t).le_opNorm x)

/-- Derivative of one step. -/
def winDeriv (T : Tail) (s : Station p) (g : MatField) (n : ℕ) :=
  Dflow (s.window g n) 0 (T.η (p.a n)) p.P

def winNorm (T : Tail) (s : Station p) (g : MatField) (n : ℕ) :=
  normal (s.window g n) 0 (T.η (p.a n))

def operator (T : Tail) (g : MatField) (t : ℝ) :=
  let z := T.η (T.τ T.a)
  (Dflow g (T.τ T.a) z t).comp (contact g (T.τ T.a) z).subtypeL

variable [Slope.GeoAPI]

lemma Visitor.light (h : Visitor s g 0 T) {t} (ht : t ∈ T.dom) : b g t (T.η t) = 0 := by
  rw [h.b_eq ht, mul_zero]

variable [Slope.API] [ContactAPI]

namespace Orbit

variable (h : Orbit s g 0 T z)
include h

omit [Slope.GeoAPI] in
lemma positive : 0 < multiplier s z := by
  let hl := h.stay_lim.lives
  apply radius_pos
  · have hb := hl.Dflow_flow (Lives.refl hl.start)
    rw [Dflow_self] at hb
    apply Function.LeftInverse.injective (g := Dflow s.g p.P (flow s.g 0 z p.P) 0)
    exact fun x => DFunLike.congr_fun hb x
  · rw [finrank_contact (hl.start.of_le (by decide)) h.null_lim]
    decide

omit [Slope.GeoAPI] [Slope.API] in
lemma plane (n : ℕ) : (winNorm T s g n).ker = contact g (p.a n) (T.η (p.a n)) := by
  change contact (Coord.window g (p.a n) (s.L n)) 0 (T.η (p.a n)) = _
  rw [contact_window (h.scale n).ne', add_zero]

lemma cascade : Cascade (operator T g ∘ p.a) (winDeriv T s g) (winNorm T s g)
    (fderiv ℝ s.step z) (normal s.g 0 z) := by
  have hg := (h.conv 0 left_mem_uIcc _ h.stay_lim.start).of_le (show 1 ≤ _ by decide)
  constructor
  · exact h.late_seam.mono fun n hn =>
      (h.transfer T.start hn).1.contactNorm_pos (h.light T.start)
  · filter_upwards [h.late_seam, (tendsto_add_atTop_nat 1).eventually h.late_seam]
      with n hn hs x
    have e := (h.transfer T.start hn).1.Dflow_flow (h.transfer T.start hs).1
    rw [(h.transfer T.start hn).2.1] at e
    rw [winDeriv, Station.window, Dflow_window (h.scale n).ne', add_zero, ← p.a_succ]
    exact (DFunLike.congr_fun e x.val).symm
  · filter_upwards [h.late_seam] with n hn x
    change _ ∈ (winNorm T s g n).ker
    rw [h.plane]
    have mem := (h.transfer T.start hn).1.Dflow_contact (h.light T.start) x.property
    rw [(h.transfer T.start hn).2.1] at mem
    exact mem
  · filter_upwards [h.late_seam] with n hn y hy
    change y ∈ (winNorm T s g n).ker at hy
    rw [h.plane] at hy
    obtain ⟨l, e, -⟩ := h.transfer hn T.start
    have mem := l.Dflow_contact (h.light hn) hy
    have inv := l.Dflow_flow (Lives.refl l.start)
    rw [e] at mem inv
    rw [Dflow_self] at inv
    exact ⟨⟨_, mem⟩, DFunLike.congr_fun inv y⟩
  · exact h.stay_lim.lives.tendsto_Dflow (h.stay_lim.along h.conv)
      tendsto_const_nhds h.orbit tendsto_const_nhds
  · exact tendsto_normal hg tendsto_const_nhds h.orbit
  · intro x hx
    obtain ⟨u, hu, ht⟩ := exists_contact_tendsto hg h.null_lim tendsto_const_nhds
      h.orbit (show x ∈ contact .. from hx)
    exact ⟨u, ht, Eventually.of_forall hu⟩

lemma gain_rate : Tendsto (fun n => T.gain s g n / n) atTop
    (𝓝 (-p.P + Real.log (multiplier s z))) := by
  have ht := h.ratio_L.log_div.add (h.cascade.log_rate h.positive)
  rw [Profile.ρ, Real.log_exp] at ht
  exact ht.congr fun n => (add_div ..).symm

end Orbit

lemma Orbit.gain_error [YearAPI] [Slope.AffAPI] (h : Orbit s g 0 T s.z)
    (d : 1 < p.d) {c : Score} {r : ℕ → ℝ} (score : OnScore s g c r) :
    (fun n => T.gain s g n - ∑ i ∈ Finset.range n, (-p.P + r i)) =O[atTop] totErr := by
  have size : (fun n => Real.log (s.L n) - ∑ _ ∈ Finset.range n, -p.P) =O[atTop] totErr := by
    apply total
    refine score.size.congr (fun n => ?_) (fun _ => rfl)
    rw [Real.log_div (h.scale _).ne' (h.scale _).ne', Finset.sum_range_succ, sub_sub_sub_comm,
      add_sub_cancel_left, sub_neg_eq_add]
  have dim : ∀ᶠ n in atTop, Module.finrank ℝ (winNorm T s g n).ker = 4 := by
    filter_upwards [h.late_seam] with n hn
    rw [h.plane]
    exact finrank_contact ((h.transfer hn hn).1.start.of_le (by decide)) (h.light hn)
  have mag := h.cascade.precision 0 c.diag r dim score.converges score.injective
    score.gap score.rate (score.action _ (h.precision d score))
  refine (size.add mag).congr (fun n => ?_) (fun _ => rfl)
  rw [Finset.sum_add_distrib, Tail.gain, add_sub_add_comm]
  rfl

lemma Visitor.jump (h : Visitor s g 0 T) {t u} (ht : t ∈ T.dom) (hu : u ∈ T.dom) {C : ℝ}
    (cp : 0 < C) (bd : ‖Dflow g t (T.η t) u‖ ≤ C) :
    T.magn g u - T.magn g t ≤ Real.log C := by
  have lt := (h.transfer T.start ht).1
  have lu := (h.transfer T.start hu).1
  have le := lt.contactNorm_mul lu (h.light T.start)
  rw [(h.transfer T.start ht).2.1] at le
  rw [Tail.magn, Tail.magn, sub_le_iff_le_add,
    ← Real.log_mul cp.ne' (lt.contactNorm_pos (h.light T.start)).ne']
  exact Real.log_le_log (lu.contactNorm_pos (h.light T.start)) (le.trans
    (mul_le_mul_of_nonneg_right (contact_le.trans bd) contactNorm_nonneg))

/-- Change in log transfer from a final fraction of a step is bounded. -/
lemma Orbit.final_bound [Slope.AffAPI] (h : Orbit s g 0 T z) :
    ∃ B, ∀ᶠ t in atTop, |T.magn g t - T.magn g (p.shift t)| ≤ B := by
  apply h.bound
  intro l u _ ph
  have idx := h.index.mono_left ph.late
  have stay := h.stay_lim.sub ph.mem
  have hf : Tendsto (fun t => Dflow g (p.shift t) (T.η (p.shift t)) t) l
      (𝓝 (Dflow s.g 0 z u)) := by
    apply (stay.lives.tendsto_Dflow (((h.stay_lim.along h.conv).sub ph.mem).reindex idx)
      tendsto_const_nhds (h.orbit.comp idx) ph.tendsto).congr
    intro t
    change Dflow (Coord.window g (p.shift t) _) _ _ _ = _
    rw [Dflow_window (h.scale _).ne', add_zero, p.shift_frac]
    rfl
  have hb : Tendsto (fun t => Dflow g t (T.η t) (p.shift t)) l
      (𝓝 (Dflow s.g u (flow s.g 0 z u) 0)) := by
    have al := stay.symm.along (fun v hv =>
      h.conv v (uIcc_subset_uIcc_left ph.mem (uIcc_comm u 0 ▸ hv)))
    apply (stay.symm.lives.tendsto_Dflow (al.reindex idx)
      ph.tendsto (h.partial_limit ph).1 tendsto_const_nhds).congr
    intro t
    change Dflow (Coord.window g (p.shift t) _) _ _ _ = _
    rw [Dflow_window (h.scale _).ne', add_zero, p.shift_frac]
  obtain ⟨C, hc⟩ := exists_gt (max ‖Dflow s.g 0 z u‖ ‖Dflow s.g u (flow s.g 0 z u) 0‖)
  obtain ⟨cf, cb⟩ := max_lt_iff.mp hc
  have cp := (norm_nonneg _).trans_lt cf
  refine ⟨Real.log C, ?_⟩
  filter_upwards [hf.norm.eventually (ge_mem_nhds cf), hb.norm.eventually (ge_mem_nhds cb),
    idx.eventually h.late_seam, T.late.filter_mono ph.late] with t f b hs ht
  exact abs_sub_le_iff.mpr ⟨h.jump hs ht cp f, h.jump ht hs cp b⟩

end AJ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter
