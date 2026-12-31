module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.TailAPI
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Force
public import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Direct escapes

If there are no opposite contacts beyond a cut (`Clear`), then outer
distance X is strictly concave in physical time there. It is increasing
if unbounded; conversely nonnegative outer velocity guarantees X and
physical time tending to infinity (`Track.limits`). The main point is
to rule out loss of physical completeness on such increasing tails;
we use both walls, a Lyapunov function and compact recurrence for this.

We develop the outer energy comparisons of §§Euler, Passages:
`Track.E D k` is the comparison quantity
`(X')²/2 - k / X` for constant `k`, notably `H D 0` or `Hstar D`
(the Euler direction value). It is monotone under simple geometric
conditions. With this comparison, we show that if the outer limiting
kinetic energy exceeds the energy (or equals it and is positive), then
the motion eventually stays in the strict sector of D (on D's side
of the Euler ray). See `Estar_euler` and `eventually_sector`.

Also some generalities on eventually monotone quantities and on
positive distances with inverse-square force bound (`Attractive`).
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
open Set Filter Real
open scoped Topology

/-! ## Tail monotonicity -/

namespace Auxiliary

/-- Bounded above near positive infinity. -/
@[expose] def Capped (f : ℝ → ℝ) : Prop :=
  ∃ B, ∀ᶠ t in atTop, f t ≤ B

/-- Eventually monotone. -/
@[expose] def Rising (f : ℝ → ℝ) : Prop :=
  ∃ s, MonotoneOn f (Ici s)

@[expose] def Falling (f : ℝ → ℝ) : Prop :=
  ∃ s, AntitoneOn f (Ici s)

variable {f : ℝ → ℝ}

lemma rise (h : ∀ᶠ t in atTop, ∃ v, HasDerivAt f v t ∧ 0 ≤ v) : Rising f := by
  obtain ⟨s, hs⟩ := eventually_atTop.1 h
  exact ⟨s, mono_deriv ordConnected_Ici hs⟩

lemma fall (h : ∀ᶠ t in atTop, ∃ v, HasDerivAt f v t ∧ v ≤ 0) : Falling f := by
  obtain ⟨s, hs⟩ := rise (f := fun t => -f t) <| h.mono fun t ht =>
    let ⟨_, hd, hv⟩ := ht
    ⟨_, hd.neg, neg_nonneg.mpr hv⟩
  exact ⟨s, fun _ hx _ hy h => neg_le_neg_iff.mp (hs hx hy h)⟩

lemma Rising.lower (h : Rising f) : ∃ B, ∀ᶠ t in atTop, B ≤ f t := by
  obtain ⟨s, hs⟩ := h
  exact ⟨_, (eventually_ge_atTop s).mono fun _ ht => hs self_mem_Ici ht ht⟩

lemma Falling.capped (h : Falling f) : Capped f := by
  obtain ⟨s, hs⟩ := h
  exact ⟨_, (eventually_ge_atTop s).mono fun _ ht => hs self_mem_Ici ht ht⟩

lemma Rising.top (h : Rising f) (hn : ¬ Capped f) : Tendsto f atTop atTop := by
  obtain ⟨s, hs⟩ := h
  refine tendsto_atTop.mpr fun B => ?_
  have hf : ∃ᶠ t in atTop, B ≤ f t :=
    fun h => hn ⟨B, h.mono fun _ h => (not_le.mp h).le⟩
  obtain ⟨t, ht, h⟩ := (hf.and_eventually (eventually_ge_atTop s)).exists
  exact (eventually_ge_atTop t).mono fun _ hu => ht.trans (hs h (h.trans hu) hu)

lemma Rising.limit (h : Rising f) (hb : Capped f) : ∃ L, Tendsto f atTop (𝓝 L) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨B, hb⟩ := hb
  obtain ⟨t, ht⟩ := eventually_atTop.1 (hb.and (eventually_ge_atTop s))
  let R := f '' Ici t
  have hn : R.Nonempty := ⟨_, _, self_mem_Ici, rfl⟩
  have hr : BddAbove R := ⟨B, by rintro _ ⟨u, hu, rfl⟩; exact (ht u hu).1⟩
  refine ⟨sSup R, tendsto_order.2 ⟨fun b h => ?_, fun b h => ?_⟩⟩
  · obtain ⟨_, ⟨u, hu, rfl⟩, hb⟩ := exists_lt_of_lt_csSup hn h
    have hsu := (ht u hu).2
    exact (eventually_ge_atTop u).mono fun _ hv => hb.trans_le (hs hsu (hsu.trans hv) hv)
  · exact (eventually_ge_atTop t).mono fun _ hu => lt_of_le_of_lt (le_csSup hr ⟨_, hu, rfl⟩) h

lemma Falling.limit (h : Falling f) (hb : ∃ B, ∀ᶠ t in atTop, B ≤ f t) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨B, hb⟩ := hb
  obtain ⟨L, hl⟩ := Rising.limit (f := fun t => -f t) ⟨s, hs.neg⟩
    ⟨-B, hb.mono fun _ => neg_le_neg⟩
  exact ⟨_, hl.neg.congr fun _ => neg_neg _⟩

lemma capped_difference {g : ℝ → ℝ} {c : ℝ}
    (h : ∀ᶠ t in atTop, ∃ v w, HasDerivAt f v t ∧ HasDerivAt g w t ∧ v ≤ c * w) :
    Capped (fun t => f t - c * g t) :=
  (fall (h.mono fun _ ⟨_, _, hf, hg, hv⟩ =>
    ⟨_, hf.sub (hg.const_mul c), sub_nonpos.mpr hv⟩)).capped

lemma not_drop {g : ℝ → ℝ} (hg : Tendsto g atTop atTop)
    (hf : ∀ᶠ t in atTop, 0 ≤ f t) {c : ℝ} (hc : c < 0)
    (h : ∀ᶠ t in atTop, ∃ v w, HasDerivAt f v t ∧ HasDerivAt g w t ∧ v ≤ c * w) :
    False := by
  obtain ⟨B, hb⟩ := capped_difference h
  obtain ⟨_, hn, hu, hv⟩ :=
    (hf.and (hb.and (hg.eventually (eventually_gt_atTop (B / -c))))).exists
  est [hc, hn, hu, hv]

end Auxiliary

open Auxiliary
variable {m : Wedge}

/-! ## Inverse-square attraction -/

namespace Track

/-- `f` is an eventually positive distance with physical derivative
`g` and an inverse-square force bound. -/
@[expose] def Attractive (a : Track m) (f g : ℝ → ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ᶠ t in atTop,
    0 < f t ∧ HasDerivAt f (a.τ' t * g t) t ∧
    ∃ v, HasDerivAt g v t ∧ v ≤ -(k / (f t)^2) * a.τ' t

namespace Attractive
variable {a : Track m} {f g : ℝ → ℝ} (h : a.Attractive f g)
include h

lemma falling : Falling g := by
  obtain ⟨k, hk, he⟩ := h
  apply fall
  filter_upwards [he] with t ht
  obtain ⟨hp, -, v, hd, hv⟩ := ht
  exact ⟨v, hd, by est [hv, hk, hp, a.τ'_nonneg t]⟩

private lemma derivative_le {c : ℝ} (hc : ∀ᶠ t in atTop, g t ≤ c) :
    ∀ᶠ t in atTop, ∃ v w, HasDerivAt f v t ∧ HasDerivAt a.τ w t ∧ v ≤ c * w := by
  obtain ⟨_, -, he⟩ := h
  filter_upwards [he, hc] with t ht hc
  exact ⟨_, _, ht.2.1, a.dτ t, by est [hc, a.τ'_nonneg t]⟩

lemma capped (ht : Capped a.τ) : Capped f := by
  obtain ⟨c, hc⟩ := h.falling.capped
  obtain ⟨B, hb⟩ := capped_difference <|
    h.derivative_le (hc.mono fun _ hv => hv.trans (le_max_left c 0))
  obtain ⟨T, ht⟩ := ht
  refine ⟨B + max c 0 * T, ?_⟩
  filter_upwards [hb, ht] with t hb ht
  est [hb, ht]

lemma nonneg (ht : Tendsto a.τ atTop atTop) : ∀ᶠ t in atTop, 0 ≤ g t := by
  obtain ⟨s, hs⟩ := h.falling
  have hf : ∀ᶠ t in atTop, 0 ≤ f t := by
    obtain ⟨_, -, he⟩ := h
    exact he.mono fun _ hu => hu.1.le
  filter_upwards [eventually_ge_atTop s] with t ht'
  by_contra! hn
  exact not_drop ht hf hn (h.derivative_le
    ((eventually_ge_atTop t).mono fun _ hu => hs ht' (ht'.trans hu) hu))

lemma tends (ht : Tendsto a.τ atTop atTop) : Tendsto f atTop atTop := by
  have hg := h.nonneg ht
  obtain ⟨k, hk, he⟩ := h
  have hf : Rising f := rise <| (he.and hg).mono fun t ⟨h, hg⟩ =>
    ⟨_, h.2.1, mul_nonneg (a.τ'_nonneg t) hg⟩
  apply hf.top
  rintro ⟨B, hb⟩
  obtain ⟨_, hu, hv⟩ := (he.and hb).exists
  have hp := hu.1.trans_le hv
  apply not_drop ht hg (show -(k / B^2) < 0 by est [hp, hk])
  filter_upwards [he, hb] with t he hb
  obtain ⟨hf, -, v, hd, hv⟩ := he
  refine ⟨v, _, hd, a.dτ t, hv.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by est [hk, hf, hb])) (a.τ'_nonneg t)

end Attractive

/-! ## Outer concavity -/

variable (a : Track m) {D : Wall} {s t : ℝ}

lemma H_lower (hd : ¬ m.Contact D.other (a.Z t)) :
    m.H D 0 ≤ m.H D (a.Y D t / a.X D t) :=
  (a.pos.strictMonoOn_H D).monotoneOn a.pos.zero_mem_slope (a.ratio_mem hd)
    (a.ratio_mem hd).1

lemma attractive_X (hd : ∀ᶠ t in atTop, ¬ m.Contact D.other (a.Z t)) :
    a.Attractive (a.X D) (a.X' D) := by
  refine ⟨_, a.pos.H_pos D a.pos.zero_mem_slope, ?_⟩
  filter_upwards [hd] with t hd
  have hx := a.X_pos D t
  exact ⟨hx, a.dX D t, _, a.dX' hd, by est [hx, a.H_lower hd, a.τ'_nonneg t]⟩

lemma anti_X' {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ t ∈ I, ¬ m.Contact D.other (a.Z t)) :
    StrictAntiOn (a.X' D) I := by
  have hm : StrictMonoOn (fun t => -a.X' D t) I := by
    refine a.hz.strict_deriv hI fun t ht => ⟨_, (a.dX' (hd t ht)).neg, ?_⟩
    have hp := a.pos.H_pos D (a.ratio_mem (hd t ht))
    have hx := a.X_pos D t
    exact ⟨by est [hp, hx, a.τ'_nonneg t],
      fun hi => by est [hp, hx, a.τ'_pos hi]⟩
  exact fun _ hs _ ht h => neg_lt_neg_iff.mp (hm hs ht h)

lemma anti (hc : m.Clear D a.z t) : StrictAntiOn (a.X' D) (Ioi t) :=
  a.anti_X' ordConnected_Ioi hc

lemma X'_pos (hd : m.Direct D a.z t) (hs : t < s) : 0 < a.X' D s := by
  obtain ⟨u, hu⟩ := exists_gt s
  have hp := (m.X'_nonneg_iff D a.z u a.hρ).mpr (hd.nonneg u (hs.trans hu))
  exact lt_of_le_of_lt hp (a.anti hd.clear hs (hs.trans hu) hu)

lemma mono (hd : m.Direct D a.z t) : StrictMonoOn (a.X D) (Ici t) := by
  have hm : StrictMonoOn (a.X D) (Ioi t) :=
    a.hz.strict_deriv ordConnected_Ioi fun s hs =>
      ⟨_, a.dX D s, mul_nonneg (a.τ'_nonneg s) (a.X'_pos hd hs).le,
        fun hi => mul_pos (a.τ'_pos hi) (a.X'_pos hd hs)⟩
  intro x hx y _ hxy
  obtain ⟨w, hxw, hwy⟩ := exists_between hxy
  have hx : t ≤ x := hx
  have hw := hx.trans_lt hxw
  refine lt_of_le_of_lt ?_ (hm hw (hw.trans hwy) hwy)
  refine le_of_tendsto ((a.dX D x).continuousAt.continuousWithinAt (s := Ioi x)) ?_
  filter_upwards [Ioo_mem_nhdsGT hxw] with u hu
  exact (hm (hx.trans_lt hu.1) hw hu.2).le

lemma τ_rising : Rising a.τ := ⟨0, a.strictMono.monotone.monotoneOn _⟩

lemma direct_of_time (hc : m.Clear D a.z t) (ht : Tendsto a.τ atTop atTop) :
    m.Direct D a.z t := by
  have hf := (a.attractive_X ((eventually_gt_atTop t).mono hc)).nonneg ht
  refine ⟨hc, fun s hs => ?_⟩
  obtain ⟨u, hp, hu⟩ := (hf.and (eventually_gt_atTop s)).exists
  exact (m.X'_nonneg_iff D a.z s a.hρ).mp <|
    hp.trans (a.anti hc hs (hs.trans hu) hu).le

lemma direct_of_unbounded (hc : m.Clear D a.z t)
    (h : ∀ C, ∃ᶠ s in atTop, C < a.X D s) : m.Direct D a.z t := by
  apply a.direct_of_time hc
  refine a.τ_rising.top fun hb => ?_
  obtain ⟨B, hb⟩ := (a.attractive_X ((eventually_gt_atTop t).mono hc)).capped hb
  exact h B (hb.mono fun _ => not_lt.mpr)

/-! ## A Lyapunov quantity for tails with one sign of v -/

@[expose] noncomputable def lyap (a : Track m) (t : ℝ) : ℝ :=
  (a.Z t).v ^ 2 - (a.Z t).q / m.star

lemma dlyap (t : ℝ) :
    HasDerivAt a.lyap ((a.Z t).slow * (a.Z t).v * m.u (a.Z t)) t := by
  have hd := a.hz.hasDerivAt_v t
  rw [field_v] at hd
  refine ((hd.pow 2).sub ((a.hz.hasDerivAt_q t).div_const m.star)).congr_deriv ?_
  unfold Z
  norm_num
  ring

lemma lyap_falling (hv : ∀ᶠ t in atTop, (a.Z t).v ≤ 0) : Falling a.lyap := by
  apply fall
  filter_upwards [hv] with t hv
  exact ⟨_, a.dlyap t, by est [hv, (a.Z t).slow_pos, (a.valid t).u_nonneg]⟩

lemma v_bounded (hv : ∀ᶠ t in atTop, (a.Z t).v ≤ 0)
    (hq : Capped (fun t => |(a.Z t).q|)) :
    Capped (fun t => |(a.Z t).v|) := by
  obtain ⟨B, hb⟩ := (a.lyap_falling hv).capped
  obtain ⟨Q, hq⟩ := hq
  refine ⟨√(B + Q / m.star), ?_⟩
  filter_upwards [hb, hq] with t hb hq
  unfold lyap at hb
  est [hb, hq, a.pos.star_pos]

/-! ## Radius bounds and compact recurrence -/

lemma q_capped (hr : Capped a.R) : Capped (fun t => |(a.Z t).q|) := by
  obtain ⟨B, hb⟩ := hr
  refine ⟨|a.h| * B^2, ?_⟩
  filter_upwards [hb] with t ht
  rw [a.q_eq]
  est [a.R_pos t, ht]

lemma X_le (D : Wall) (t : ℝ) : a.X D t ≤ a.R t ^ 2 := by
  rw [X_eq]
  est [cos_le_one (a.φ D t)]

lemma le_X (D : Wall) (t : ℝ) : a.R t ^ 2 * cos m.alpha ≤ a.X D t := by
  obtain ⟨h, h'⟩ := (a.valid t).ang_mem D
  have hc := cos_le_cos_of_nonneg_of_le_pi h (by est [pi_pos, a.pos.alpha_lt]) h'
  rw [X_eq]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

lemma R_capped (hx : Capped (a.X D)) : Capped a.R := by
  obtain ⟨B, hb⟩ := hx
  refine ⟨√(B / cos m.alpha), ?_⟩
  have hc := a.pos.cos_pos (right_mem_Icc.mpr a.pos.alpha_pos.le)
  filter_upwards [hb] with t ht
  est [ht, a.le_X D t, hc]

lemma R_lower (hd : m.Direct D a.z t) :
    ∃ r, 0 < r ∧ ∀ᶠ s in atTop, r ≤ a.R s := by
  have hx := a.X_pos D t
  refine ⟨√(a.X D t), sqrt_pos_of_pos hx, ?_⟩
  filter_upwards [eventually_gt_atTop t] with s hs
  est [a.mono hd self_mem_Ici hs.le hs, a.X_le D s, a.R_pos s, hx]

/-- If physical time stays bounded but radius stays in a compact
positive interval, then v must be leaving all compacts. -/
lemma leaves (ht : Capped a.τ) (hR : Capped a.R)
    (hr : ∃ r, 0 < r ∧ ∀ᶠ t in atTop, r ≤ a.R t)
    (B : ℝ) : ∀ᶠ t in atTop, B < |(a.Z t).v| := by
  obtain ⟨r, hp, hr⟩ := hr
  obtain ⟨Q, hq⟩ := a.q_capped hR
  have hT {z : State} (hz : m.Valid z) : 0 < m.T z 1 :=
    (m.T_zero z) ▸ hz.strictMono_T zero_lt_one
  obtain ⟨δ, hd, hδ⟩ := (a.pos.compact_valid Q B).exists_forall_le' (f := fun z => m.T z 1)
    (fun _ hz => hz.1.tendsto_T tendsto_const_nhds continuousWithinAt_id tendsto_const_nhds)
    (fun _ hz => hT hz.1)
  obtain ⟨L, hl⟩ := a.τ_rising.limit ht
  have he : Tendsto (fun t => a.τ (t + 1) - a.τ t) atTop (𝓝 0) := by
    rw [← sub_self L]
    exact (hl.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hl
  filter_upwards [hr, hq, he.eventually (gt_mem_nhds (mul_pos (pow_pos hp 3) hd))]
    with t hr hq he
  have hc : a.τ (t + 1) = a.τ t + a.R t ^ 3 * m.T (a.Z t) 1 := a.hz.clock_add _ _ _
  by_contra! hb
  est [hδ (a.Z t) ⟨a.valid t, hq, hb⟩, hr, he, hc, hp, hd]

private lemma P_bound (D : Wall) (t : ℝ) {c d : ℝ}
    (hc : a.X' D t ≤ c) (hd : a.X' D.other t ≤ d) :
    a.P t ≤ (max c 0 + max d 0) / sin m.alpha := by
  have hs (F : Wall) : 0 ≤ sin (a.φ F t) ∧ sin (a.φ F t) ≤ 1 :=
    ⟨a.pos.sin_nonneg ((a.valid t).ang_mem F), sin_le_one _⟩
  apply (le_div_iff₀ a.pos.sin_alpha_pos).mpr
  rw [a.P_sin D]
  exact add_le_add (by est [hc, hs D.other]) (by est [hd, hs D])

lemma v_eq (t : ℝ) : (a.Z t).v = a.R t * a.P t / m.bStar := by
  unfold P
  est [a.R_pos t, a.pos.bStar_pos]

lemma X'_contact (hd : m.Contact D (a.Z t)) : a.X' D t = a.P t :=
  (a.valid t).x'_contact hd _

private lemma v_upper (D : Wall) (hc : Capped (a.X' D))
    (hd : Capped (a.X' D.other)) (hr : Capped a.R) :
    Capped (fun t => (a.Z t).v) := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hd⟩ := hd
  obtain ⟨B, hb⟩ := hr
  let C := (max c 0 + max d 0) / sin m.alpha
  have hC : 0 ≤ C := by est +zeta [a.pos.sin_alpha_pos]
  refine ⟨B * C / m.bStar, ?_⟩
  filter_upwards [hc, hd, hb] with t hc hd hb
  have hp : a.P t ≤ C := a.P_bound D t hc hd
  est [hp, hb, hC, a.v_eq t, a.R_pos t, a.pos.bStar_pos]

/-! ## Limits on escapes -/

lemma tendsto_τ (he : m.Escape D a.z) : Tendsto a.τ atTop atTop := by
  obtain ⟨s, hd⟩ := he
  have hx := a.attractive_X ((eventually_gt_atTop s).mono hd.clear)
  refine a.τ_rising.top fun ht => ?_
  have hR := a.R_capped (hx.capped ht)
  have hv := a.leaves ht hR (a.R_lower hd)
  -- If |v| diverges, eventually there are no D contacts: there
  -- the radial velocity is bounded by the escape condition.
  have hn : ∀ᶠ t in atTop, ¬ m.Contact D (a.Z t) := by
    obtain ⟨B, hb⟩ := hR
    obtain ⟨c, hc⟩ := hx.falling.capped
    filter_upwards [hb, hc, hv (B * c / m.bStar), eventually_gt_atTop s]
      with t hb hc hv hs h
    est [hb, hc, hv, a.X'_pos hd hs, a.X'_contact h, a.v_eq t, a.R_pos t, a.pos.bStar_pos]
  -- Both outer velocities then bounded above, hence v bounded
  -- above. So v must diverge negatively; contradict Lyapunov.
  have hy : a.Attractive (a.X D.other) (a.X' D.other) :=
    a.attractive_X (by rw [Wall.other_other]; exact hn)
  obtain ⟨B, hb⟩ := a.v_upper D hx.falling.capped hy.falling.capped hR
  have hn' : ∀ᶠ t in atTop, (a.Z t).v ≤ 0 := by
    filter_upwards [hb, hv B] with t hb hv
    est [hb, hv]
  obtain ⟨C, hc⟩ := a.v_bounded hn' (a.q_capped hR)
  obtain ⟨_, hc, hv⟩ := (hc.and (hv C)).exists
  exact hv.not_ge hc

lemma limits (he : m.Escape D a.z) : m.EscapesTo D a.ρ a.z := by
  have ht := a.tendsto_τ he
  obtain ⟨s, hd⟩ := he
  have hx := a.attractive_X ((eventually_gt_atTop s).mono hd.clear)
  obtain ⟨L, hl⟩ := hx.falling.limit ⟨0, hx.nonneg ht⟩
  obtain rfl := speed_of_tendsto a.hρ hl
  exact ⟨ge_of_tendsto hl (hx.nonneg ht), ht, hx.tends ht, hl⟩

noncomputable abbrev speed (a : Track m) (D : Wall) := m.speed D a.ρ a.z

lemma speed_nonneg (he : m.Escape D a.z) : 0 ≤ a.speed D := (a.limits he).nonneg

lemma tendsto_X (he : m.Escape D a.z) : Tendsto (a.X D) atTop atTop :=
  (a.limits he).tendsto_X

lemma tendsto_X' (he : m.Escape D a.z) : Tendsto (a.X' D) atTop (𝓝 (a.speed D)) :=
  (a.limits he).tendsto_X'

lemma speed_lt (hd : m.Direct D a.z t) (hs : t < s) : a.speed D < a.X' D s :=
  (a.limits hd.escape).speed_lt (a.anti hd.clear) hs

lemma eventually_speed_lt (he : m.Escape D a.z) :
    ∀ᶠ t in atTop, a.speed D < a.X' D t :=
  let ⟨s, hd⟩ := he
  (eventually_gt_atTop s).mono fun _ => a.speed_lt hd

end Track

@[expose] def Valid.track {z : State} (hz : m.Valid z) : Track m := ⟨z, 1, hz, zero_lt_one⟩

/-! ## Closed condition -/

lemma isClosed_direct (m : Wedge) (D : Wall) :
    IsClosed {p : State × ℝ | m.Valid p.1 ∧ m.Direct D p.1 p.2} := by
  rw [isClosed_iff_forall_filter]
  rintro ⟨z, t⟩ l hl h hlim
  have hZ : Tendsto Prod.fst l (𝓝 z) := continuous_fst.continuousAt.tendsto.mono_left hlim
  have ht : Tendsto Prod.snd l (𝓝 t) := continuous_snd.continuousAt.tendsto.mono_left hlim
  have he : ∀ᶠ p in l, m.Valid p.1 ∧ m.Direct D p.1 p.2 := le_principal_iff.mp h
  have hz := m.isClosed_valid.mem_of_tendsto hZ (he.mono fun _ hp => hp.1)
  have hc : m.Clear D z t := by
    intro s hs hd
    obtain ⟨b, hb, hs⟩ := exists_between hs
    have hp := hZ.eventually (hz.persist_contact hd (Ioi_mem_nhds hs))
    obtain ⟨_, ⟨hv, hd⟩, hb, hp⟩ := (he.and ((ht.eventually (gt_mem_nhds hb)).and hp)).exists
    obtain ⟨u, hu, hc⟩ := hp hv
    exact hd.clear u (hb.trans hu) hc
  refine ⟨hz, hc, fun s hs => ?_⟩
  refine ge_of_tendsto (hz.tendsto_X' zero_lt_one (hc s hs) tendsto_const_nhds hZ
    tendsto_const_nhds tendsto_const_nhds) ?_
  filter_upwards [he, ht.eventually (gt_mem_nhds hs)] with p hp hs
  exact hp.2.nonneg _ hs

/-! ## Sector estimates

The D side is where `φ D ≤ theta D`, equivalently
`Y/X ≤ tan(theta D)`. Here H is bounded above by its Euler value
and K below by its (positive) Euler value.
-/

@[expose] noncomputable def Hstar (m : Wedge) (D : Wall) : ℝ :=
  m.H D (tan (m.theta D))

lemma Pos.Hstar_eq (hm : m.Pos) (D : Wall) :
    m.Hstar D = m.star * cos (m.theta D) ^ 3 :=
  hm.H_euler D

lemma Pos.Hstar_pos (hm : m.Pos) (D : Wall) : 0 < m.Hstar D := by
  rw [hm.Hstar_eq]
  exact mul_pos hm.star_pos (pow_pos (hm.cos_theta_pos D) _)

lemma Pos.cos_theta_sq_lt (hm : m.Pos) (D : Wall) : cos (m.theta D) ^ 2 < 1 := by
  est [sin_sq_add_cos_sq (m.theta D), hm.sin_theta_pos D]

lemma Pos.euler_slope_mem (hm : m.Pos) (D : Wall) :
    tan (m.theta D) ∈ Ico 0 (tan m.alpha) :=
  Ioo_subset_Ico_self (hm.tan_mem (hm.theta_mem D))

lemma Contact.not_other_side {D : Wall} {z : State}
    (hd : m.Contact D.other z) (hm : m.Pos) :
    m.theta D < m.ang D z.theta := by
  unfold Contact at hd
  rw [ang_other, sub_eq_zero] at hd
  rw [← hd]
  exact hm.theta_lt D

namespace Track
variable (a : Track m) {D : Wall} {t : ℝ}

lemma clear_of_side (hs : a.φ D t ≤ m.theta D) : ¬ m.Contact D.other (a.Z t) :=
  fun hd => (hd.not_other_side a.pos).not_ge hs

lemma ratio_le (D : Wall) (t : ℝ) :
    a.Y D t / a.X D t ≤ tan (m.theta D) ↔ a.φ D t ≤ m.theta D := by
  rw [ratio]
  exact a.pos.tan_strictMonoOn.le_iff_le ((a.valid t).ang_mem D)
    (Ioo_subset_Icc_self (a.pos.theta_mem D))

lemma ratio_lt (D : Wall) (t : ℝ) :
    a.Y D t / a.X D t < tan (m.theta D) ↔ a.φ D t < m.theta D := by
  rw [ratio]
  exact a.pos.tan_strictMonoOn.lt_iff_lt ((a.valid t).ang_mem D)
    (Ioo_subset_Icc_self (a.pos.theta_mem D))

lemma H_le (hs : a.φ D t ≤ m.theta D) :
    m.H D (a.Y D t / a.X D t) ≤ m.Hstar D :=
  (a.pos.strictMonoOn_H D).monotoneOn (a.ratio_mem (a.clear_of_side hs))
    (a.pos.euler_slope_mem D) ((a.ratio_le D t).mpr hs)

lemma K_lower (hs : a.φ D t ≤ m.theta D) :
    m.K D (tan (m.theta D)) ≤ m.K D (a.Y D t / a.X D t) :=
  (a.pos.strictAntiOn_K D).antitoneOn (a.ratio_mem (a.clear_of_side hs))
    (a.pos.euler_slope_mem D) ((a.ratio_le D t).mpr hs)

lemma attractive_Y (hs : ∀ᶠ t in atTop, a.φ D t ≤ m.theta D)
    (hi : ∀ᶠ t in atTop, m.Interior (a.Z t)) :
    a.Attractive (a.Y D) (a.Y' D) := by
  refine ⟨_, a.pos.K_euler_pos D, ?_⟩
  filter_upwards [hs, hi] with t hs hi
  have hy := a.Y_pos (hi.not_contact D)
  exact ⟨hy, a.dY D t, _, a.dY' D hi, by est [hy, a.K_lower hs, a.τ'_nonneg t]⟩

/-! ## Potential -/

@[expose] noncomputable section
def U (t : ℝ) := m.V (a.Z t).theta / a.R t ^ 2

def far (D : Wall) (t : ℝ) := m.F D (a.Y D t / a.X D t) / a.X D t
end

lemma kinetic (D : Wall) (hi : m.Interior (a.Z t)) :
    (a.X' D t ^ 2 + a.Y' D t ^ 2) / 2 = a.h + a.U t :=
  a.hz.energy_V a.hρ D hi

lemma energy (D : Wall) (hi : m.Interior (a.Z t)) :
    (a.X' D t ^ 2 + a.Y' D t ^ 2) / 2 = a.h + m.K0 D / a.Y D t + a.far D t :=
  a.hz.energy_XY a.hρ D hi

lemma U_eq (D : Wall) (hi : m.Interior (a.Z t)) :
    a.U t = m.K0 D / a.Y D t + a.far D t :=
  add_left_cancel (((a.kinetic D hi).symm.trans (a.energy D hi)).trans (add_assoc _ _ _))

lemma far_bounds (hs : a.φ D t ≤ m.theta D) :
    0 < a.far D t ∧ a.far D t ≤ m.F D (tan (m.theta D)) / a.X D t :=
  have hr := a.ratio_mem (a.clear_of_side hs)
  ⟨div_pos (a.pos.F_pos D hr) (a.X_pos ..),
    div_le_div_of_nonneg_right
      ((a.pos.strictMonoOn_F D).monotoneOn hr (a.pos.euler_slope_mem D)
        ((a.ratio_le D t).mpr hs)) (a.X_pos ..).le⟩

lemma far_tendsto (hs : ∀ᶠ t in atTop, a.φ D t ≤ m.theta D)
    (hx : Tendsto (a.X D) atTop atTop) :
    Tendsto (a.far D) atTop (𝓝 0) :=
  squeeze_zero' (hs.mono fun _ h => (a.far_bounds h).1.le)
    (hs.mono fun _ h => (a.far_bounds h).2) (tendsto_const_nhds.div_atTop hx)

lemma U_pos (hi : m.Interior (a.Z t)) : 0 < a.U t :=
  div_pos (a.pos.V_pos hi) (pow_pos (a.R_pos t) _)

lemma Hstar_le (hs : a.φ D t ≤ m.theta D) (hi : m.Interior (a.Z t)) :
    m.Hstar D / a.X D t ≤ cos (m.theta D) ^ 2 * a.U t := by
  have hφ : a.φ D t ∈ Icc 0 m.alpha := (a.valid t).ang_mem D
  have hc := cos_le_cos_of_nonneg_of_le_pi hφ.1
    (by est [a.pos.theta_lt D, a.pos.alpha_lt, pi_pos]) hs
  apply (div_le_iff₀ (a.X_pos ..)).mpr
  rw [a.pos.Hstar_eq, X_eq, U]
  have hr := a.R_pos t
  field_simp
  est [a.pos.star_le hi, hc, a.pos.star_pos, a.pos.cos_theta_pos D]

lemma Hstar_lt (hs : a.φ D t ≤ m.theta D) (hi : m.Interior (a.Z t)) :
    m.Hstar D / a.X D t < a.U t := by
  est [a.Hstar_le hs hi, a.pos.cos_theta_sq_lt D, a.U_pos hi]

lemma theta_euler (he : a.φ D t = m.theta D) : (a.Z t).theta = m.theta .A := by
  unfold φ at he
  rw [← m.ang_theta D] at he
  exact (m.ang_ang D _).symm.trans ((congrArg (m.ang D) he).trans (m.ang_ang D _))

lemma interior_euler (he : a.φ D t = m.theta D) : m.Interior (a.Z t) := by
  rw [Interior, a.theta_euler he]
  exact a.pos.theta_mem _

lemma U_euler (he : a.φ D t = m.theta D) : a.U t = m.star / a.R t ^ 2 := by
  rw [U, a.theta_euler he]
  rfl

lemma Hstar_euler (he : a.φ D t = m.theta D) :
    m.Hstar D / a.X D t = cos (m.theta D) ^ 2 * a.U t := by
  rw [X_eq, he, a.U_euler he, a.pos.Hstar_eq]
  have hr := a.R_pos t
  have hc := a.pos.cos_theta_pos D
  field_simp

/-! ## Outer energy comparisons -/

@[expose] noncomputable def E (D : Wall) (k t : ℝ) :=
  a.X' D t ^ 2 / 2 - k / a.X D t

lemma E_tendsto (he : m.Escape D a.z) (k : ℝ) :
    Tendsto (a.E D k) atTop (𝓝 (a.speed D ^ 2 / 2)) := by
  rw [← sub_zero (a.speed D ^ 2 / 2)]
  exact (((a.tendsto_X' he).pow 2).div_const 2).sub (tendsto_const_nhds.div_atTop (a.tendsto_X he))

lemma dE (k : ℝ) (hd : ¬ m.Contact D.other (a.Z t)) :
    HasDerivAt (a.E D k)
      (a.τ' t * a.X' D t * (k - m.H D (a.Y D t / a.X D t)) / a.X D t ^ 2) t := by
  have hx := a.X_pos D t
  refine ((((a.dX' hd).pow 2).div_const 2).sub
    ((hasDerivAt_const t k).div (a.dX D t) hx.ne')).congr_deriv ?_
  norm_num
  ring

lemma mono_Estar {I : Set ℝ} (hI : I.OrdConnected)
    (hs : ∀ t ∈ I, a.φ D t ≤ m.theta D) (hv : ∀ t ∈ I, 0 ≤ a.X' D t) :
    MonotoneOn (a.E D (m.Hstar D)) I := by
  refine mono_deriv hI fun t ht => ⟨_, a.dE _ (a.clear_of_side (hs t ht)), ?_⟩
  exact div_nonneg (mul_nonneg (mul_nonneg (a.τ'_nonneg _) (hv t ht))
    (sub_nonneg.mpr (a.H_le (hs t ht)))) (sq_nonneg _)

lemma mono_E0 {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ∀ t ∈ I, ¬ m.Contact D.other (a.Z t)) (hv : ∀ t ∈ I, a.X' D t ≤ 0) :
    MonotoneOn (a.E D (m.H D 0)) I := by
  refine mono_deriv hI fun t ht => ⟨_, a.dE _ (hc t ht), ?_⟩
  est [a.τ'_nonneg t, hv t ht, a.X_pos D t, a.H_lower (hc t ht)]

lemma anti_E0 {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ∀ t ∈ I, ¬ m.Contact D.other (a.Z t)) (hv : ∀ t ∈ I, 0 ≤ a.X' D t) :
    AntitoneOn (a.E D (m.H D 0)) I := by
  have h : MonotoneOn (fun t => -a.E D (m.H D 0) t) I := by
    refine mono_deriv hI fun t ht => ⟨_, (a.dE _ (hc t ht)).neg, ?_⟩
    est [a.τ'_nonneg t, hv t ht, a.X_pos D t, a.H_lower (hc t ht)]
  exact fun _ hx _ hy hxy => neg_le_neg_iff.mp (h hx hy hxy)

lemma E0_lower (hd : m.Direct D a.z t) {s : ℝ} (hs : t < s) :
    a.speed D ^ 2 / 2 ≤ a.E D (m.H D 0) s := by
  have ha := a.anti_E0 ordConnected_Ioi hd.clear (fun _ ht => (a.X'_pos hd ht).le)
  exact le_of_tendsto (a.E_tendsto hd.escape _)
    ((eventually_ge_atTop s).mono fun _ hu => ha hs (hs.trans_le hu) hu)

lemma Estar_upper (he : m.Escape D a.z)
    (hs : ∀ s ≥ t, a.φ D s ≤ m.theta D) (hv : ∀ s ≥ t, 0 ≤ a.X' D s) :
    a.E D (m.Hstar D) t ≤ a.speed D ^ 2 / 2 :=
  ge_of_tendsto (a.E_tendsto he _) <| (eventually_ge_atTop t).mono fun _ hu =>
    a.mono_Estar ordConnected_Ici hs hv self_mem_Ici hu hu

/-- At Euler, with motion towards the opposite wall,
outer energy has a geometric upper bound. -/
lemma Estar_euler (he : a.φ D t = m.theta D)
    (hd : 0 ≤ a.φ' D t) (hv : 0 ≤ a.X' D t) :
    a.E D (m.Hstar D) t ≤ cos (m.theta D) ^ 2 * a.h := by
  have hi := a.interior_euler he
  have hj : 0 ≤ a.J D t := by
    est [a.angular D t, a.τ'_pos hi, hd]
  have hx : a.X' D t ≤ a.P t * cos (m.theta D) := by
    rw [X'_eq, he]
    est [hj, a.pos.sin_theta_pos D]
  have h₁ := sq_le_sq₀ hv (hv.trans hx) |>.mpr hx
  have h₂ : a.P t ^ 2 / 2 ≤ a.h + a.U t := by
    est [a.velocity_sq D t, a.kinetic D hi]
  rw [E, a.Hstar_euler he]
  est [h₁, h₂]

end Track

/-! ## Eventual sector of escape -/

namespace Track
variable (a : Track m) {D : Wall}

lemma ratio_clock {f g : ℝ → ℝ} {L : ℝ} (ht : Tendsto a.τ atTop atTop)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (a.τ' t * g t) t)
    (hg : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun t => f t / a.τ t) atTop (𝓝 L) := by
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, h⟩ := exists_between hx
    have hm : Rising (fun t => f t - y * a.τ t) := by
      apply rise
      filter_upwards [hd, hg.eventually (lt_mem_nhds h)] with t hd hg
      exact ⟨_, hd.sub ((a.dτ t).const_mul y), by est [hg, a.τ'_nonneg t]⟩
    obtain ⟨B, hb⟩ := hm.lower
    filter_upwards [hb, ht.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_gt_atTop (-B / (y - x)))] with t hb hp h
    est [hy, hb, hp, h]
  · obtain ⟨y, h, hy⟩ := exists_between hx
    have hm : Capped (fun t => f t - y * a.τ t) := by
      apply capped_difference
      filter_upwards [hd, hg.eventually (gt_mem_nhds h)] with t hd hg
      exact ⟨_, _, hd, a.dτ t, by est [hg, a.τ'_nonneg t]⟩
    obtain ⟨B, hb⟩ := hm
    filter_upwards [hb, ht.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_gt_atTop (B / (x - y)))] with t hb hp h
    est [hy, hb, hp, h]

lemma ratio_X {f g : ℝ → ℝ} {L : ℝ} (he : m.Escape D a.z) (hp : 0 < a.speed D)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (a.τ' t * g t) t)
    (hg : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun t => f t / a.X D t) atTop (𝓝 (L / a.speed D)) := by
  have ht := a.tendsto_τ he
  have hx := a.ratio_clock ht (Eventually.of_forall (a.dX D)) (a.tendsto_X' he)
  refine ((a.ratio_clock ht hd hg).div hx hp.ne').congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t hp
  exact div_div_div_cancel_right₀ hp.ne' _ _

lemma tendsto_U {F : Wall} (ht : Tendsto a.τ atTop atTop)
    (hs : ∀ᶠ t in atTop, a.φ F t ≤ m.theta F)
    (hi : ∀ᶠ t in atTop, m.Interior (a.Z t)) :
    Tendsto a.U atTop (𝓝 0) := by
  have hx := (a.attractive_X (hs.mono fun _ => a.clear_of_side)).tends ht
  have hy := (a.attractive_Y hs hi).tends ht
  rw [← add_zero (0 : ℝ)]
  exact ((tendsto_const_nhds.div_atTop hy).add (a.far_tendsto hs hx)).congr'
    (hi.mono fun _ h => (a.U_eq F h).symm)

lemma free_motion (he : m.Escape D a.z) (hb : 2 * a.h ≤ a.speed D ^ 2)
    (hi : ∀ᶠ t in atTop, m.Interior (a.Z t)) (hu : Tendsto a.U atTop (𝓝 0)) :
    a.speed D ^ 2 = 2 * a.h ∧ Tendsto (a.Y' D) atTop (𝓝 0) := by
  have h : Tendsto (fun t => a.Y' D t ^ 2) atTop (𝓝 (2 * a.h - a.speed D ^ 2)) := by
    rw [← add_zero a.h]
    exact (((hu.const_add a.h).const_mul 2).sub ((a.tendsto_X' he).pow 2)).congr'
      (hi.mono fun _ h => by dsimp; est [a.kinetic D h])
  have hz := ge_of_tendsto h (Eventually.of_forall fun _ => sq_nonneg _)
  have h0 := le_antisymm (sub_nonneg.mp hz) hb
  rw [h0, sub_self] at h
  refine ⟨h0, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  rw [← Real.sqrt_zero]
  exact h.sqrt.congr fun _ => sqrt_sq_eq_abs _

lemma ratio_zero (he : m.Escape D a.z) (hp : 0 < a.speed D)
    (hy : Tendsto (a.Y' D) atTop (𝓝 0)) :
    Tendsto (fun t => a.Y D t / a.X D t) atTop (𝓝 0) := by
  rw [← zero_div (a.speed D)]
  exact a.ratio_X he hp (Eventually.of_forall (a.dY D)) hy

end Track

namespace Auxiliary
variable {s t : ℝ}

/-- First failure of an open condition. -/
lemma first_fail {P : ℝ → Prop} (hop : IsOpen {x | P x}) (hst : s ≤ t)
    (hs : P s) (ht : ¬ P t) :
    ∃ x ∈ Ioc s t, ¬ P x ∧ ∀ u ∈ Ico s x, P u := by
  obtain ⟨x, ⟨⟨h, h'⟩, hn⟩, hm⟩ := (isCompact_Icc.inter_right hop.isClosed_compl).exists_isLeast
    ⟨t, right_mem_Icc.mpr hst, ht⟩
  refine ⟨x, ⟨h.lt_of_ne (by rintro rfl; exact hn hs), h'⟩, hn, fun u hu => ?_⟩
  by_contra hf
  exact hu.2.not_ge (hm ⟨⟨hu.1, hu.2.le.trans h'⟩, hf⟩)

lemma boundary {f : ℝ → ℝ} {c : ℝ} (h : s < t)
    (hf : ContinuousAt f t) (hl : ∀ u ∈ Ico s t, f u < c) :
    f t ≤ c := by
  refine le_of_tendsto (hf.continuousWithinAt (s := Iio t)) ?_
  filter_upwards [Ico_mem_nhdsLT h] with u hu
  exact (hl u hu).le

lemma boundary_deriv {f : ℝ → ℝ} {v : ℝ} (h : s < t)
    (hd : HasDerivAt f v t) (hl : ∀ u ∈ Ico s t, f u ≤ f t) :
    0 ≤ v := by
  by_contra! hv
  obtain ⟨u, hu, he⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT h)).and
    (left_lt hd.neg (neg_pos.mpr hv))).exists
  exact (hl u hu).not_gt (neg_lt_neg_iff.mp he)

end Auxiliary

namespace Track
variable (a : Track m) {D : Wall} {s t : ℝ}

lemma continuous_φ (D : Wall) : Continuous (a.φ D) :=
  continuous_iff_continuousAt.mpr fun t => (a.dφ D t).continuousAt

lemma first_euler (hst : s ≤ t) (hs : a.φ D s < m.theta D) (ht : m.theta D ≤ a.φ D t) :
    ∃ x ∈ Ioc s t, a.φ D x = m.theta D ∧ 0 ≤ a.φ' D x ∧
      ∀ u ∈ Ico s x, a.φ D u < m.theta D := by
  obtain ⟨x, hx, hn, hl⟩ := first_fail (P := fun t => a.φ D t < m.theta D)
    (isOpen_lt (a.continuous_φ D) continuous_const) hst hs ht.not_gt
  have he := le_antisymm (boundary hx.1 (a.dφ D x).continuousAt hl) (not_lt.mp hn)
  exact ⟨x, hx, he, boundary_deriv hx.1 (a.dφ D x)
    (fun u hu => (hl u hu).le.trans he.ge), hl⟩

lemma interior_opposite (hf : m.theta D ≤ a.φ D t)
    (hn : ¬ m.Contact D.other (a.Z t)) :
    m.Interior (a.Z t) :=
  (a.valid t).interior ((a.pos.theta_pos D).trans_le hf).ne' hn

lemma φ_other_le (D : Wall) (t : ℝ) :
    a.φ D.other t ≤ m.theta D.other ↔ m.theta D ≤ a.φ D t := by
  unfold φ
  rw [ang_other, theta_other, sub_le_sub_iff_left]

lemma eventually_sector (he : m.Escape D a.z)
    (hb : 2 * a.h ≤ a.speed D ^ 2)
    (hp : a.speed D ^ 2 = 2 * a.h → 0 < a.speed D) :
    ∀ᶠ t in atTop, a.φ D t < m.theta D := by
  -- A permanent opposite sector gives collisionless free motion.
  obtain ⟨t, hd⟩ := he
  have hf : ∃ᶠ t in atTop, a.φ D t < m.theta D := by
    intro hn
    have hi := (hn.and (eventually_gt_atTop t)).mono fun x hx =>
      a.interior_opposite (not_lt.mp hx.1) (hd.clear x hx.2)
    have hs := hn.mono fun x hx => (a.φ_other_le D x).mpr (not_lt.mp hx)
    obtain ⟨hq, hy⟩ := a.free_motion hd.escape hb hi (a.tendsto_U (a.tendsto_τ hd.escape) hs hi)
    obtain ⟨x, hx, hl⟩ := (hn.and ((a.ratio_zero hd.escape (hp hq) hy).eventually
      (gt_mem_nhds (a.pos.tan_theta_pos D)))).exists
    exact hx ((a.ratio_lt D x).mp hl)
  -- Too much outer energy for a crossing out of the sector.
  have hg : cos (m.theta D) ^ 2 * a.h < a.speed D ^ 2 / 2 := by
    rcases hb.eq_or_lt with h | h
    · est [h, hp h.symm, a.pos.cos_theta_sq_lt D]
    · est [h, a.pos.cos_theta_pos D, a.pos.cos_theta_sq_lt D]
  obtain ⟨u, hu⟩ := eventually_atTop.1 <|
    ((a.E_tendsto hd.escape (m.Hstar D)).eventually (lt_mem_nhds hg)).and
      (eventually_gt_atTop t)
  obtain ⟨s, hs, hsu⟩ := (hf.and_eventually (eventually_ge_atTop u)).exists
  filter_upwards [eventually_ge_atTop s] with y hy
  by_contra! hn
  obtain ⟨x, hx, he, hv, -⟩ := a.first_euler hy hs hn
  obtain ⟨hl, h⟩ := hu x (hsu.trans hx.1.le)
  exact hl.not_ge (a.Estar_euler he hv (a.X'_pos hd h).le)

end Track
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
