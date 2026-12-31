module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Send
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame

/-!
# Planning at the center

ADc3, ADj. Here we start the lower (regular) construction. Use horizontal
coordinates x in core units; prior to updating the exterior, send a quiet
trial. Get a plan:

* a ready desk (so a new exterior);
* data at the center agreeing with that exterior, in both orientations;
* this center can reach a terminal slice (i.e., in the past orientation
  it gives the entry data of the returning piece).

We retain agreement with the old exterior on fixed annuli. We can thus use
the plan to send any other regular trials for that same seed. They all have
this same prescription of data at entry (with the appropriate orientation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Ultra
open scoped ContDiff Real Topology Matrix.Norms.Elementwise

/-! ## Dropping orders -/

lemma TracksAt.of_le [Request] [Design] [Scene] {k k' : ℕ∞ω}
    {d : Hy Data} {d₀ x} (h : TracksAt k d d₀ x) (hk : k' ≤ k) : TracksAt k' d d₀ x :=
  ⟨h.tends.of_le hk,
    h.regular.mono fun z hz => by let : UIdx := z.1; exact ⟨hz.1.of_le hk, hz.2⟩⟩

/-! ## Scales -/

section

variable [Request] [Design]

lemma rad_lt_wr [Moment] {x : V 3} :
    rad x < wr ↔ m * rad x < π / 2 := by
  rw [wr, lt_div_iff₀ m_pos, mul_comm]

private lemma m_gap [Moment] : m ≤ r0 * d := by
  have h : S 500 + 1 ≤ S 800 :=
    (Slot.lt_step _).trans_le (S_step (by decide) (by decide) (by decide))
  have h' : (S 500 : ℝ) + 1 ≤ (S 800 : ℝ) := by exact_mod_cast h
  calc
    m ≤ d ^ ((S 500 : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le h'
    _ = r0 * d := by rw [Real.rpow_add_one d_pos.ne', r0]

section
variable [Scene]

private lemma small_d : Tendsto (fun i => letI : UIdx := i; d) uf (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := d_small.little (half_pos hε)
  refine Filter.Eventually.mono h fun i hi => ?_
  let : UIdx := i
  simpa only [Real.dist_eq, sub_zero] using
    hi.trans_lt (by rw [abs_one, mul_one]; exact half_lt_self hε)

lemma small_m : Tendsto (fun i => letI : UIdx := i; m) uf (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small_d
    (fun i => by let : UIdx := i; exact m_pos.le)
    (fun i => by let : UIdx := i; exact ((m_lt_M.trans M_lt_h).trans h_lt_d).le)

lemma ev_lt_wr (c : ℝ) : Ev (c < wr) := by
  have h : Ev (c * m < π / 2) :=
    (small_m.const_mul c).eventually (gt_mem_nhds (by rw [mul_zero]; positivity))
  exact h.mono ((lt_div_iff₀ m_pos).mpr)

private lemma ev_mul_m_le (c : ℝ) : Ev (m * c ≤ 500 * r0) := by
  have h : Ev (d * |c| < 500) :=
    (small_d.mul_const |c|).eventually (gt_mem_nhds (by rw [zero_mul]; norm_num))
  exact h.mono fun hi =>
    calc
      _ ≤ (r0 * d) * |c| :=
        (mul_le_mul_of_nonneg_left (le_abs_self c) m_pos.le).trans
          (mul_le_mul_of_nonneg_right m_gap (abs_nonneg _))
      _ ≤ _ := by
        rw [mul_assoc, mul_comm (500 : ℝ)]
        exact mul_le_mul_of_nonneg_left hi.le r0_pos.le

end

/-! ## Exterior at the inlet -/

section

variable [Moment]
open Canvas

private def ExteriorAt (g : Rep) (x : V 3) : Prop :=
  Valid 1 ∞ g (m • tx 0 x)

private def coreMetric (g : Rep) : Rep :=
  phys m (dilate m g)

variable {g y : Rep} {x : V 3}

private lemma exterior_phys [Canvas.API] (hg : ExteriorAt g x) (hx : rad x < wr) :
    Coord.IsMetricAt ∞ (coreMetric g) (tx 0 x) ∧ Sliced (coreMetric g (tx 0 x)) ∧
      Coord.ricci (coreMetric g) (tx 0 x) = (-3 * m ^ 2) • coreMetric g (tx 0 x) := by
  have hv : Valid m ∞ (dilate m g) (tx 0 x) := by
    simpa only [one_mul] using API.valid_dilate m_pos hg
  have hint : m * rad (sp (tx 0 x)) < π / 2 := by rw [sp_tx]; exact rad_lt_wr.mp hx
  obtain ⟨hc, hs⟩ := API.phys_regular hv.toBasic hint
  exact ⟨⟨hc, hv.near_sliced.mono fun _ h => h.isSymm.smul _, hs.det_ne⟩, hs, hv.ricci hint⟩

private lemma base_regular [SecondAPI] [Canvas.API] (hg : ExteriorAt g x) (hx : rad x < wr) :
    ContDiffAt ℝ ∞ (base g) x ∧ (base g).VacAtΛ (-3 * m ^ 2) x := by
  obtain ⟨hc, hs, hr⟩ := exterior_phys hg hx
  exact ⟨Coord.contDiffAt_sliceData (hc.of_le (by simp)) hs,
    Coord.vacAtΛ_sliceData (hc.of_le (by decide)) hs hr⟩

private lemma base_reverse [SecondAPI] [Canvas.API] (hg : ExteriorAt g x) (hx : rad x < wr) :
    base (rev g) x = (base g).flipK x := by
  have he : coreMetric (rev g) = Coord.pullback timeFlip (coreMetric g) := by
    rw [coreMetric, dilate_rev, phys_rev]
    funext p
    rw [rev, Coord.pullback, API.jacmat_timeFlip]
    rfl
  obtain ⟨hc, hs, _⟩ := exterior_phys hg hx
  have hf : ContDiffAt ℝ 2 timeFlip (tx 0 x) :=
    API.smooth_timeFlip.contDiffAt.of_le (by decide)
  have ht : timeFlip ∘ tx 0 =ᶠ[𝓝 x] tx 0 ∘ id :=
    Eventually.of_forall fun z => by change timeFlip (tx 0 z) = tx 0 z; rw [timeFlip_tx, neg_zero]
  change Coord.sliceData (coreMetric (rev g)) 0 x = _
  rw [he, Coord.sliceData_pullback_neg (ψ := id) (hc.of_le (by decide)) hs hf ht,
    Data.pullback_id]
  · rfl
  · rw [API.jacmat_timeFlip, det_eta]; norm_num
  · rw [API.jacmat_timeFlip]; simp [eta]

private lemma base_congr [SecondAPI] (h : g =ᶠ[𝓝 (m • tx 0 x)] y) :
    base g x = base y x := by
  apply Coord.sliceData_congr
  have hc : ContinuousAt (fun p => m • p) (tx 0 x) := (continuous_id.const_smul m).continuousAt
  filter_upwards [hc.eventually h] with p hp
  exact congrArg (fun a => (factor m p ^ 2)⁻¹ • a) hp

private lemma at_move (h : Move g y) (hx : rad x < wr) :
    (m * rad x ≤ 500 * r0 → y =ᶠ[𝓝 (m • tx 0 x)] g) ∧
    (100 * r0 ≤ m * rad x → ExteriorAt y x) := by
  have ht : |(m • tx 0 x) 0| ≤ 8 * r0 := by
    rw [Pi.smul_apply, tx_zero, smul_zero, abs_zero]
    exact mul_nonneg (by norm_num) r0_pos.le
  have he : rad (sp (m • tx 0 x)) = m * rad x := by
    rw [sp_smul, sp_tx, rad_smul, abs_of_pos m_pos]
  have hy := h _ ht (he.trans_le (rad_lt_wr.mp hx).le)
  rw [he] at hy
  exact hy

private lemma exterior_move [Canvas.API] (h : Move g y) (hx : rad x < wr)
    (hg : ExteriorAt g x) : ExteriorAt y x := by
  obtain ⟨hy, he⟩ := at_move h hx
  rcases le_total (100 * r0) (m * rad x) with hlarge | hsmall
  · exact he hlarge
  · exact API.valid_congr hg (hy (hsmall.trans
      (mul_le_mul_of_nonneg_right (by norm_num) r0_pos.le))).symm

end

/-! ## Tracking on the inlet -/

section
open SmoothBranching.Extensions

variable [Scene]

lemma TracksAt.congr [SecondAPI] {k : ℕ∞ω} {d e : Hy Data} {d₀ e₀ x}
    (hd : TracksAt k d d₀ x)
    (h : ∀ᶠ z in uf ×ˢ 𝓝 x, @d z.1 z.2 = @e z.1 z.2) (h₀ : d₀ =ᶠ[𝓝 x] e₀) :
    TracksAt k e e₀ x := by
  refine ⟨hd.tends.congr h h₀, ?_⟩
  filter_upwards [hd.regular, h.eventually_snd] with z hz hg
  let : UIdx := z.1
  have he : e =ᶠ[𝓝 z.2] d := hg.mono fun _ eq => eq.symm
  exact ⟨hz.1.congr_of_eventuallyEq he, hz.2.congr he⟩

lemma TracksAt.flipK {k : ℕ∞ω} {d : Hy Data} {d₀ x} (hd : TracksAt k d d₀ x) :
    TracksAt k d.flipK d₀.flipK x := by
  refine ⟨hd.tends.data_flipK, hd.regular.mono fun z hz => ?_⟩
  let : UIdx := z.1
  exact ⟨hz.1.fst.prodMk hz.1.snd.neg, hz.2.flipK⟩

end

private lemma near_annulus [Scene] {x : V 3} (hx : 20000 < rad x) :
    ∀ᶠ z in uf ×ˢ 𝓝 x,
      letI : UIdx := z.1
      rad z.2 ∈ Ioo 20000 wr := by
  have hx' : rad x < rad x + 1 := lt_add_one _
  have h := continuous_rad.continuousAt.eventually (Ioo_mem_nhds hx hx')
  filter_upwards [tendsto_fst.eventually (ev_lt_wr (rad x + 1)),
    tendsto_snd.eventually h] with z hz hz'
  exact ⟨hz'.1, hz'.2.trans hz⟩

open SetDesk SendBill ScaleClock

private lemma track_base [Scene] [SetDesk] [SendBill] [ScaleClock] [SweepTime] [Send]
    [SecondAPI] [Canvas.API] [Static.API] {x : V 3} (hx : 20000 < rad x) :
    TracksAt ∞ (base old) (Data.schwarzschild 1) x := by
  have f (y : V 3) (hy : 20000 < rad y) : Static.IsoFacts 1 (tx 0 y) :=
    Static.API.isoFacts (by rw [sp_tx]; exact lt_trans (by norm_num) hy)
  constructor
  · have h := (Send.static x hx).of_le (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)
    refine (h.sliceData tendsto_const_nhds (f x hx).sliced).congr
      (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    simpa only [tx_zero, sp_tx] using (f y hy).sliceData
  · filter_upwards [near_annulus hx, tendsto_fst.eventually Send.initial] with z hz hg
    let : UIdx := z.1
    exact base_regular (hg z.2 hz.1 hz.2) hz.2

end

/-! ## Testing the seed -/

open ADS.Tangent

structure SmoothTrial (s : AFSeed) (T : Trial) : Prop where
  mode : T.mode ≠ .fold
  radius : s.R ≤ T.b.R
  seed : T.seed = s.d
  valid (q : ℕ) : T.Valid q

def quiet (s : AFSeed) (b : Box) : Trial :=
  ⟨.quiet, b, s.d, 0, 0, ∅⟩

private lemma smoothTrial {s : AFSeed} {T : Trial} (hs : s.Static)
    (hm : T.mode ≠ .fold)
    (hr : s.R ≤ T.b.R) (hd : T.seed = s.d)
    (hp : T.mode = .quiet → T.b.Past T.seed)
    (hf : T.mode = .future → T.b.Future T.seed)
    (hc : IsCompact T.target)
    (ht : T.target ⊆ (T.b.wave T.mode.pol).dom) :
    SmoothTrial s T := by
  refine ⟨hm, hr, hd, fun q =>
    ⟨hs.radius.trans_le hr, ?_, hp, hf,
    fun h => (hm h).elim, fun h => (hm h).elim,
    fun h => (hm h).elim, fun h => (hm h).elim, fun h => (hm h).elim, hc, ht⟩⟩
  rw [hd]
  exact fun x hx => hs.tail x (hr.trans hx)

lemma quiet_trial {s : AFSeed} {b : Box} (hs : s.Static) (hb : s.Quiet b) :
    SmoothTrial s (quiet s b) :=
  smoothTrial hs (by intro h; cases h) hb.2 rfl (fun _ => hb.1) (by intro h; cases h)
    isCompact_empty (empty_subset _)

lemma trial_for {s : AFSeed} (hs : s.Static) (a : s.experiment.Test) :
    ∃ T : Trial, SmoothTrial s T ∧ a.w = T.b.wave T.mode.pol ∧ T.target = a.K := by
  have h := a.subset
  rcases a.mem with ⟨b, hb, hw⟩ | ⟨b, hb, hw⟩
  · rw [hw] at h
    refine ⟨⟨.quiet, b, s.d, 0, 0, a.K⟩, ?_, hw, rfl⟩
    exact smoothTrial hs (by intro h; cases h) hb.2 rfl (fun _ => hb.1) (by intro h; cases h)
      a.compact h
  · rw [hw] at h
    refine ⟨⟨.future, b, s.d, 0, 0, a.K⟩, ?_, hw, rfl⟩
    exact smoothTrial hs (by intro h; cases h) hb.2 rfl (by intro h; cases h) (fun _ => hb.1)
      a.compact h

lemma order_smooth {a : Mode} (h : a ≠ .fold) (q : ℕ) : a.order q = ∞ := by
  cases a
  · rfl
  · rfl
  · contradiction

/-! ## Center plans -/

def toward (p : Pol) (d : Data) : Data :=
  match p with
  | .past => d.flipK
  | .future => d

open SetDesk SendBill ScaleClock

private lemma flip_static {s : AFSeed} (hs : s.Static) :
    (⟨s.d.flipK, s.R⟩ : AFSeed).Static :=
  ⟨hs.toSmoothVac.flipK, hs.radius, fun x hx =>
    (Data.flipK_congr (hs.tail x hx)).trans
      (Prod.ext rfl (show -(0 : Mat 3 3) = 0 from neg_zero))⟩

variable [Request] [Design]

private lemma toward_plug [SecondAPI] [Canvas.API] [Moment]
    {d : Data} {g : Rep} {x}
    (hx : rad x < wr) (hg : ExteriorAt g x) (h : d x = base g x) (p : Pol) :
    toward p d.flipK x = base (orient p g) x := by
  cases p with
  | past => simpa only [toward, orient, Data.flipK_flipK] using h
  | future => exact (Data.flipK_congr h).trans (base_reverse hg hx).symm

lemma Entry.Ok.congr [Moment] {e : Entry} {d d' : Data} {k} (he : e.Ok k d)
    (h : ∀ x, rad x < wr → d x = d' x) : e.Ok k d' :=
  { he with data := fun x hx hr => (he.data x hx hr).trans (Data.scale_congr (h x hr) _) }

/-- A return piece with full specified data at entry
(`c` uses the future orientation). -/
def CanReturn [Moment] (r : Scale) (D : Desk) (c : Data) : Prop :=
  ∃ e : Entry, e.Ok ∞ c.flipK ∧ e.B = entryDisk ∧
    ∃ a, Terminal (finish e.p.W .past D.β) (e.p.K \ e.p.E) a ∧
      r.Exact a ∧ r.Zone Request.k a

variable [Scene] [SetDesk]

/-- Reusable center data and desk.
`agree` and `prior` say far out these are prescribed by the updated
exterior (respectively, through any fixed radius, by the original exterior). -/
structure Plan (s : AFSeed) (D : Hy Desk) (c : Hy Data) : Prop where
  seed : s.Static
  ready : SetDesk.ready D
  tracks (x) : TracksAt ∞ c s.d x
  agree : Ev (∀ p x, rad x ∈ Ico (1.25 * s.R) wr →
    toward p c x = base (orient p D.y) x)
  prior (L : ℝ) : Ev (∀ p x, rad x ∈ Icc (1.25 * s.R) L →
    toward p c x = base (orient p old) x)

private lemma Plan.ac {s : AFSeed} {D : Hy Desk} {c : Hy Data} (h : Plan s D c) {T : Trial}
    (ht : SmoothTrial s T) (q : ℕ) :
    T.AC q ⟨toward T.mode.pol c, 0⟩ (orient T.mode.pol old) := by
  constructor
  · intro x _
    rw [order_smooth ht.mode, Trial.d, ht.seed]
    cases hm : T.mode
    · exact (h.tracks x).flipK
    · exact h.tracks x
    · exact (ht.mode hm).elim
  · exact fun hf => (ht.mode hf).elim
  · have hr : 1.25 * s.R ≤ 1.25 * T.b.R :=
      mul_le_mul_of_nonneg_left ht.radius (by norm_num)
    exact (h.prior (1.5 * T.b.R)).mono fun h' x hx =>
      h' T.mode.pol x ⟨hr.trans hx.1, hx.2.le⟩

variable [SendBill] [ScaleClock] [SweepTime] [Send]

/-- Receiving a regular trial, with data at the planned center. -/
lemma Plan.receive {s : AFSeed} {D : Hy Desk} {c : Hy Data} (h : Plan s D c) {T : Trial}
    (ht : SmoothTrial s T) {k : ℕ} (hk : 30 ≤ k) (j : ℕ) :
    Ev (∃ e : Entry, e.Ok ∞ (toward T.mode.pol c) ∧ e.B = entryDisk ∧
      PulseChart T k j D e ∧ (T.mode = .quiet →
        Ray.Lit e.p.W e.p.K e.e {x | rad x ≤ 1/5}
          (Ray.strip (D.β ∘ cylRev) (D.o .past) m (T.b.catchBound + 2)))) := by
  filter_upwards [Send.fly hk le_rfl (ht.valid (bill k)) (h.ac ht _) h.ready j,
    h.agree] with i hf ha
  obtain ⟨e, he⟩ := hf
  refine ⟨e, ?_, he.lands.full ht.mode, he.pulse, he.rays⟩
  have ho := he.lands.ok
  rw [order_smooth ht.mode] at ho
  refine ho.congr fun x hx => ?_
  rw [Trial.plug]
  split
  · rfl
  · rename_i hm
    have hl : 1.25 * s.R ≤ rad x := by
      linarith only [hm, ht.radius, h.seed.radius]
    exact (ha _ x ⟨hl, hx⟩).symm

/-! ## First quiet trial and update -/

variable [SecondAPI]

private lemma unchanged {D : Hy Desk} (hd : ready D) (L : ℝ) :
    Ev (∀ x, rad x ≤ L → base D.y x = base old x) := by
  filter_upwards [Send.move hd, ev_lt_wr L, ev_mul_m_le L] with i hm hw hl x hx
  exact base_congr ((at_move hm (hx.trans_lt hw)).1
    ((mul_le_mul_of_nonneg_left hx m_pos.le).trans hl))

variable [Canvas.API] [Static.API] [InsertAPI]

theorem make_plan {s : AFSeed} {b : Box} (hs : s.Static) (hb : s.Quiet b) :
    ∃ (D : Hy Desk) (c : Hy Data), Plan s D c ∧ Ev (CanReturn R D c) := by
  -- Insert, oriented to the past.
  obtain ⟨d, ht, ha⟩ :
      ∃ d : Hy Data, (∀ x, TracksAt ∞ d s.d.flipK x) ∧
        Ev (∀ x, 1.2 * s.R ≤ rad x → d x = base old x) :=
    InsertAPI.insert (flip_static hs) fun _ hx => track_base (hs.radius.trans hx)
  -- First trial using the inserted data.
  let T := quiet s b
  have hT : SmoothTrial s T := quiet_trial hs hb
  let σ : Hy Sample := ⟨d, 0⟩
  have h12 : 1.2 * s.R ≤ 1.25 * s.R := by linarith only [hs.radius]
  have h13 : 1.2 * s.R ≤ 1.3 * T.b.R := by linarith only [hT.radius, hs.radius]
  have hac (q : ℕ) : T.AC q σ old :=
    ⟨fun x _ => ht x, fun hf => (hT.mode hf).elim, ha.mono fun hi x hx => hi x
      (h12.trans ((mul_le_mul_of_nonneg_left hT.radius (by norm_num)).trans hx.1))⟩
  obtain ⟨D, hd, hr⟩ := Send.returnQuiet (T := T) rfl hT.valid hac
  -- Keep the data prescribed by this trial with the new exterior.
  let d' : Hy Data := T.plug σ D.y
  have hsame (L : ℝ) : Ev (∀ x, rad x ≤ L → d x = d' x) := by
    filter_upwards [ha, unchanged hd L] with i hi hu x hx
    rw [show d' = T.plug σ D.y from rfl, Trial.plug]
    split
    · rfl
    · rename_i ho
      exact (hi x (h13.trans (le_of_not_ge ho))).trans (hu x hx).symm
  have hext : 20000 < 1.25 * s.R := by linarith only [hs.radius]
  refine ⟨D, d'.flipK, ⟨hs, hd, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    have ht' : TracksAt ∞ d' s.d.flipK x := by
      refine (ht x).congr ?_ .rfl
      have hx : rad x < rad x + 1 := lt_add_one _
      filter_upwards [tendsto_fst.eventually (hsame (rad x + 1)),
        tendsto_snd.eventually (continuous_rad.continuousAt.eventually (gt_mem_nhds hx))]
        with z hz hlt
      exact hz z.2 hlt.le
    exact Data.flipK_flipK s.d ▸ ht'.flipK
  · -- agreement: to the wall in both orientations
    filter_upwards [Send.initial, Send.move hd, ha, unchanged hd (1.3 * T.b.R)]
      with i hi hm ha' hu p x hx
    refine toward_plug hx.2 (exterior_move hm hx.2 (hi x (hext.trans_le hx.1) hx.2)) ?_ p
    rw [show d' = T.plug σ D.y from rfl, Trial.plug]
    split
    · rename_i he
      exact (ha' x (h12.trans hx.1)).trans (hu x he).symm
    · rfl
  · intro L
    filter_upwards [hsame L, Send.initial, ev_lt_wr L, ha] with i he hi hw ha' p x hx
    have hxw := hx.2.trans_lt hw
    exact toward_plug hxw (hi x (hext.trans_le hx.1) hxw)
      ((he x hx.2).symm.trans (ha' x (h12.trans hx.1))) p
  · refine hr.mono fun h => ?_
    obtain ⟨e, he, a, ht, ha⟩ := h
    exact ⟨e, by rw [Data.flipK_flipK]; exact he.ok, he.full hT.mode, a, ht, ha⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct
