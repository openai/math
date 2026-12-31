module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seam.Calibration
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Protocol
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Probe
import OAI.Analysis.AsymptoticField.SmoothSawtooth

/-!
# Cross-reading

Read a coefficient from an Echo (charging) as a function of the
variables in flight. We allow slipping from the actual phase back
to the ideal free phase. This also works with retiming.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Seam

open Analysis.AsymptoticField Set Filter Topology Memory Slot LayerCharging
open CylinderEvolution hiding stretch
open scoped FastPack

variable [Scale] [Params] [FarApart] [Layout] [LayoutBounds]
variable {b : Block} {i : Strip} {x : TZYQ}
local notation "d" => dial b i
local notation "a" => Itin.lab b i

section Picking

/-!
## Picking up angular oscillations

Pull needle (inverse angle at a slightly displaced phase)
along memory probes. The needle follows the local branch in a
hot region and has greater freedom elsewhere. In both cases it'll
test envelope jets without loss.
-/

variable [Choir]

variable (b i) in
def needle (x : TZYQ) (s : 𝓡) :=
  (d).alpha x.2 (rStar * ((a).A x + s))

/-- Allowance for slip in terminal units on a stripe. -/
abbrev slack := scalePowerNorm (-0.06)

-- Common dependencies for blocks of the flight calculus.
variable [EmissionCurve] [EmissionCurve.Props] [MovingLoop]
  [MovingLoop.Wind] [Floe] [Iced] [Skyline] [Choir.Law]

omit [Layout] [LayoutBounds] in
variable (b i) in
lemma pitch_eq : (d).period = rStar * chart.per := by
  rw [Choir.Law.period, show chart.per = EmissionCurve.per from rfl, emissionCurve_per,
    mul_div_cancel₀ _ rStar_pos.ne']

lemma beat_needle (hq : x.2 ∈ qBand.dom) (s : 𝓡) :
    (d).beat ((d).chi x.2 (needle b i x s)) = chart.bar ((a).A x + s) := by
  rw [needle, (d).chi_alpha hq, Dial.beat, pitch_eq, Chart.bar]
  obtain ⟨k, hk, h⟩ := cbar_eq_add chart.per ((a).A x + s)
  rw [cbar_eq (mul_pos rStar_pos (show 0 < chart.per from EmissionCurve.per_pos)) hk]
  · rw [mul_left_comm k, ← mul_add, ← h, mul_div_cancel_left₀ _ rStar_pos.ne']
  · rw [mul_left_comm k, ← mul_add, ← h, mul_div_assoc, ← mul_neg]
    have h' := cbar_mem EmissionCurve.per_pos ((a).A x + s)
    exact ⟨mul_le_mul_of_nonneg_left h'.1 rStar_pos.le,
      mul_lt_mul_of_pos_left h'.2 rStar_pos⟩

private lemma cool_rate (hx : x.2 ∈ (a).stripe) (hc : ¬chart.Hot a x) {s} (hs : ‖s‖ ≤ slack) :
    ((d).rate x.2 (needle b i x s))⁻¹ = chart.width a x * ‖rStar‖ / ‖Bf‖ := by
  have hq := (a).stripe_dom hx
  have eq := beat_needle (b := b) (i := i) hq 0
  rw [add_zero] at eq
  have cold : ¬Itin.heat b i x.2 ((d).beat (needle b i x 0)) := by
    intro h
    apply hc
    refine ⟨rfl, h.1, h.2.1, ?_⟩
    rw [Chart.b, ← eq, (pitch b i).beat_chi h.1 hq (.inl h.2.2)]
    exact h.2.2
  rw [(d).rate_eq (α := needle b i x 0) (q := x.2) ?_ ?_,
    (pitch b i).rate_cool hx.1 cold, inv_div]
  · congr 1
    change _ = max (‖Itin.slope b i‖ * ‖emissionTimescale‖) _ * _
    rw [stretch, norm_mul, max_mul_of_nonneg _ _ (norm_nonneg _), mul_assoc, ← eq,
      (pitch b i).beat_chi_norm _ hq, Dial.beat, norm_div _ rStar,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr rStar_pos.ne')]
  · simp only [sub_self, norm_zero]
    exact inv_nonneg.mpr ((d).one_le_qRate.trans' zero_le_one)
  · conv_lhs => rw [needle, needle, (d).norm_alpha_sub hq, add_zero, ← mul_sub, add_sub_cancel_left]
    trop [hs, (d).rate_le x.2 (needle b i x 0), (d).one_le_rate x.2 (needle b i x 0)]

variable {E : Type} {E₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {G : Set E} {u : E} {g : E → TZYQ} {s : E → 𝓡}

/-- Legal needle on a probe. -/
structure Picks (b : Block) (i : Strip) (G : Set E) (g : E → TZYQ)
    (u : E) (x : TZYQ) (w : E → 𝓡) : Prop where
  jet : CJetOffset G w u ((dial b i).rate x.2 (w u))⁻¹
  label (l) : l ∈ (dial b i).license x.2 (w u) →
    let k := chart.key (Itin.lab b i) x
    ((dial b i).weight (w u)).w l = k.weight.w l ∧
    CJetOffset G (fun e => freq l * w e - Label.ω l * k.phase (g e)) u 1

omit [MovingLoop] [MovingLoop.Wind] [Floe] [Iced] [Skyline] [Choir.Law] in
private lemma picks_of_cold {w}
    (hj : CJetOffset G w u ((d).rate x.2 (w u))⁻¹)
    (hc : ∀ {l}, l ∈ (d).license x.2 (w u) → l = 0) :
    Picks b i G g u x w := by
  refine ⟨hj, fun l hl => ?_⟩
  simp only [hc hl, LWeight.zero, freq, map_zero, zero_div, zero_mul, sub_self, true_and]
  exact (CJetOffset.const _).mono zero_le_one

private lemma picks_cool (hg : chart.Probe a x G g u)
    (hx : x.2 ∈ (a).stripe) (hc : ¬chart.Hot a x) (hs : JetBound G s u slack) :
    Picks b i G g u x (fun e => needle b i (g e) (s e)) := by
  have hw := chart.emissionTimescale_le_width a x
  have rate := cool_rate hx hc hs.norm
  apply picks_of_cold
  · obtain rfl := hg.hit
    rw [rate]
    have pos : 0 < chart.width a (g u) * ‖rStar‖ / ‖Bf‖ := by trop [hw]
    let z e := rStar * ((a).A (g e) + s e)
    have j := (d).map_alpha ((a).stripe_dom hx) (z u)
      (r := ‖B‖⁻¹) pos (by trop []) (by trop []) (by trop [hw])
      (le_max_of_le_right rate.ge)
    refine (j.toOffset pos.le).comp (f := fun e => ((g e).2, z e))
      (hg.q.toMap.prod ((((hg.cool hx hc).add hs.toOffset).const_mul _).mono ?_).toMap)
    trop [hw, show chart.B = ‖B‖ by rfl]
  · rw [hg.hit]
    intro l hl
    by_contra h
    rw [(pitch b i).rate_hot ((pitch b i).license_hot hl h)] at rate
    trop [hw, rate]

omit [FarApart] [Layout] [LayoutBounds] [EmissionCurve] [EmissionCurve.Props] [MovingLoop]
    [MovingLoop.Wind] [Floe] [Iced] [Skyline] [Choir.Law] in
private lemma turn {k q : 𝓡} (hk : k ∈ cInt) (hq : q ∈ qBand.dom) (z : 𝓡) :
    (d).chi q (z - k * (d).period) = (d).chi q z - k * (d).period := by
  have hn : Regular (fun z => (d).shift (q, z)) :=
    (d).reg_shift.comp ((RegularOn.const q).prod .id) (fun _ _ => ⟨hq, trivial⟩)
  have h := periodic_cInt hn.ni (P := (d).period)
    (fun u => by simpa using (d).period_shift (q, u)) hk
  rw [Dial.chi, Dial.chi, h.sub_eq]
  ring

private lemma picks_hot (hg : chart.Probe a x G g u)
    (hh : chart.Hot a x) (hs : JetBound G s u slack) :
    Picks b i G g u x (fun e => needle b i (g e) (s e)) := by
  let q e := (g e).2
  let dv e := s e / q e
  have hn := hg.norm_q hh.dom
  have hd : JetBound G dv u slack :=
    (hs.div (hg.jet_q hh.dom) (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) hn.ge).mono
      (div_one _).le
  let p e := chart.branch a x (g e) + dv e
  have jp : CJetOffset G p u ‖Om‖⁻¹ :=
    ((hg.hot hh).add hd.toOffset).mono (max_le le_rfl (by trop []))
  have small : ‖p u - chart.b a x‖ ≤ slack := by
    simpa only [p, hg.hit, Chart.branch_self, add_sub_cancel_left] using hd.norm
  have heat : Itin.heat b i x.2 (p u) :=
    Itin.heat_shift hh.heat (by simp) (small.trans_lt (by trop []))
  obtain ⟨k, hk, he⟩ := cbar_eq_add chart.per ((a).A x)
  -- Exact straightening on this hot branch.
  have formula :
      (fun e => needle b i (g e) (s e)) =ᶠ[𝓝 u] fun e => rStar * p e - k * (d).period := by
    have jq : Tendsto q (𝓝 u) (𝓝 x.2) := continuous_snd.continuousAt.tendsto.comp hg.tendsto
    have chi := (pitch b i).chi_small heat.1 hh.dom heat.2.2
    filter_upwards [jq.eventually (qBand.tile.isOpen.mem_nhds hh.dom),
      (jq.prodMk_nhds (jp.const_mul rStar).reg.continuousAt).eventually chi] with e hq ee
    change (d).chi (q e) (rStar * p e) = _ at ee
    rw [needle, ← (d).alpha_chi hq (rStar * p e - k * (d).period), turn hk hq, ee]
    congr 1
    rw [pitch_eq]
    simp only [p, Chart.branch, Chart.bar, he, dv, q]
    have nz : (g e).2 ≠ 0 := qBand.ne hq
    rw [add_sub_cancel_left, ← add_div, mul_left_comm (g e).2,
      mul_div_cancel₀ _ nz, mul_left_comm k rStar, ← mul_sub,
      add_right_comm _ (k * _), add_sub_cancel_right]
  have beat : (d).beat (needle b i (g u) (s u)) = p u := by
    have n : |rStar * p u| < (d).period / 2 :=
      col_abs_lt (div_nonneg (d).period_pos.le (by norm_num))
        (by trop [(d).norm_period, hh.norm_b, small])
    have hg' := formula.self_of_nhds
    dsimp only at hg'
    rw [hg', Dial.beat, cbar_eq (d).period_pos hk,
      sub_add_cancel, mul_div_cancel_left₀ _ rStar_pos.ne']
    rw [sub_add_cancel]
    exact ⟨(abs_lt.mp n).1.le, (abs_lt.mp n).2⟩
  have ha : Itin.heat b i x.2 ((d).beat (needle b i (g u) (s u))) := beat.symm ▸ heat
  constructor
  · rw [(pitch b i).rate_hot ha]
    exact (((jp.const_mul rStar).sub_const _).congr formula).mono (by trop [])
  intro l hl
  dsimp only
  constructor
  · rw [(pitch b i).weight_itin hl, chart.weight_hot a hh, beat,
      Itin.weight_eq (q := x.2) (p := chart.b a x) (q' := x.2) (by rw [sub_self]; trop [])
        (small.trans_lt (by trop [Time.norm_rise]))]
    rfl
  · rw [chart.phase_hot a hh]
    refine (((hd.toOffset.const_mul (Label.ω l)).sub_const
      (freq l * (k * (d).period))).mono (by trop [Label.norm_ω_le l])).congr ?_
    filter_upwards [formula] with e he'
    rw [he', mul_sub, ← mul_assoc, freq, div_mul_cancel₀ _ rStar_pos.ne']
    unfold p
    ring

variable [ChargingGeometry.Selected] [SkylineLaw]

open AxisymmetricTransport

omit [FarApart] [EmissionCurve] [EmissionCurve.Props] [MovingLoop.Wind] [Floe] [Iced] in
lemma ang_of_stripe {q} (h : q ∈ (a).stripe) : q ∈ (d).ang := by
  rw [Choir.Law.ang, SkylineLaw.ang_strip h.1]
  exact h.2

omit [FarApart] [EmissionCurve] [EmissionCurve.Props] [MovingLoop.Wind] [Floe] [Iced] in
/-- Angular needles outside stripes belong to the slow unheated reserve. -/
private lemma reserve {q} (h : q ∈ (d).ang) (hs : q ∉ (a).stripe) :
    (d).Bare ∧ ‖(a).v q‖ ≤ 1 := by
  rw [Choir.Law.ang] at h
  have h0 : ¬(banked b i ∨ padded b i) :=
    fun hc => hs ⟨hc, SkylineLaw.ang_strip hc ▸ h⟩
  refine ⟨(pitch b i).bare h0, ?_⟩
  rw [not_or] at h0
  cases e : channel b i with
  | plain => rw [SkylineLaw.ang_plain e] at h; contradiction
  | main => exact (h0.1 e).elim
  | fast => exact (h0.2 e).elim
  | refill =>
    obtain ⟨rfl, rfl⟩ := channel_refill_iff.mp e
    have hg := SkylineLaw.reserve_gate_bound (q := q)
      (by rw [SkylineLaw.gate_of_ang h]; exact one_ne_zero)
    rw [Itin.lab_v]
    unfold lab at hg
    trop [hg]

open Classical in
/-- Allowance in terminal units for the slip in phase. -/
def play (b : Block) (i : Strip) (x : TZYQ) :=
  if x.2 ∈ (Itin.lab b i).stripe then slack else ‖rStar‖⁻¹

lemma picks (hg : chart.Probe a x G g u)
    (hx : x ∈ win.slab.qSlab.dom) (ha : x.2 ∈ (d).ang)
    (hs : JetBound G s u (play b i x)) :
    Picks b i G g u x (fun e => needle b i (g e) (s e)) := by
  unfold play at hs
  split at hs
  · rename_i h
    by_cases hh : chart.Hot a x
    · exact picks_hot hg hh hs
    · exact picks_cool hg h hh hs
  rename_i h
  obtain ⟨hb, hv⟩ := reserve ha h
  refine picks_of_cold ?_ hb.only
  have eq (q : 𝓡) : (d).alpha q = id := by
    have he : (d).chi q = id := funext fun _ => by simp [Dial.chi, hb.identity]
    simp [Dial.alpha, he]
    exact funext (Function.leftInverse_invFun Function.injective_id)
  rw [hb.rate_one, inv_one]
  simp only [needle, eq, id_eq]
  have t := hg.t
  have z := hg.z
  rw [chart_τ hx.1.1.1, inv_inv] at t
  rw [chart_ζ hx.1.1, inv_inv] at z
  refine (((z.sub (t.mul (hg.v a hx.2))).add hs.toOffset).const_mul _).mono ?_
  rw [hg.hit, show chart.B = ‖B‖ by rfl]
  trop [upper_x hx.1.1, hv]

/-- Reading an echo coefficient, including its plain variables. -/
structure Listen (b : Block) (i : Strip) (G : Set E) (g : E → TZYQ)
    (u : E) (x : TZYQ) (p : E → PlainPt) (s : E → 𝓡) : Prop where
  probe : chart.Probe (Itin.lab b i) x G g u
  mem : x ∈ win.slab.qSlab.dom
  point : p u ∈ plain.dom
  plain_map : PositiveOrderJetBound G p u (plainCap false (dial b i).qRate (p u))
  label : (p u).2 = x.2
  slip : x.2 ∈ (dial b i).ang → JetBound G s u (play b i x)

namespace Listen
variable [MovingLoop.Room] {p : E → PlainPt} {f : Echo} {R : ℝ}

omit [MovingLoop.Room] in
private lemma jet_aux (h : Listen b i G g u x p s) (hf : ClearEcho false d f)
    (l : Label) (hn : 0 ≤ R)
    (hj : ∀ w, ((d).weight w).w l = (chart.key a x).weight.w l →
      JetBound ((d).cap false (p u, w)) (unspin l * f l : TrigonometricField drum) (p u, w) R) :
    JetBound G (fun e =>
      wave (-(Label.ω l * (chart.key a x).phase (g e))) *
        f l (p e, needle b i (g e) (s e))) u R := by
  have hp := h.plain_map.reg.continuousAt
  have ed := hp.eventually (plain.isOpen.mem_nhds h.point)
  obtain ⟨w, jw, eq⟩ : ∃ w, Picks b i G g u x w ∧
      (fun e => f l (p e, needle b i (g e) (s e))) =ᶠ[𝓝 u] fun e => f l (p e, w e) := by
    by_cases ha : x.2 ∈ (d).ang
    · exact ⟨_, picks h.probe h.mem ha (h.slip ha), .rfl⟩
    refine ⟨fun _ => 0, picks_of_cold ((CJetOffset.const _).mono
      (inv_nonneg.mpr ((d).rate_pos ..).le)) (fun hl => by_contra fun hn =>
        ha ((d).in_ang hl hn)), ?_⟩
    rw [← h.label] at ha
    filter_upwards [ed, hp.snd.eventually ((d).ang_closed.isOpen_compl.mem_nhds ha)]
      with e he he' using hf.flat he he' ..
  have mw := jw.jet
  rw [← h.label] at mw
  by_cases hl : l ∈ (d).license x.2 (w u)
  · obtain ⟨wt, ph⟩ := jw.label l hl
    have j := (hj _ wt).comp (f := fun e => (p e, w e)) (h.plain_map.prod mw.toMap)
    have jl := (ph.wave le_rfl).mul j
    rw [one_mul] at jl
    refine jl.congr ?_
    filter_upwards [eq, ed] with e he he'
    rw [he, TrigonometricField.mul_apply, unspin_apply _ (echo_mem he' _), ← mul_assoc, ← wave_add]
    rw [sub_add_eq_add_sub, add_neg_cancel, zero_sub]
  rw [← h.label] at hl
  have hz := ((hf.tone l).vanishes_near (echo_mem h.point _) hl).comp_tendsto
    (hp.prodMk_nhds mw.reg.continuousAt)
  refine ((JetBound.const (0 : 𝓒)).mono (norm_zero.trans_le hn)).congr ?_
  filter_upwards [eq.trans hz] with e he
  simp only [he, Function.comp_apply, mul_zero]

lemma jet_norm (h : Listen b i G g u x p s) (hf : ClearEcho false d f) (l : Label) :
    JetBound G (fun e =>
      wave (-(Label.ω l * (chart.key a x).phase (g e))) *
        f l (p e, needle b i (g e) (s e))) u ‖f l‖ :=
  jet_aux h hf l (norm_nonneg _) fun _ _ => (hf.tone l).norm_jet (echo_mem h.point _)

lemma jet (h : Listen b i G g u x p s) (hf : ClearEcho false d f) (l : Label)
    (hb : ∀ z ∈ plain.dom, plainNear false (d).qRate (p u) z → (d).At f z R) :
    JetBound G (fun e =>
      wave (-(Label.ω l * (chart.key a x).phase (g e))) *
        f l (p e, needle b i (g e) (s e))) u
      (R * (chart.key a x).weight.w l) :=
  jet_aux h hf l
    (mul_nonneg (hb _ h.point (plainNear_self h.point (d).one_le_qRate)).nonneg
      ((chart.key a x).weight.nonneg _))
    fun _ hw => hw ▸ hf.jet l (echo_mem h.point _) hb

end Listen
end Picking

/-!
## Crossing from charging to flight

For recutting packets, we need the cross-reading on a local patch as
well as on the flight tile. We allow any clock `k` sending into quiet
and respecting rates here (`Glass`). It goes into the plain point and
the phase drift but not the free phase.

Take `k = rewind` for density estimates. This also defines the free
packet on the whole tile. However, to fit the recut of layer fields
we rewind even the free phase; we just need basic caps. So we also use
the estimates for `k = id` where already in quiet; then compose with rewind.
-/

variable [Choir] [EmissionCurve] [EmissionCurve.Props] [MovingLoop]
  [MovingLoop.Wind] [Floe] [Iced] [Skyline] [Choir.Law]
  [ChargingGeometry.Selected] [SkylineLaw] [MovingLoop.Room]

abbrev SpanQ := win.slab.qSlab

def past (k : 𝓡 → 𝓡) (z : TZ) := (slot (k z.1), ξ z.2)

def pastQ (k : 𝓡 → 𝓡) (x : TZYQ) := ((past k x.1.1, x.1.2), x.2)

section Window
variable {k : 𝓡 → 𝓡} {z : TZ}

omit [Layout] [LayoutBounds] [Choir] [Skyline] [Choir.Law] [ChargingGeometry.Selected] [SkylineLaw]

omit [FarApart] [EmissionCurve.Props] [MovingLoop.Room] in
lemma regular_past (hk : Regular k) : Regular (past k) :=
  ((RegularOn.const 1).add ((hk.after RegularOn.id.fst).mul (.const _))).prod
    (regular_ξ.after RegularOn.id.snd)

omit [FarApart] [EmissionCurve.Props] [MovingLoop.Room] in
lemma regular_pastQ (hk : Regular k) : Regular (pastQ k) :=
  (((regular_past hk).after RegularOn.id.fst.fst).prod RegularOn.id.fst.snd).prod RegularOn.id.snd

structure Glass (k : 𝓡 → 𝓡) (z : TZ) : Prop where
  reg : Regular k
  whole : z ∈ whole
  quiet : Quiet (past k z).1
  map : PositiveOrderJetBound (chart.dir z) (past k) z (horizCap false (past k z))

omit [Iced] [MovingLoop.Room] in
lemma Glass.skin (h : Glass k z) : past k z ∈ skin.dom := ⟨h.quiet.mem, trivial⟩

section

private lemma glass_aux (hk : Regular k) (hz : z ∈ whole) (hq : Quiet (slot (k z.1)))
    (hm : PositiveOrderJetBound (ball z.1) k z.1 (ball z.1)) : Glass k z := by
  refine ⟨hk, hz, hq, ?_⟩
  rw [chart_dir hz, horizCap]
  dsimp only [past]
  rw [hq.tempo, hq.still.rest.g]
  have hp := (stretch_gt hz.1).trans' zero_lt_one
  have h0 : 0 ∈ ball z.1 := norm_zero.trans_le hp.le
  have hid := PositiveOrderJetBound.id (x := z) (P' := ball z.1 ×ˢ ball z.1) ⟨h0, h0⟩ subset_rfl
  have tj := (hm.toOffset hp.le).comp (f := Prod.fst) hid.fst
  exact ((((tj.mul_const hStar).const_add _).mono (by trop [upper_x hz])).toMap).prod
    (((ξ_offset _).comp_ball ((hid.snd.toOffset hp.le).mono (stretch_lt hz.1).le)).toMap)

lemma glass_id (hz : z ∈ whole) (hq : Quiet (slot z.1)) : Glass id z :=
  glass_aux .id hz hq (.id (norm_zero.trans_le ((stretch_gt hz.1).trans' zero_lt_one).le)
    subset_rfl)

lemma glass (hz : z ∈ whole) : Glass rewind z :=
  glass_aux regular_rewind hz (rewind_quiet hz.1)
    (rewind_map hz.1 (by trop [upper_x hz]))

end

structure Shade (k : 𝓡 → 𝓡) (x : TZYQ) : Prop extends Glass k x.1.1 where
  mem : x ∈ SpanQ.dom

omit [Iced] [MovingLoop.Room] in
lemma Shade.past_mem (h : Shade k x) : pastQ k x ∈ plain.dom :=
  ⟨⟨h.skin, h.mem.1.2⟩, h.mem.2⟩

lemma shade (hx : x ∈ SpanQ.dom) : Shade rewind x := ⟨glass hx.1.1, hx⟩

end Window

variable {k : 𝓡 → 𝓡} {h : LayerCharging.Plain} {f : Echo}

variable {E : Type} {E₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {G : Set E} {u : E} {g : E → TZYQ} {s : E → 𝓡}

variable (b i k h) in
/-- Phase slip (terminal units) scaled by r. -/
def slip (r : 𝓡) (x : TZYQ) :=
  r * drift b i h (pastQ k x) / rStar

variable (b i k h) in
def pickUp (r : 𝓡) (x : TZYQ) : EchoPt :=
  (pastQ k x, needle b i x (slip b i k h r x))

variable (b i k h f) in
def cross (l : Label) (r : 𝓡) (x : TZYQ) : 𝓒 :=
  f l (pickUp b i k h r x)

omit [EmissionCurve] [EmissionCurve.Props] [Iced] [Skyline] [Choir.Law]
    [ChargingGeometry.Selected] [SkylineLaw] [MovingLoop.Room] in
variable (b i k h) in
lemma pickUp_zero (x : TZYQ) :
    pickUp b i k h 0 x = (pastQ k x, needle b i x 0) := by simp [pickUp, slip]

omit [EmissionCurve.Props] [Skyline] [Choir.Law] [ChargingGeometry.Selected] [SkylineLaw]
    [MovingLoop.Room] in
variable (b i k h) in
lemma pickUp_one (hk : k x.1.1.1 = x.1.1.1) :
    pickUp b i k h 1 x = (pastQ k x, (d).alpha x.2 ((d).phase h (pastQ k x))) := by
  rw [pickUp, needle, slip, one_mul, mul_add, mul_div_cancel₀ _ rStar_pos.ne', drift]
  suffices h : linePhase b i (pastQ k x) = rStar * (a).A x by rw [h, add_sub_cancel]
  simp only [linePhase, pastQ, past, slot, hk, ξ, Iced.frozen.iceArc_iceLabel, lab,
    Atlas.A, Itin.lab_v]
  rw [← sub_sub, sub_self, zero_sub]
  unfold vStar
  rw [mul_neg, ← sub_eq_add_neg, mul_assoc, mul_left_comm (_ / _) _ hStar,
    div_mul_cancel₀ _ hStar_pos.ne', mul_comm _ rStar, mul_comm _ (rStar * _), mul_assoc,
    ← mul_sub]

omit [Layout] [LayoutBounds] [Iced] [ChargingGeometry.Selected] [SkylineLaw] [MovingLoop.Room] in
variable (b i) in
lemma Shade.probe (hx : Shade k x) (hg : chart.Path x G g u) :
    PositiveOrderJetBound G (fun e => pastQ k (g e)) u (box b i (pastQ k x)) := by
  unfold box plainCap
  have hv := hx.map
  rw [← hg.hit] at hv ⊢
  refine ((hv.comp (f := fun e => (g e).1.1) ?_ ?_).prod hg.y.toMap).prod
    (hg.q.mono (inv_anti₀ ((d).one_le_qRate.trans_lt' zero_lt_one)
      ((pitch b i).qRate_le.trans (show ‖Bf‖ ≤ ‖B‖ by trop [])))).toMap
  · rw [hg.hit]
    exact hg.map.fst.fst
  · intro v hv w hw
    exact ⟨(IsUltrametricDist.norm_add_le_max ..).trans (max_le hv.1 hw.1),
      (IsUltrametricDist.norm_add_le_max ..).trans (max_le hv.2 hw.2)⟩

abbrev gain := scalePowerNorm 0.74

omit [Choir] [EmissionCurve] [EmissionCurve.Props] [MovingLoop] [MovingLoop.Wind] [Floe] [Iced]
    [Choir.Law] [MovingLoop.Room] in
private lemma slip_le (hq : x.2 ∈ qBand.dom) :
    gain * lag (lab b i x.2) / ‖rStar‖ ≤ play b i x := by
  unfold play lag
  split
  · rename_i hs
    obtain h | h := hs.1
    · trop [SkylineLaw.lab_main h hq]
    · trop [SkylineLaw.lab_fast h hq]
  · trop []

omit [Iced] [MovingLoop.Room] in
lemma Shade.listen (hx : Shade k x) (hl : Latch b i h)
    (hg : chart.Probe a x G g u) (hs : JetBound G s u gain) :
    Listen b i G g u x (fun e => pastQ k (g e)) (fun e => slip b i k h (s e) (g e)) := by
  have hp := hx.probe b i hg.toPath
  refine ⟨hg, hx.mem, hg.hit.symm ▸ hx.past_mem, by rwa [hg.hit], by rw [hg.hit]; rfl, fun ha => ?_⟩
  have j := (hl.jet hx.past_mem hx.quiet ha)
  have jj : JetBound G (fun e => drift b i h (pastQ k (g e))) u (lag (lab b i x.2)) := by
    refine JetBound.comp ?_ hp
    rw [hg.hit]
    exact j
  exact ((hs.mul jj).div (.const _) rStar_pos.ne' le_rfl).mono (slip_le hx.mem.2)

omit [EmissionCurve.Props] [Skyline] [Choir.Law] [ChargingGeometry.Selected] [SkylineLaw]
    [MovingLoop.Room] in
/-- Joint regularity. -/
lemma regular_cross (f : Echo) (l : Label) (hl : Latch b i h) (hk : Regular k)
    (hs : RegularOn s G) (hg : RegularOn g G) (hm : ∀ e ∈ G, pastQ k (g e) ∈ plain.dom) :
    RegularOn (fun e => cross b i k h f l (s e) (g e)) G := by
  have rp := (regular_pastQ hk).after hg
  have rs := (hs.mul (hl.reg.comp rp hm)).div (.const _) (fun _ _ => rStar_pos.ne')
  have hv := (a).reg.comp hg.snd (fun e he => (hm e he).2)
  have ra := hg.fst.fst.snd.sub (hg.fst.fst.fst.mul hv)
  have rm := (d).reg_alpha.comp (hg.snd.prod ((RegularOn.const rStar).mul (ra.add rs)))
    (fun e he => ⟨(hm e he).2, trivial⟩)
  exact (f l).reg.comp (rp.prod rm) fun e he => ⟨hm e he, trivial⟩

omit [Skyline] [Choir.Law] [ChargingGeometry.Selected] [SkylineLaw] in
lemma reg_cross_rewind (f : Echo) (l : Label) (hl : Latch b i h) (r : 𝓡) :
    RegularOn (cross b i rewind h f l r) SpanQ.dom :=
  regular_cross f l hl regular_rewind (.const _) .id fun _ hx => (shade hx).past_mem

variable (b i x) in
/-- At one label. -/
def Earn (l : Label) (F : TZYQ → 𝓒) (R : ℝ) : Prop :=
  (chart.key a x).Sees ((chart.key a x).dem l F) (R * (chart.key a x).weight.w l)

lemma Shade.cross_cap [Differential] (hx : Shade k x) (hl : Latch b i h)
    (hf : ClearEcho false d f) (l : Label) {r} (hr : ‖r‖ ≤ 1) :
    JetBound SpanQ.cap (cross b i k h f l r) x ‖f l‖ := by
  have reg : RegularAt (cross b i k h f l r) x := by
    refine (regular_cross f l hl hx.reg (G := pastQ k ⁻¹' plain.dom)
      (.const r) .id fun _ h => mem_preimage.mp h).regAt ?_
    exact ((regular_pastQ hx.reg).regAt univ_mem).continuousAt.preimage_mem_nhds
      (plain.isOpen.mem_nhds hx.past_mem)
  have seen : (chart.key a x).Sees
      ((chart.key a x).dem l (cross b i k h f l r)) ‖f l‖ :=
    .of_probe (((chart.key a x).reg_demFactor l).mul reg) fun _ hg =>
      (hx.listen hl hg ((JetBound.const r).mono (hr.trans (by trop [])))).jet_norm hf l
  apply seen.cjet_cap hx.mem.2 (r := ‖ns (-2)‖) (norm_nonneg _)
  rw [chart_S hx.whole.1]
  trop [upper_x hx.whole]

namespace Carries

variable {R : ℝ}

private lemma probe (hf : Carries b i f R) (hx : x ∈ SpanQ.dom) (hl : Latch b i h)
    (l : Label) (hg : chart.Probe a x G g u) (hs : JetBound G s u gain) :
    JetBound G (fun e =>
        wave (-(Label.ω l * (chart.key a x).phase (g e))) * cross b i rewind h f l (s e) (g e))
      u (R * (chart.key a x).weight.w l) :=
  ((shade hx).listen hl hg hs).jet hf.clear l fun _ hp hn =>
    hf.at_quiet hp (quiet_plain (hg.hit.symm ▸ (shade hx).quiet) hn)

lemma earn (hf : Carries b i f R) (hx : x ∈ SpanQ.dom) (hl : Latch b i h)
    (l : Label) {r} (hr : ‖r‖ ≤ 1) :
    Earn b i x l (cross b i rewind h f l r) R :=
  .of_probe (((chart.key a x).reg_demFactor l).mul
    ((reg_cross_rewind f l hl r).regAt (SpanQ.isOpen.mem_nhds hx)))
    fun _ hg => hf.probe hx hl l hg ((JetBound.const r).mono (hr.trans (by trop [])))

/-- Gain on a slipping difference. Use the amplified probe jointly,
including the slipping parameter as a new jet direction. -/
lemma earn_sub (hf : Carries b i f R) (hx : x ∈ SpanQ.dom) (hl : Latch b i h)
    (l : Label) :
    Earn b i x l (fun z => cross b i rewind h f l 1 z - cross b i rewind h f l 0 z) (R / gain) := by
  have hr r := (reg_cross_rewind f l hl r).regAt (SpanQ.isOpen.mem_nhds hx)
  refine .of_probe (((chart.key a x).reg_demFactor l).mul ((hr 1).sub (hr 0))) ?_
  intro F _ _ _ _ _ _ G g u h0 hg
  let w := fun e => wave (-(Label.ω l * (chart.key a x).phase (g e)))
  obtain ⟨V, oV, mV, rV⟩ := hg.reg
  obtain ⟨W, oW, mW, rW⟩ : RegularAt w u :=
    RegularAt.comp (f := g) (by rw [hg.hit]; exact (chart.key a x).reg_demFactor l) hg.reg
  obtain ⟨U, hU, oU, mU⟩ := mem_nhds_iff.mp
    (inter_mem (oV.mem_nhds mV) (inter_mem (oW.mem_nhds mW)
      (hg.tendsto (SpanQ.isOpen.mem_nhds hx))))
  have reg : RegularOn (fun p => w p.2 * cross b i rewind h f l p.1 (g p.2)) (univ ×ˢ U) :=
    (rW.comp RegularOn.id.snd fun _ hp => (hU hp.2).2.1).mul
      (regular_cross f l hl regular_rewind RegularOn.id.fst
        (rV.comp RegularOn.id.snd fun _ hp => (hU hp.2).1)
        fun _ hp => (shade (hU hp.2).2.2).past_mem)
  have hz : 0 ∈ {v : 𝓡 | ‖v‖ ≤ gain} ×ˢ G :=
    ⟨norm_zero.trans_le (Real.exp_pos _).le, h0⟩
  have dif := reg.sub_slice_jetNorm h0 (isOpen_univ.prod oU) (x := u)
    (fun _ _ => ⟨trivial, mU⟩)
    (fun r hr =>
      let j := PositiveOrderJetBound.id (x := (r, u)) hz subset_rfl
      hf.probe hx hl l (hg.comp (w := Prod.snd) j.snd)
        (j.fst.cjet (le_trans (norm_mono hr.1 hr.2) (by trop []))))
    (cpowN_pos _).ne' (norm_cpowN (Ex.N * 0.74)).le
  simpa only [Key.dem, mul_sub, norm_cpowN, div_mul_eq_mul_div] using dif

end Carries

section Qualitative

omit [Layout] [LayoutBounds] [Choir] [MovingLoop] [MovingLoop.Wind] [Floe] [Iced] [Skyline]
    [Choir.Law] [ChargingGeometry.Selected] [SkylineLaw] [MovingLoop.Room] in
lemma slab_cap {z} (hz : z ∈ whole) : win.slab.cap ⊆ chart.dir z := by
  rw [chart_dir hz]
  have h : ‖K‖⁻¹ ≤ CylinderEvolution.stretch z.1 := by trop [stretch_gt hz.1]
  intro v hv
  change ‖v.1‖ ≤ _ ∧ ‖v.2‖ ≤ _ at hv ⊢
  exact ⟨hv.1.trans h, hv.2.trans h⟩

omit [Layout] [LayoutBounds] [Choir] [Skyline] [Choir.Law] [ChargingGeometry.Selected]
    [SkylineLaw] in
lemma skin_fit {F : Skin} (hf : Silk false F) :
    win.slab.Fits (fun z => F (past rewind z)) :=
  ⟨F.reg.comp ((regular_past regular_rewind).mono (subset_univ _)) (fun _ hz => (glass hz).skin),
    ‖F‖, fun _ hz =>
      ((hf.norm_jet_skin (glass hz).skin).comp (glass hz).map).mono_set (slab_cap hz)⟩

variable [Differential]

lemma ideal_fit (hl : Latch b i h) (hf : ClearEcho false d f) (l : Label) :
    SpanQ.Fits (cross b i rewind h f l 0) :=
  ⟨reg_cross_rewind f l hl _, ‖f l‖, fun _ hx => (shade hx).cross_cap hl hf l (by simp)⟩

lemma layer_fit (hl : Latch b i h) (hf : ClearEcho false d f) (l : Label)
    {F : PlainPt → 𝓒} (reg : RegularOn F plain.dom)
    (eq : ∀ p ∈ plain.dom, F p = f l (p, (d).alpha p.2 ((d).phase h p))) :
    SpanQ.Fits (fun x => F (pastQ rewind x)) := by
  refine ⟨reg.comp ((regular_pastQ regular_rewind).mono (subset_univ _))
    (fun _ hx => (shade hx).past_mem), ‖f l‖, fun x hx => ?_⟩
  let w (y : TZYQ) := (((rewind y.1.1.1, y.1.1.2), y.1.2), y.2)
  have back : Shade id (w x) :=
    ⟨glass_id ⟨rewind_mem hx.1.1.1, trivial⟩ (rewind_quiet hx.1.1.1),
      ⟨⟨rewind_mem hx.1.1.1, trivial⟩, hx.1.2⟩, hx.2⟩
  have hm : PositiveOrderJetBound SpanQ.cap w x SpanQ.cap := by
    have j := PositiveOrderJetBound.id (x := x) SpanQ.zero_mem_cap subset_rfl
    have t := (rewind_map hx.1.1.1 (r := ‖K‖⁻¹) (by trop [])).toOffset
      (by trop [])
    exact ((((t.comp (f := fun z : TZYQ => z.1.1.1) j.fst.fst.fst).toMap.prod j.fst.fst.snd).prod
      j.fst.snd).prod j.snd)
  refine ((back.cross_cap hl hf l (norm_one (α := 𝓡)).le).comp hm).congr ?_
  filter_upwards [SpanQ.isOpen.mem_nhds hx] with y hy
  rw [cross, pickUp_one _ _ _ _ rfl]
  exact eq _ (shade hy).past_mem

end Qualitative
end HarmonicTransfer.Seam

end

end OAI.MathematicalPhysics.NavierStokes
