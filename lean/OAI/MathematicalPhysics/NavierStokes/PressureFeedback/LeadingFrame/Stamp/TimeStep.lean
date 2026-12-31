module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Stamp.RealPricesAndSeparation

/-!
# Stamping sale trajectories

Use the separation estimates, uniformly priced for ordinary and beacon lanes,
to meet the scalar conditions of both planners:

* For both planners, the comparisons are with respect to
  an active anchor (later clock increments fit the reach).
  Even for times earlier than the anchor, the near/far argument
  at depth `sep` delivers the dichotomy "cheap η displacement vs
  large peak displacement (or gap big)" at the pricing needed
  by either planner.
* License positions (`Course`) come along for any such lane.
* In K, also need `Gauge`, controlling variation costs as well, on
  all beats from the same pricing lemmas.
* Mesh and cap tests are uniform in beats; can clear even for a
  whole prospective slope window (`vintage`), without license bounds.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LeadingFrame.Stamp

open Analysis.AsymptoticField MovingDomain ApertureScript Orr StressInverse Cadence PortEnvironment
open ClockAgreement Set
open BufferedCylinder (Day Hall Signal Appointment Dates PaidOK)
open Material (Farm)
open HarmonicTransfer (FarApart)
open scoped FastCol

open PortEnvironment.Watch (scan_a scan_b scan_ab watch_scan scan_slot scan_exposed)

namespace Almanac
variable [Scale] [p : Params]

variable (a : Almanac) [FarApart]

/-! ## Mesh reach

Use one cap covering all licenses and Vintage windows, uniformly
in clocks. -/

abbrev mesh := a.tier.which meshP meshP meshQ

/-- Slope mesh covering all prospective slope windows and fine enough
to use the peak/gap clearance estimate. -/
structure Region (bound cap : ℝ) (m : Mesh) : Prop where
  plain : m.bend = none
  edge : 0 < m.J
  step : 0 < m.step
  fine : ‖m.step‖ < bound⁻¹ ^ 10
  reach : cap < ‖m.J‖ * ‖m.step‖

omit p [FarApart] in
lemma Region.contains {bound cap : ℝ} {m} (g : Region bound cap m)
    {q : 𝓡} (small : ‖q‖ ≤ cap) : |q| ≤ m.J * m.step :=
  (col_abs_lt (mul_pos g.edge g.step).le (by rw [norm_mul]; exact small.trans_lt g.reach)).le

omit p [FarApart] in
lemma Region.of_grid {m α J w bound cap}
    (g : GridCost m α J w) (plain : m.bend = none)
    (fine : w < bound⁻¹ ^ 10) (reach : cap < J * w) : Region bound cap m :=
  ⟨plain, zero_lt_one.trans_le g.edge, g.step,
    g.width.trans_lt fine, by rwa [g.norm, g.width]⟩

lemma region [Material.Farm] [Badge] [Lamp] : Region a.limit a.meshCap a.mesh := by
  unfold limit meshCap mesh
  cases a.tier
  case K => exact .of_grid Lamp.gridQ rfl (by tfast) (by tfast)
  all_goals exact .of_grid Lamp.gridP rfl (by tfast) (by tfast)

variable {a} {s : Seat} {L d q : 𝓡}

omit p [FarApart] in
lemma choice {X : Type} (early : a.tier ≠ .K) (e k : X) :
    a.tier.which e e k = e := by
  cases b : a.tier
  · rfl
  · rfl
  · cases early b

/-- Bounds for a whole beat list and its license prices, all with
one active anchor. -/
structure Course (a : Almanac) (s : Seat) (d : 𝓡) (c : Beats) (lic : 𝓡 → Set 𝓡) : Prop where
  anchor : d ∈ a.active
  rate {i} : i ∈ c.keys → a.Admissible (c.rate i)
  distance {i q} : i ∈ c.keys → q ∈ lic i → ‖q - s.peak (c.rate i) d‖ ≤ ‖c.rate i‖ * a.sep

section
variable {c : Beats} {lic : 𝓡 → Set 𝓡}

lemma course (hd : d ∈ a.active) (ad : a.Admissible L)
    (rates : ∀ i ∈ c.keys, ‖c.rate i‖ = ‖L‖)
    {time : 𝓡} (length : ‖time‖ ≤ a.sep) :
    a.Course s d c (fun i => {q | s.Address d (c.rate i) q ∈ Icc 0 time}) := by
  have rate (i) (hi : i ∈ c.keys) : a.Admissible (c.rate i) := by
    unfold Admissible
    rw [rates i hi]
    exact ad
  refine ⟨hd, fun {_} => rate _, fun {i q} hi hq => ?_⟩
  have hh := (norm_mono hq.1 hq.2).trans length
  unfold Seat.Address at hh
  trop [(rate i hi).one, hh]

omit p [FarApart] in
lemma quarter {w : 𝓡} (h : ‖q‖ < ‖w‖) : |q / w| ≤ 1 / 4 :=
  (col_abs_lt (by norm_num) (by trop [h])).le

lemma Course.fitsQ (g : a.Course s d c lic) (k : a.tier = .K)
    {i} (hi : i ∈ c.keys) (hq : q ∈ lic i) :
    |(q - s.peak (c.rate i) d) / widthQ (c.rate i)| ≤ 1 / 4 := by
  refine quarter ((g.distance hi hq).trans_lt ?_)
  rw [widthQ, norm_mul]
  apply mul_lt_mul_of_pos_left _ (zero_lt_one.trans_le (g.rate hi).one)
  unfold sep; rw [k]; tfast

lemma cap_width (early : a.tier ≠ .K) : a.meshCap = ‖widthP‖ := by
  unfold meshCap
  rw [choice early]
  tfast

namespace Profile

variable (h : a.Profile s)
include h

lemma below_meshCap (g : a.Course s d c lic) {i} (hi : i ∈ c.keys) (hq : q ∈ lic i) :
    ‖q‖ < a.meshCap := by
  have small := h.center g.anchor (g.rate hi)
  have inc : ‖q - s.peak (c.rate i) d‖ < a.meshCap := by
    trop [g.distance hi hq, (g.rate hi).2, a.meshCap_lo, a.sep_b,
      a.one_loss, a.one_sep, a.one_limit]
  rw [← sub_add_cancel q (s.peak (c.rate i) d)]
  trop [small, inc]

lemma fitsP (g : a.Course s d c lic) (early : a.tier ≠ .K) :
    ∀ i ∈ c.keys, ∀ q ∈ lic i, |q / widthP| ≤ 1 / 4 :=
  fun _ hi _ hq => quarter ((h.below_meshCap g hi hq).trans_eq (cap_width early))

variable [Material.Farm] [Badge] [Lamp]

lemma resolves (g : a.Course s d c lic) :
    Resolves a.d.U s a.mesh c lic a.limit := by
  have m := a.region
  refine ⟨a.one_limit, m.step, m.fine, fun _ hi _ hq _ ht =>
    h.clear (g.rate hi) (h.below_meshCap g hi hq).le ht, ?_⟩
  intro i hi q hq
  rw [m.plain]
  exact m.contains (h.below_meshCap g hi hq).le

lemma vintage {c w : 𝓡} (rate : a.Admissible L)
    (center : ‖c‖ ≤ a.meshCap) (width : ‖w‖ ≤ a.meshCap) (one : 1 ≤ ‖w‖) :
    Vintage.Stamp s L c w a.mesh a.d.U := by
  have g := a.region
  refine ⟨g.plain, g.step, ?_, a.limit⁻¹,
    g.fine.trans_le (by trop [a.one_limit]), by trop [a.one_limit, one], ?_⟩
  · apply le_trans (le_abs_self _)
    exact g.contains (by trop [center, width])

  intro t ht q near
  refine h.clear rate ?_ ht
  rw [← sub_add_cancel q c]
  trop [center, width, norm_mono (abs_nonneg _) near]

end Profile

end

/-! ## Slow sale -/

variable (a)

omit [FarApart] in
lemma slow_pos : 0 < a.slow.l ∧ 0 < a.slow.delay ∧ 0 < a.slow.reach := by
  unfold slow
  cases a.tier <;> exact ⟨cpowN_pos _, cpowN_pos _, cpowN_pos _⟩

lemma slow_size :
    a.Admissible a.slow.l ∧ ‖a.slow.reach‖ = a.sep ∧
    ‖a.slow.delay‖ < 1 ∧ ‖a.slow.delay‖⁻¹ ≤ a.limit ∧
    a.sep ^ 5 < ‖a.slow.l‖ * ‖a.slow.delay‖ := by
  unfold Admissible slow sep limit
  cases a.tier <;> refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> tfast

variable {a}

namespace Profile

variable (h : a.Profile s)
include h

lemma act_scan : a.d.act ≤ Slot.phi 0.001 ∧ a.d.act ≤ endDay := by
  have slot := scan_slot scan_a
  have e := h.timing.endAct.trans ((show (0.4 : 𝓡) ≤ 1 by norm_num).trans slot.1.le)
  exact ⟨e, e.trans slot.2.1.le⟩

lemma slow_sale [Material.Farm] [Badge] [Lamp] (late : a.tier ≠ .E) :
    a.slow.Stamp a.d.U s a.mesh a.limit ∧
    a.Course s a.slow.a a.slow.beats (a.slow.licenses s) := by
  have hd : a.slow.a ∈ a.active := by
    rw [a.slow_a]
    unfold active
    cases e : a.tier
    · exact (late e).elim
    all_goals exact h.timing.act_days

  obtain ⟨l, delay, reach⟩ := a.slow_pos
  obtain ⟨ad, span, tiny, allowed, price⟩ := a.slow_size
  have norm_eq (i) (hi : i ∈ a.slow.beats.keys) :
      ‖a.slow.beats.rate i‖ = ‖a.slow.l‖ := norm_slowBeats hi

  have g : a.Course s a.slow.a a.slow.beats (a.slow.licenses s) :=
    course hd ad norm_eq (time := 100 * a.slow.reach) (by trop [span])

  exact ⟨{
    a := h.timed.in_long hd
    launch := by rw [h.launch, a.slow_a]; exact h.timing.before
    b := by rw [a.slow_b]; exact (h.timed.exposed last_exposed).1
    end_le := by rw [a.slow_a, a.slow_b]; exact h.act_scan.2
    l_pos := l
    reach_pos := reach
    delay_pos := delay
    sizes := ⟨tiny, span.symm ▸ a.one_sep, ad.one⟩
    prices := max_le (max_le allowed (span.le.trans a.sep_limit)) ad.2
    addresses _ ht le := (col_lt reach.le ((h.after hd ht le).trans_le span.ge)).le
    resolves := h.resolves g
    regimes t ht := by
      rcases le_total (a.deep t) a.sep with low | far
      · exact Or.inl ((h.near hd ht low).1.trans_lt price)
      · refine Or.inr ⟨h.before hd far, fun i hi =>
          lt_of_le_of_lt ?_ (h.far hd ht far (g.rate hi))⟩
        rw [norm_eq i hi, span]
  }, g⟩

end Profile

/-! ## Fast sale -/

variable (a)

abbrev freq := cpowN (deskChoice a.tier).light

/-- Chirp in the scalar window test. A fixed-label `air`, with desk frequency. -/
abbrev fast (len : 𝓡) : Chirp :=
  ⟨Slot.phi 0.001, Slot.phi 0.40,
    a.freq / len, lag, a.freq⁻¹, a.tier.tall⟩

def Length (len : 𝓡) : Prop :=
  0 < len ∧ max ‖len‖ ‖len⁻¹‖ ≤ price 300

variable {len : 𝓡}

lemma budget_big : price 300 < budget a.tier := by
  cases a.tier <;> tfast

lemma budget_one : 1 < budget a.tier := lt_of_le_of_lt (by tfast) a.budget_big

lemma taller : ‖a.tier.tall‖ < (budget a.tier)⁻¹ ^ 1000 := by
  cases a.tier <;> tfast

lemma margin : (budget a.tier * a.sep) ^ 10 * price 300 < ‖a.freq‖ ∧
    ‖a.freq‖ * price 300 ≤ a.limit ∧
    ‖a.freq⁻¹‖ < ‖a.tier.tall‖ ^ 4 := by
  unfold sep freq limit
  cases a.tier <;> refine ⟨?_, ?_, ?_⟩ <;> tfast

lemma fast_size (hl : Length len) :
    (budget a.tier * a.sep) ^ 10 < ‖(a.fast len).l‖ ∧
    max ‖a.freq⁻¹‖⁻¹ ‖(a.fast len).l‖ ≤ a.limit ∧
    ‖(a.fast len).l‖ * ‖a.freq⁻¹‖ ≤ budget a.tier := by
  refine ⟨?_, ?_, ?_⟩
  · trop [a.margin.1, a.one_sep, a.budget_one, hl.2, norm_pos_iff.mpr hl.1.ne']
  · trop [a.margin.2.1, hl.2, show 1 ≤ price 300 by tfast]
  · trop [hl.2, a.budget_big]

variable {a}

omit [FarApart] in
lemma Calibrated.rapid (cal : Calibrated s len) (t) (ht : t ∈ watch) :
    1 - lag ≤ (s.shape t).D * (a.fast len).l * (a.fast len).w := by
  have eq : (a.fast len).l * (a.fast len).w = len⁻¹ := by
    exact div_mul_eq_mul_div .. |>.trans (by rw [mul_inv_cancel₀ (cpowN_pos _).ne', one_div])
  rw [mul_assoc, eq, ← div_eq_mul_inv]
  apply sub_le_comm.mp
  exact (col_lt slowing.1.le (by rw [slowing.2.2, norm_sub_rev]; exact cal _ ht)).le

omit [FarApart] in
lemma bulb_length [Material.Farm] [Badge] [Lamp] {x} (hx : x ∈ yard 8) (i) : Length (bulbQ i x) := by
  have g := Lamp.bulbQ i
  have h := g.fees _ hx
  exact ⟨g.pos _ hx, max_le h.1.norm h.2.norm⟩

namespace Profile
variable (h : a.Profile s)
include h

/-- For the license and wide-window tests we don't even need calibration. -/
lemma fast_sale [Material.Farm] [Badge] [Lamp] (hl : Length len) :
    let lane := a.fast len
    (Calibrated s len → lane.Stamp a.d.U s a.mesh a.limit (budget a.tier)) ∧
    a.Course s lane.a lane.beats (lane.licenses s) := by
  intro lane
  have hd : lane.a ∈ a.active := h.timed.scan_active scan_a
  have stop : lane.b ∈ a.d.U := h.timed.in_long (h.timed.scan_active scan_b)
  have length := (h.after hd stop scan_ab.le).le

  obtain ⟨rapid, prices, clock⟩ := a.fast_size hl
  have norm_eq (i) : ‖lane.beats.rate i‖ = ‖lane.l‖ := norm_fastBeats _ slowing i
  have ad : a.Admissible lane.l :=
    ⟨by trop [rapid, a.budget_one, a.one_sep], (max_le_iff.mp prices).2⟩
  have g : a.Course s lane.a lane.beats (lane.licenses s) :=
    course hd ad (fun i _ => norm_eq i) length

  exact ⟨fun cal => {
    a := h.timed.in_long hd
    launch := h.launch.le.trans (h.timing.before.trans h.act_scan.1)
    b := stop
    end_lt := scan_ab
    l_pos := div_pos (cpowN_pos _) hl.1
    width_pos := inv_pos.mpr (cpowN_pos _)
    taller_pos := cpowN_pos _
    one_lt := a.budget_one
    slower := slowing
    higher := a.taller
    fast := a.margin.2.2
    prices := prices
    clock_bound := clock
    rapid := cal.rapid
    resolves := h.resolves g
    separated t ht _ := by
      rcases le_total (a.deep t) a.sep with low | far
      · exact Or.inl (((max_le_iff.mp (h.near hd ht low).1).1).trans_lt
          (by trop [rapid, a.budget_one, a.one_sep]))
      right
      rcases lt_or_ge (‖lane.l‖ * a.sep) ‖(s.shape t).r‖ with big | small
      · left
        apply lt_of_le_of_lt _ big
        change ‖lane.l‖ * (‖a.tier.tall‖ * budget a.tier ^ 5) ≤ _
        trop [a.taller, a.budget_one, a.one_sep]
      right
      intro i hi
      have dist := h.far hd ht far (g.rate hi)
      rw [norm_eq] at dist
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left length (norm_nonneg _))
        ((lt_max_iff.mp dist).resolve_right small.not_gt)
  }, g⟩

end Profile

/-! ## Wide Q gauges -/

namespace Profile
variable (h : a.Profile s) (k : a.tier = .K) (rate : a.Admissible L)
include k rate

lemma width : ‖L‖ * a.sep ^ 5 ≤ ‖widthQ L‖ ∧ ‖widthQ L‖ ≤ a.meshCap := by
  rw [widthQ, norm_mul]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (norm_nonneg _),
    (mul_le_mul_of_nonneg_right rate.2 (norm_nonneg _)).trans ?_⟩
  · unfold sep; rw [k]; tfast
  · unfold limit meshCap; rw [k]; tfast

include h

/-- As the clock runs, costs that we can bill against slope width + displacement + gap.
This also slides through the near regime, thanks to ample width. -/
lemma through (hd : d ∈ a.active) {t} (ht : t ∈ a.d.U) : a.Peak s L d t := by
  rcases le_total (a.deep t) a.sep with near | high
  · obtain ⟨ticks, pays⟩ := (h.near hd ht near).2
    have cover : ‖L‖ * a.sep ^ 5 ≤ fee * addr s L d t := by
      unfold addr
      trop [(width k rate).1, a.one_sep, show 1 ≤ fee by tfast]
    have bill {x : 𝓡} (b : ‖x‖ ≤ a.sep ^ 5) : ‖L * x‖ ≤ fee * addr s L d t := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans cover
    rw [max_le_iff] at ticks
    exact ⟨bill ticks.1, bill ticks.2, pays.mono
      ((le_mul_of_one_le_left (by trop [a.one_sep]) rate.one).trans cover)⟩
  obtain ⟨jump, pays⟩ := h.separation hd ht high rate h.full
  have cover : a.loss ^ 8 * apart s L d t ≤ fee * addr s L d t :=
    mul_le_mul (by unfold loss; rw [k]; tfast) (le_max_right ..) apart_nonneg (by tfast)
  have cover' := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ a.one_loss (by decide : 3 ≤ 8)) apart_nonneg).trans cover
  exact ⟨by rw [norm_mul]; exact jump.trans cover',
    (h.momentum hd ht high rate h.full).trans cover, pays.mono cover'⟩

lemma gauge [Material.Farm] [Badge] [Lamp] (hd : d ∈ a.active) : a.Gauge s L d where
  through _ ht := h.through k rate hd ht
  cheap cool _ ht high _ near := by
    have far : a.sep ≤ _ := le_trans (by unfold sep; rw [k]; tfast) high
    refine (h.shift hd ht far rate (cool.cheap k) (near.trans ?_)).trans
      (mul_le_mul_of_nonneg_right (by tfast) (le_max_of_le_left (norm_nonneg _)))
    rw [widthQ, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_min
      (by unfold b; rw [k]; tfast)
      (le_trans (by tfast) high)) (norm_nonneg _)
  stamp := by
    rw [← show a.mesh = meshQ by unfold mesh; rw [k]]
    exact h.vintage rate (h.center hd rate).le (width k rate).2
      (by trop [rate.one, a.one_sep, (width k rate).1])

end Profile

/-! ## Assignment by tier -/

namespace Profile

variable (h : a.Profile s) [Material.Farm] [Badge] [Lamp]
include h

lemma isolated (early : a.tier ≠ .K) : a.RealI s ∧ a.CellarI s := by
  have mesh : a.mesh = meshP := choice early _ _
  have lim : a.limit = price 354 := choice early _ _
  have play (x) : (chirpI a.d).atLabel x = a.fast bulbI := by
    unfold chirpI fast freq tier
    cases b : a.d.tier
    · rfl
    · rfl
    · cases early b
  have len : Length bulbI := ⟨Slot.rStar_pos, by tfast⟩
  obtain ⟨stamp, g⟩ := h.fast_sale len
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun x i hi => ?_⟩
  · rw [play, ← mesh, ← lim]
    exact stamp
  · rw [play]
    exact h.fitsP g early
  · change Vintage.Stamp s (((chirpI a.d).atLabel x).beats.rate i) _ _ _ _
    rw [play, ← mesh]
    have one : 1 ≤ ‖widthP‖ := by tfast
    have wide := (cap_width early).ge
    exact h.vintage (g.rate hi) (by simpa using (norm_nonneg _).trans wide) wide one

end Profile

namespace Profile
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore] [BufferedCylinder.Signal]
  [BufferedCylinder.Appointment] [LaunchLabels.Address] [Material.Farm] [Badge] [Lamp]
variable {c : Cargo}

lemma ordinary (h : (bookP c).Profile s) : (bookP c).RealO s := by
  have early : (bookP c).tier ≠ .K := show Tier.P ≠ .K by decide
  have late : (bookP c).tier ≠ .E := show Tier.P ≠ .E by decide
  obtain ⟨stamp, g⟩ := h.slow_sale late
  exact ⟨stamp, h.fitsP g early⟩

lemma sale [WindingPlacement.Interlude] (h : (bookK c).Profile s) (x) (hx : x ∈ yard 8) :
    (bookK c).RealQ s x := by
  have k : (bookK c).tier = .K := rfl
  have late : (bookK c).tier ≠ .E := show Tier.K ≠ .E by decide
  obtain ⟨slow, g⟩ := h.slow_sale late
  have fast (i) := h.fast_sale (bulb_length hx (cyan i))
  refine ⟨slow, fun i => (fast i).1, ?_, ?_, ?_⟩
  · intro i b hb q hq
    simp only [Almanac.fits, rateQ, anchorQ, both, ord, Fin.addCases_left]
    exact g.fitsQ k hb hq
  · intro i b hb q hq
    simp only [Almanac.fits, rateQ, anchorQ, both, cyan, Fin.addCases_right]
    exact (fast i).2.fitsQ k hb hq
  · refine Fin.addCases (m := 3) (n := 3) (fun i => ?_) (fun i => ?_)
    · simp only [rateQ, anchorQ, topQ, both, Fin.addCases_left]
      exact fun _ hb => h.gauge k (g.rate hb) g.anchor
    · simp only [rateQ, anchorQ, topQ, both, Fin.addCases_right]
      exact fun _ hb => h.gauge k ((fast i).2.rate hb) (fast i).2.anchor

end Profile
end Almanac

open Almanac Filter

public theorem timingStep :
    WStep (FarApart GridOK BufferedCylinder.Dates Calendar Routes
      BufferedCylinder.PaidOK ShortGates Depth₁ Depth₂ Atlas.DipOrder
        LaunchLabels.Address Lamp)
      (: TimeStamps) := by
  filter_upwards
  intros
  exact {
    e := (duo_current _).timed
    p := (strip_current _).timed
    k := (k_current _).timed
    watched := watch_scan.trans scan_exposed
    rise := fun _ => at_rise
    duo := fun est => Profile.isolated ⟨duo_current _, est⟩ (show Tier.E ≠ .K by decide)
    strip := fun {c s} est =>
      let h : (bookP c).Profile s := ⟨strip_current _, est⟩
      ⟨(h.isolated (show Tier.P ≠ .K by decide)).1, h.ordinary⟩
    q := fun est => Profile.sale ⟨k_current _, est⟩
  }

end PressureFeedback.LeadingFrame.Stamp

end

end OAI.MathematicalPhysics.NavierStokes
