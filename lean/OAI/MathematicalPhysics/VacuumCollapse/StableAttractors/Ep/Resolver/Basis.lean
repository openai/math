module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Surface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.Put
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCPAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber

/-!
# Common estimates

* Working subregions, levels, prices, sensor patch (`port_bay`).
* Step wages, slot clocks, starter `Bond` and zero-stroke info.
* At plot centers: exact cancellation in `host`, consequences for
  temporal range of metrics (`SafeValue`).
* Observer calculus: `Like` germ identities; `Seen` estimate algebra
  and `Zoom` steps for transferring estimates. Fixed chart estimates
  via zero plots (`fixed_fit`).
* Level 50 wedge and applications of shell pricing (`Rich`).
  For example `wedge_band`: suppose we have `Rich` on that wedge
  up to order n. For a band with m cheap orders,
  pay `charge + (m-n)₊ * 2p` on top.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false
set_option synthInstance.maxSize 512

-- We work in uniform context (`Ladder`, `Buffer`, `Basis`) for convenience;
-- not minimizing hypotheses for internal steps.

set_option linter.unusedSectionVars false

open scoped Accelerate

public section
noncomputable section

open scoped Dominance Price
open ER Wedge Packet Filter Topology Function

section
variable [Epoch]

lemma tuned_unit : Ev (‖tuned‖ ≤ 1) := Ev.all tuned_norm

variable [Basis]

lemma stories : UncutBook tuned := Basis.uncut_ _ tuned_unit
lemma tapes : TapeBook tuned := Basis.tape_ _ tuned_unit

variable [Ladder] [Buffer] {x y : ℋ Event}

/-! ## Working region -/

open Cyl hiding radial
open Splice

lemma level_top : (100 : ℝ) ∈ levels := by constructor <;> norm_num
lemma level_on : (95 : ℝ) ∈ levels := by constructor <;> norm_num

lemma chart_left : Ev (LeftInverse chartInv chart) := by
  obtain ⟨_, h⟩ := Basis.wedge.geom
  exact h.mono fun h => h.left

lemma chart_right : Ev (LeftInverse chart chartInv) := by
  obtain ⟨_, h⟩ := Basis.wedge.geom
  exact h.mono fun h => h.right

lemma On.wet (h : On x) : Wet x := by
  obtain ⟨_, hg⟩ := Basis.wedge.point
  evt [h, hg] with h g
  exact (g.drum_pair level_on level_top (by norm_num)).wedge h

lemma On.strict (h : On x) (hp : Ev (x ∈ ocean.punct)) :
    Ev (∀ᶠ y in 𝓝 x, y ∈ ocean.wedge) := by
  obtain ⟨_, hg⟩ := Basis.wedge.point
  evt [h, hg, hp] with h g hp
  exact mem_interior_iff_mem_nhds.mp
    ((g.drum_pair level_on level_top (by norm_num)).strict ⟨h, hp⟩)

lemma chart_time [Cur] (x : Event) : chart x 0 = x 0 := rfl

abbrev Full (x : ℋ Event) := Ev (x ∈ ocean.toDrum.full)

lemma Wet.full (h : Wet x) : Full x :=
  h.mono fun h => h.1

lemma Zoned.cove (h : Zoned x) :
    Ev (x ∈ ocean.cove (20 * ocean.toDrum.tail)) := by
  evt [h, ocean_sound, ocean_good.radi] with h s r
  exact s.cove_mono (by rw [r]; linarith only [s.tail_pos]) h

lemma Zoned.full (h : Zoned x) : Full x := by
  evt [h.cove, ocean_sound] with h s
  exact interior_subset (s.cove_full h)

lemma Full.aligned (h : Full x) : Ev (x ∈ tube 1) :=
  Ev.mono h fun h => h.1

lemma Full.lab (h : Full x) : Ev (chart x ∈ tube 1) := by
  obtain ⟨_, hr⟩ := Basis.wedge.point
  have cv : Cv (chart x - station.orbit.phi x) 0 := by
    rw [cv_zero_iff]
    have c := Basis.wedge.close x
    simp only [dist_eq_norm_sub] at c
    dominance only [c]
  have rc : Continuous rad := continuous_len.comp X.continuous_tail
  have ht := (cv.post rc.continuousAt).ev (gt_mem_nhds (by norm_num [rad] : rad 0 < 0.1))
  evt [hr, h, ht] with r h e
  have hw : station.orbit.phi x ∈ work 100 :=
    (r.drum level_top).full ▸ ⟨x, h, rfl⟩
  have hs : rad (station.orbit.phi x) ≤ 0.3 := (r.work 100 level_top).small hw
  change rad (chart x) ≤ 1
  rw [← sub_add_cancel (chart x) (station.orbit.phi x), rad, X.tail_add]
  exact (len_add_le _ _).trans ((add_le_add e.le hs).trans (by norm_num))

private lemma port_region {a : ℝ} (ha : a ∈ levels)
    (hp : Ev (chart x ∈ readPatch)) :
    Ev (x ∈ (drum a).wedge \ (drum a).cove (20 * rimTail)) := by
  obtain ⟨_, g⟩ := Basis.wedge.geom
  obtain ⟨_, hr, r⟩ := Basis.access
  evt [hp, g, r] with hp g r
  obtain ⟨y, hy, e⟩ := r a ha _ hp _ g.near (Metric.mem_closedBall_self hr.le)
  exact g.left.injective e ▸ ⟨hy.1.1, hy.2⟩

lemma port_on (hp : Ev (chart x ∈ readPatch)) : On x :=
  (port_region level_on hp).mono fun h => h.1

lemma Zoned.dry (hz : Zoned x) : Ev (chart x ∉ readPatch) :=
  Ev.not_iff.mpr fun hp => by
    obtain ⟨_, h, k⟩ := ((port_region level_top hp).and hz.cove).exists
    exact h.2 k

lemma port_bay (hp : Ev (chart x ∈ readPatch)) : Bay x :=
  ⟨(port_on hp).wet, not_not.mp fun h => Ev.not_iff.mp (Zoned.dry (zone_of_near h)) hp⟩

lemma fresh_or_deep (x : ℋ Event) : Fresh x ∨ Deep x :=
  or_iff_not_imp_left.mpr fun h => by dominance only [h]

lemma Tiny.deep (h : Tiny x) : Deep x := by dominance only [h]

lemma Fresh.not_tiny (h : Fresh x) : ¬ Tiny x := by dominance only [h]

lemma Polar.pos (h : Polar x) : Ev (0 < ocean.ρ x) := ocean_good.rho_pos h

lemma Polar.bd (h : Polar x) : K.Bd 0 (ocean.ρ x) := by
  dominance only [h.rho_wheel, wheel_hi x]

lemma Polar.size (h : Polar x) : K.g.Dom (size x) (ocean.ρ x) :=
  active_size h.active

lemma Mid.small (h : Mid x) : ¬ K.Lo 0 (ocean.ρ x) := by
  dominance only [rho_size x, h.2]

lemma nontiny_lo (h : ¬ Tiny x) : K.Lo (-1.2*p) (size x) := by dominance only [h]

lemma punct_tiny (h : ¬ Tiny x) : Ev (x ∈ ocean.punct) :=
  punct_of_pos (by dominance only [h, size_nonneg x])

lemma Wet.region (h : Wet x) (hf : ¬ Far x) (ht : ¬ Tiny x) : Mid x ∨ Below x := by
  by_cases ha : Ev (x ∈ ocean.active)
  · exact .inl ⟨ha.and (punct_tiny ht), hf⟩
  exact .inr (bottom_of_near hf h ha)

/-! ## Caps and rates -/

lemma rates_alpha (i : Fin 2) : rates.α i ∈ Set.Icc (0 : ℝ) 0.1 := by
  have h : |rates.α i - α| < α ^ 3 := Basis.good.near i
  constructor <;> price only [h]

lemma density_lo : root - (1 : ℝ) ≤ density := by
  unfold density Source.m Rates.s
  rw [Basis.rate]
  change _ ≤ Ep.s - _ - _
  linarith only [(rates_alpha 0).2, (rates_alpha 1).2, abs_lt.mp s_close]

lemma Mode.cap_solver (m : Mode) : K.g.Dom m.cap (H.val ^ σSolver) := by
  have h : Ev (m.cap ≤ H.val ^ σSolver) := m.bounds.mono fun h => h.2
  have hp : Ev (1 ≤ m.cap) := m.good.one_le
  dominance only [hp, h]

lemma Mode.box_H (m : Mode) (hx : Polar x) (i : Fin 4) :
    K.g.Dom (m.slow.cap x i) H.val := by
  refine (m.good.cap_stripe hx i).trans ?_
  have h : Ev (H.val ^ (-0.98 : ℝ) ≤ m.slow.wid x) :=
    Basis.stripes.mono fun h => (h _ _).1
  dominance only [h]

/-! ## Tips and optical fronts -/

lemma shade_case (hon : On x) (hz : Zoned x)
    (hedge : Ev (-0.7 * rimWidth * ocean.ρ x ≤ ocean.v x))
    (ht : Tipped x) : ¬ Far x := by
  have hi : Ev (|ocean.v x| ≤ 2 * rimWidth * ocean.ρ x) := by
    evt [hon.wet, hz.cove, ocean_sound, hedge, Basis.wedge.widthPos, rho_nonneg x]
      with h z s hl hp hr
    have hu := (s.wedge_on_cove z).mp h
    change ocean.v x ≤ ocean.ρ x *
      (0.01 * 100 * rimWidth - (ocean.ρ x) ^ (barrierExp rates)) at hu
    price only [hp, hr, hl, hu]
  have hr := rho_nonneg x
  unfold Far
  simp only [size_eq]
  unfold Tipped Fourth.Drop.Tip.L' at ht
  dominance only [hi, hr, ht, Basis.wedge.widthMag]

section
open Fourth.Opt

lemma on_58 (h : Ev (x ∈ (drum 58).wedge)) : On x := by
  obtain ⟨_, hg⟩ := Basis.wedge.point
  evt [hg, h] with g h
  have : (58 : ℝ) ∈ levels := by constructor <;> norm_num
  exact (g.drum_pair this level_on (by norm_num)).wedge h

lemma profile_bulk (h : Profile.bulk x) : On x ∧ Far x := by
  refine ⟨on_58 h.1, far_iff.mpr ?_⟩
  have : K.Lo 0 ‖ocean.rel x‖ := h.2
  dominance only [this]

lemma profile_front (h : Profile.front x) :
    On x ∧ ¬ Far x ∧ Fresh x ∧ ¬ Deep x ∧ Ev (0 < ocean.ρ x) := by
  have hl : Ev (H.val ^ (-Epoch.big 47_120_000) ≤ ocean.ρ x) :=
    h.2.mono fun h => h.2.1
  have hf : ¬ K.Lo 0 ‖ocean.rel x‖ := h.1
  refine ⟨on_58 (h.2.mono fun h => h.1),
    mt far_iff.mp (by dominance only [hf]), ?_, ?_, ?_⟩
  all_goals dominance only [hl, rho_nonneg x, rho_size x]

lemma profile_cap : K.g.Dom Mode.low.cap profileCap := by
  change K.g.Dom RI _
  unfold RI profileCap
  dominance only

lemma profile_cost (h : Profile.front x) (i : Fin 4) :
    K.g.Dom Mode.low.cap (Profile.cost x i) := by
  obtain ⟨_, hf, _, _, hp⟩ := profile_front h
  cases i using Fin.cases with
  | zero => exact profile_cap
  | succ i => cases i using Fin.cases with
    | zero => exact profile_cap
    | succ i =>
      change K.g.Dom _ (profileCap / ocean.ρ x ^ (1/2 - rates.α i))
      dominance only [hp, ocean_good.rho_le (zone_of_near hf), profile_cap, (rates_alpha i).2]

lemma profile_box (hp : Polar x) (i : Fin 4) :
    K.g.Dom (Mode.low.slow.cap x i) (Profile.cost x i) := by
  cases i using Fin.cases with
  | zero => exact profile_cap
  | succ i =>
    cases i using Fin.cases with
    | zero => exact profile_cap
    | succ i =>
      change K.g.Dom (min (Mode.low.cap / ocean.ρ x ^ (1/2 - rates.α i))
        (Mode.low.slow.wid x)⁻¹) (profileCap / ocean.ρ x ^ (1/2 - rates.α i))
      have hb : Ev (1 ≤ Mode.low.cap) := Mode.low.good.one_le
      have hw : Ev (0 < Mode.low.slow.wid x) := Mode.low.good.pos.mono fun h => h _ _
      dominance only [hp.pos, hb, hw, profile_cap]

end

/-! ## Wages -/

abbrev Close (t u : ℋ ℝ) := ordinary.Dom (t-u) 1

/-- A `StepEnv` with strengthened `near`: tolerate any ordinary bounded offset. -/
structure Step (w : ℋ Wage) : Prop where
  pos : Ev (∀ t, 0 < w t)
  near {t u : ℋ ℝ} : Close t u → K.g.Dom (w t) (w u)
  past {t u : ℋ ℝ} : Ev (t ≤ u) → K.g.Dom (w t) (w u)

variable {t u v γ : ℋ ℝ}

lemma Close.of_eq (h : Ev (t = u)) : Close t u := by
  refine Gauge.Dom.of_le ?_
  evt [h] with h
  simp [h]

lemma Close.refl (t : ℋ ℝ) : Close t t := Close.of_eq (Ev.all rfl)

lemma Close.symm' (h : Close t u) : Close u t := by
  simpa only [neg_sub] using Gauge.Dom.neg h

lemma Close.compose (h : Close t u) (k : Close u v) : Close t v := by
  simpa using Gauge.Dom.add h k

namespace Step

variable {w z : ℋ Wage}

lemma step (h : Step w) : K.g.StepEnv w where
  pos := h.pos
  near hy := h.near (by dominance only [hy])
  past := h.past

lemma positive (h : Step w) (t : ℋ ℝ) : Ev (0 < w t) := h.pos.mono fun h => h _

lemma const {b : ℋ ℝ} (hb : Ev (0 < b)) : Step (fun _ => b) where
  pos := hb.mono fun h _ => h
  near _ := .refl
  past _ := .refl

lemma mul (h : Step w) (k : Step z) : Step (fun t => w t * z t) where
  pos := by
    evt [h.pos, k.pos] with a b
    exact fun t => mul_pos (a t) (b t)
  near e := (h.near e).mul (k.near e)
  past e := (h.past e).mul (k.past e)

end Step

lemma pay_pos (b : ℝ) : Ev (0 < pay b) :=
  Ev.all <| Real.rpow_pos_of_pos K.pos _

lemma wage (h : Weight γ) : Step (envelope γ) where
  pos := Ev.all fun _ => Real.exp_pos _
  near {t u} e := by
    obtain ⟨a, ha⟩ := h.bounded
    obtain ⟨C, hC⟩ := e
    have hm : ordinary.Dom (envelope γ t) (envelope γ u) := by
      refine ⟨Real.exp (a*C), ?_⟩
      evt [h.nonneg, ha, hC] with hn hb hc
      unfold envelope
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
        ← Real.exp_add, Real.exp_le_exp]
      price only [hn, hb, hc]
    dominance only [hm]
  past e := .of_le (by
    evt [h.nonneg, e] with h e
    simp [envelope, mul_le_mul_of_nonneg_left e h])

lemma wage_rate (h : Weight γ) (b : ℝ) : Step (rate γ b) :=
  (wage h).mul (.const (pay_pos b))

lemma wage_cost (h : Weight γ) (j : Fin 2) : Step (fun t => Winding.cost γ t j) :=
  Step.mul (.const (Ev.all <| Real.rpow_pos_of_pos H.pos _)) (wage h)

lemma wage_zero (h : Ev (γ = 0)) (t : ℋ ℝ) : Ev (envelope γ t = 1) := by
  evt [h] with h
  simp [envelope, h]

lemma cost_pc (γ t : ℋ ℝ) (i : Fin 2) :
    K.g.Dom (Winding.cost γ t i) (Winding.pc γ t i) := by
  unfold Winding.cost Winding.pc Winding.slack
  dominance only

lemma inflate_price (γ t : ℋ ℝ) (i : Fin 2) :
    K.g.Dom (Harness.inflate (Winding.cost γ t) i) (pricePC γ t i) := by
  change K.g.Dom (pay _ * Winding.cost γ t i) _
  unfold Winding.cost Winding.slack pricePC rate
  dominance only

lemma pc_price (γ t : ℋ ℝ) (i : Fin 2) :
    K.g.Dom (Winding.pc γ t i) (pricePC γ t i) := by
  unfold Winding.pc pricePC rate
  dominance only

lemma cost_price (γ t : ℋ ℝ) (i : Fin 2) :
    K.g.Dom (Winding.cost γ t i) (pricePC γ t i) :=
  (cost_pc γ t i).trans (pc_price γ t i)

/-! ## Season clocks -/

variable {i : ℋ BID} {b : ℋ Birth}

lemma slot_time (h : Timed b) (hs : Ev (t ∈ b.season)) : K.Bd 0 (b.slot-t) := by
  have he : Ev (|b.slot-t| ≤ 2 * (1.1 * Ep.s * p * Real.log K.val)) := by
    evt [hs, h.localize, h.time] with h s e
    have he : b.slot ∈ b.span :=
      ⟨by linarith only, by linarith only [e.1, e.2.1]⟩
    have hl := s (e.2.2 he)
    exact abs_le.mpr ⟨by linarith only [hl.1, (s h).2], by linarith only [hl.2, (s h).1]⟩
  dominance only [he, K.log_mag]

/-- In season, the slot is within subpower time of observation;
used to control scalar dial drift. To compare the *wages*, though,
we use the one-sided clock (see `Step.season`). -/
lemma slot_stamp (hi : Born i) (hs : Ev (t ∈ (birth i).season)) (hu : Close t u) :
    K.Bd 0 ((birth i).slot-u) := by
  simpa using (slot_time (Basis.roster_.timed hi) hs).add (show K.Bd 0 (t-u) by dominance only [hu])

lemma Close.add_const (t : ℋ ℝ) (c : ℝ) : Close (t+c) t := by
  unfold Close
  simp only [add_sub_cancel_left]
  exact Gauge.Dom.const _

lemma Step.season {w : ℋ Wage} (h : Step w) (ht : Ev (t ∈ b.season)) :
    K.g.Dom (w b.slot) (w t) := by
  refine (h.past ?_).trans (h.near (Close.add_const t 10))
  evt [ht] with ht
  linarith only [ht.1]

end

/-! ## Supplying the `Bond` -/

section
variable [Epoch] [Ladder] [Buffer] [Basis]
variable {m : Mode} {γ t τ : ℋ ℝ} {s : ℋ Strokes} {Q : ℋ Bobbin} {pc : ℋ Pay}
variable {i : ℋ BID}

lemma Bond.at_time (h : Bond m pc s τ) (ht : Close t τ) : Bond m pc s t where
  rig := h.rig
  put hi hs _ he := h.put hi hs (Close.compose he ht)

lemma slow_letter {a w : ℋ ℝ} (hi : Born i) (hs : Ev (slowID i = true)) (ha : K.g.Dom a w) :
    Stitch.Put (birth i).parcel (a • letter i) w := by
  simpa only [mul_one] using (Basis.shelf_.slow hi hs).scale_real ha

/-- Get the local Bond regime everywhere for actual strokes (`Sew`),
with our ordinary slow-stage plot costs. Later, comparing with the reference,
we'll use just one observation time, but with a cheaper price. -/
lemma bond_of (hw : Weight γ) (h : ∀ j, Sew m γ (s j)) (τ : ℋ ℝ) :
    Bond m (Winding.cost γ) s τ where
  rig j := (h j).rig
  put {i} hi hs {t} _ he j := by
    obtain ⟨σ, e⟩ := (h j).sends
    let t₀ : ℋ ℝ := (birth i).slot
    have hc : K.g.Dom (envelope γ t₀) (Winding.cost γ t j) := by
      unfold Winding.cost Winding.slack
      exact ((wage hw).season he).trans (by dominance only)
    have hl := slow_letter hi hs ((e.size t₀).trans hc)
    have hu : K.g.Dom (Stitch.margin * envelope γ t₀) (Winding.cost γ t j) := by
      unfold Stitch.margin
      dominance only [hc]
    simpa [t₀] using ((e.put hi).widen hu).plus hl

lemma Fabric.bond (h : Fabric m γ s Q) (τ : ℋ ℝ) :
    Bond m (Winding.cost γ) s τ :=
  bond_of h.weight h.sew τ

lemma Fabric.rig (h : Fabric m γ s Q) : Rigged m (Winding.cost γ) s :=
  (h.bond 0).rig

lemma Rigged.healthy (h : Rigged m pc s) : Harness.Healthy m pc s.atQ :=
  Basis.align.healthy h

lemma Rigged.near (h : Rigged m pc s) (ht : Close t τ) (j : Fin 2) :
    K.g.Dom (pc t j) (pc τ j) :=
  (h j).near ht

lemma weight_zero : Weight 0 :=
  ⟨Ev.all le_rfl, 0, Ev.all le_rfl⟩

lemma Rig.zero {w : ℋ Wage} (h : Step w) : Rig m w 0 where
  step := h.step
  near := h.near
  tiny := Spool.Tiny.zero
  msg := Ev.all rfl
  small _ := Gauge.Sym.zero
  scale _ := Gauge.Dom.zero

lemma Gradual.zero : Gradual γ 0 where
  size _ := Gauge.Dom.zero
  diff _ := by simp only [Pi.zero_apply, sub_self]; exact Gauge.Dom.zero

lemma Sew.zero (h : Weight γ) : Sew m γ 0 where
  rig := Rig.zero (wage_cost h 0)
  small _ := Gauge.Sym.zero
  scale _ := Gauge.Dom.zero
  sends := ⟨0, .mk Gradual.zero fun _ => by
    simp only [Pi.zero_apply, zero_smul, sub_zero]
    exact Stitch.Put.nil⟩
  extra _ := CPAt.zero

/-! ## Centers -/

omit [Ladder] [Buffer] [Basis] in
lemma Strokes.at_zero (s : Strokes) : s.atQ 0 = 0 := by
  simp [atQ]

omit [Ladder] [Buffer] [Basis] in
lemma Strokes.at_single (s : Strokes) (i : Fin 2) (a : ℝ) :
    s.atQ (Pi.single i a) = a • s i := by
  fin_cases i <;> simp [atQ]

section
variable [Cur]

lemma draft_zero : (0 : Stroke).draft = uDraftOn tuned := add_zero _

lemma msg_zero : (0 : Stroke).msg = letter := add_zero _

lemma law_zero {s : Stroke} (h : s.M = 0) :
    s.law = station.law .inner := by
  simp [Stroke.law, h, lawPlus, scaleAux_zero]

lemma Strokes.chart_zero (s : Strokes) : s.chartP 0 = chart := by
  rw [chartP, s.at_zero, draft_zero]
  rfl

lemma Strokes.back_zero (s : Strokes) : s.backP 0 = chartInv := by
  rw [backP, s.at_zero, draft_zero]
  rfl

lemma Strokes.law_zero (s : Strokes) : s.law 0 = station.law .inner := by
  rw [law, s.at_zero, Resolver.law_zero rfl]

end

namespace Strokes
variable (s : ℋ Strokes)

lemma move_zero : Ev (s.move 0 = id) := by
  evt [chart_left] with h
  rw [move, s.back_zero]
  exact funext h

lemma reference_zero : Ev (Harness.refP s.atQ 0 = hearth) := by
  evt [Basis.align.base] with h
  rw [Harness.refP, s.at_zero, h.1]

lemma stage_zero : Ev (∀ b, Harness.atB s.atQ b 0 = hearth) := by
  evt [Basis.align.base] with h
  intro b
  rw [Harness.atB, s.at_zero, h.2.1]

lemma regular_zero : Ev (s.regular 0 = gPartOn tuned) := by
  evt [Basis.align.base] with h
  rw [regular, s.at_zero]
  exact h.2.2

lemma cert_zero : Ev (s.cert 0 = (uDraftOn tuned).accPart (uPartOn tuned)) := by
  evt [regular_zero s] with h
  change (s.law 0).base.F (s.regular 0) ∘ s.chartP 0 = _
  rw [s.law_zero, s.chart_zero, h]
  rfl

/-- At plot center the per-birth modifications to slow host are zero. -/
lemma host_zero : Ev (s.host 0 = (uDraftOn tuned).lab) := by
  evt [Basis.align.base, tapes.part.trim] with h he
  rw [host, s.at_zero]
  have e (i : BID) : (0 : Stroke).beam i = (0 : Stroke).old i := by
    rw [Stroke.beam, Stroke.old, h.1, h.2.1, msg_zero]
  funext x
  rw [Stroke.host, draft_zero, he]
  rw [funext e, sub_self, add_zero]
  exact add_zero _

lemma raw_zero : Ev (s.raw 0 = (uDraftOn tuned).acc) := by
  evt [host_zero s] with h
  rw [raw, s.law_zero, s.chart_zero, h]
  rfl

lemma center_zero : Ev ((s.shuttle 0).center = uLoomOn tuned) := by
  evt [host_zero s] with h
  change Loom.mk (s.host 0) (s.law 0).base.a (s.atQ 0).draft.conf.pose = _
  rw [h, s.law_zero, s.at_zero, draft_zero]
  rfl

end Strokes

/-! ## Temporal range -/

variable {f g : ℋ (Ten ℝ)} {x : ℋ Event}

lemma SafeValue.congr (h : SafeValue f) (e : Ev (g=f)) : SafeValue g :=
  let ⟨a, c, v⟩ := h
  ⟨a, c.congr_ev (e.mono fun e => e.symm), v⟩

lemma SafeValue.shift (h : SafeValue f) (e : Cv (g-f) 0) : SafeValue g :=
  let ⟨a, c, v⟩ := h
  ⟨a, by simpa using e.add c, v⟩

lemma safe_of (C : ℝ) (h : Ev (Temporal (unpack f) ∧ temporalSize (unpack f) ≤ C)) :
    SafeValue f := by
  obtain ⟨m, hm, cv⟩ := exists_cv_mem (isCompact_temporal 3 C) (x := unpack f) h
  refine ⟨pack m, (cv.post continuous_pack.continuousAt).congr_ev (Ev.all (pack_unpack _)), ?_⟩
  rw [unpack_pack_eq hm.1.isMetric.symm]
  exact hm.1

lemma Zoned.safe (s : ℋ Strokes) (hx : Zoned x) :
    SafeValue (s.regular 0 (chart x)) := by
  obtain ⟨C, h⟩ := tapes.part.temporal
  apply safe_of C
  evt [h, hx, Strokes.regular_zero s, chart_left] with h hx he hi
  rw [he]
  apply h _
  change chartInv (chart x) ∈ _
  rwa [hi x]

lemma host_value (s : ℋ Strokes) :
    Ev (∀ x, chartInv x ∈ ocean.wedge → s.host 0 x = gHostOn tuned x) := by
  evt [Strokes.host_zero s, tapes.part.extends_host, chart_right] with he h hi
  intro x hx
  have e : gHostOn tuned (chart (chartInv x)) = _ := h hx
  rw [hi x] at e
  rw [he, e]
  rfl

lemma Wet.safe (s : ℋ Strokes) (hx : Wet x) :
    SafeValue (s.host 0 (chart x)) := by
  obtain ⟨C, h⟩ := stories.raw.host.regular
  apply safe_of C
  evt [h, hx, host_value s, chart_left] with h hx e i
  rw [e _ (by rwa [i x])]
  obtain ⟨ht, hs⟩ := h (chart x)
  refine ⟨ht.eventually_temporal.self_of_nhds, le_trans ?_ hs⟩
  unfold Ray.size tensor
  rw [add_assoc]
  exact le_add_of_nonneg_right (by positivity)

lemma uncut_safe (x : ℋ Event) : SafeValue (gUOn tuned x) := by
  obtain ⟨C, h⟩ := stories.raw.u.compact
  apply safe_of C
  evt [h, stories.raw.u.regular] with h s
  exact ⟨(s x).1.eventually_temporal.self_of_nhds, h x⟩

end

/-! ## Observation windows -/

section
open scoped EvRW
variable {x y z : ℋ Event} {A B : ℋ (Pic Event)}

lemma Aims.value (h : Aims A x y) : Ev (A 0 x = y) := by
  evt [h] with h
  exact tendsto_nhds_unique ((tendsto_pure_pure _ _).mono_right (pure_le_nhds _))
    (h.mono_left (pure_le_nhds _))

lemma Aims.pull (ha : Aims A x y) (hb : Aims B y z) : Aims (pull B A) x z := by
  evt [ha, hb] with a b
  exact b.comp (continuousAt_fst.prodMk_nhds a)

variable {E : Type} {f g h : ℋ (Pic E)}

namespace Like

lemma refl : Like f f x := Ev.all EventuallyEq.rfl

lemma of_eq (he : Ev (f=g)) : Like f g x := by
  evt [he] with he
  rw [he]

lemma symm (e : Like f g x) : Like g f x :=
  Ev.mono e EventuallyEq.symm

lemma trans (e : Like f g x) (e' : Like g h x) : Like f h x := by
  evt [e, e'] with e k
  exact e.trans k

lemma pull (e : Like f g y) (ha : Aims A x y) :
    Like (pull f A) (pull g A) x := by
  evt [e, ha] with e a
  exact e.comp_tendsto (continuousAt_fst.prodMk_nhds a)

lemma pull_right (e : Like A B x) (f : ℋ (Pic E)) :
    Like (Resolver.pull f A) (Resolver.pull f B) x := by
  evt [e] with e
  filter_upwards [e] with z h using congrArg (f z.1) h

lemma slice (e : Like f g x) : Ev (f 0 =ᶠ[𝓝 x] g 0) := by
  evt [e] with e
  exact e.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)

lemma value (e : Like f g x) : Ev (f 0 x = g 0 x) := by
  evt [e] with e
  exact e.self_of_nhds

variable [AddCommGroup E] {f' g' : ℋ (Pic E)}

lemma add (e : Like f g x) (k : Like f' g' x) : Like (f+f') (g+g') x := by
  evt [e, k] with e k
  exact e.add k

lemma sub (e : Like f g x) (k : Like f' g' x) : Like (f-f') (g-g') x := by
  evt [e, k] with e k
  exact e.sub k

lemma sub_zero (e : Like f g x) : Like (f-g) 0 x := by
  simpa using e.sub (refl (f := g))

end Like

variable {G H J : Glass}
variable {M N : PM} {pc : ℋ (X 2)} {cap : ℋ Event} {r : ℋ ℝ}

lemma Glass.Targets.through (h : G.Targets x) (e : Aims A x y) :
    (G.through A).Targets y := Aims.pull (A := G.read) (B := A) h e

lemma target_port : (port M pc x cap).Targets x := by
  evt []
  exact continuousAt_snd (p := (0, x))

lemma target_flat : (flat M pc x r).Targets x := target_port

lemma target_box [Epoch] : (box M pc x cap).Targets x := by
  evt []
  exact (box_nhds ocean.toDrum x).comp continuousAt_snd

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {w v : ℋ ℝ}

namespace Seen

lemma sym (h : Seen G f w) : K.g.Sym ⊤ (uncurry (pull f G.read)) (0, G.x)
    G.cost w G.mask.left := h

lemma joint (h : Seen (port M pc x cap) f w) : Joint f x := h.sym.uc

lemma mono (h : Seen G f w) (e : K.g.Dom w v) : Seen G f v := h.sym.mono e

lemma congr (h : Seen G f w) (ht : G.Targets x) (e : Like g f x) : Seen G g w :=
  h.sym.congr (e.pull ht)

lemma of_eq (h : Seen G f w) (e : Ev (g=f)) : Seen G g w := by
  refine h.sym.congr ?_
  evt [e] with e
  rw [e]

lemma zero : Seen G (0 : ℋ (Pic E)) w := Gauge.Sym.zero

lemma add (h : Seen G f w) (k : Seen G g w) : Seen G (f+g) w :=
  h.sym.add k.sym

lemma sub (h : Seen G f w) (k : Seen G g w) : Seen G (f-g) w :=
  h.sym.sub k.sym

lemma smul {a : ℋ (Pic ℝ)} (h : Seen G a w) (k : Seen G f v) :
    Seen G (a • f) (w*v) := h.sym.smul k.sym

lemma clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Seen G f w) (L : E →L[ℝ] F) :
    Seen G (fun q x => L (f q x)) w := h.sym.clm L

lemma sum {I : Type} {a : ℋ (I → Pic E)} {S : ℋ (Finset I)}
    (hc : K.Bd 0 (S.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ S) → Seen G (a i) w) :
    Seen G (∑ i ∈ S, a i) w := by
  have hcard : K.g.Dom (S.card : ℋ ℝ) 1 := by dominance only [hc]
  have hh := Gauge.Sym.hsum_one (f := fun i => uncurry (pull (a i) G.read))
    hcard (fun i hi => (h i hi).sym)
  refine hh.congr ?_
  evt []
  exact Eventually.of_forall fun _ => by simp [uncurry, pull, Finset.sum_apply]

lemma value (h : Seen G f w) (ht : G.Targets x) : K.g.Dom (f 0 x) w :=
  h.sym.val.congr ((Aims.value ht).mono fun e => congrArg (f 0) e)

lemma zoom (h : Seen G f w) (k : Zoom G H) : Seen H f w := k h

lemma slice (h : Seen G f w) :
    K.g.Sym ⊤ (f 0 ∘ G.read 0) G.x G.cap w := h.sym.onFiber

lemma of_slice {f : ℋ (Event → E)}
    (h : K.g.Sym ⊤ f x cap w) :
    Seen (port M pc x cap) (fun _ => f) w :=
  h.liftRight.mask (by intro _ _; trivial)

lemma pd (h : Seen (port M pc x cap) f w) (i : Fin 4) :
    Seen (port M pc x cap) (fun q => pd i (f q)) (w * cap i) :=
  h.sym.pd_fiber i le_top

end Seen

namespace Zoom

lemma trans (e : Zoom G H) (k : Zoom H J) : Zoom G J :=
  fun _ _ _ _ _ h => k (e h)

lemma through (e : Zoom G H) (A : ℋ (Pic Event)) :
    Zoom (G.through A) (H.through A) :=
  fun _ _ _ f _ h => e (f := pull f A) h

variable {pc' : ℋ (X 2)} {cap' : ℋ Event}

lemma cost (hm : N ≤ M) (hp : ∀ i, K.g.Dom (pc i) (pc' i))
    (hc : ∀ i, K.g.Dom (cap i) (cap' i)) :
    Zoom ⟨M, pc, cap, x, A⟩ ⟨N, pc', cap', x, A⟩ := by
  intro E i j f w h
  refine (h.sym.cost ?_).mask (fun _ hx => hm hx)
  rintro (i|i)
  · exact hp i
  · exact hc i

lemma plot (hp : ∀ i, K.g.Dom (pc i) (pc' i)) :
    Zoom ⟨M, pc, cap, x, A⟩ ⟨M, pc', cap, x, A⟩ :=
  cost le_rfl hp (fun _ => .refl)

lemma enlarge (hc : ∀ i, K.g.Dom (cap i) (cap' i)) :
    Zoom ⟨M, pc, cap, x, A⟩ ⟨M, pc, cap', x, A⟩ :=
  cost le_rfl (fun _ => .refl) hc

lemma congr (e : Like B A x) : Zoom ⟨M, pc, cap, x, A⟩ ⟨M, pc, cap, x, B⟩ :=
  fun _ _ _ f _ h => h.sym.congr (e.pull_right f)

/-- Change coordinates through a plot-dependent fiber map. -/
lemma fiber (T : ℋ (Pic Event))
    (ht : K.g.Fits ⊤ (uncurry T) (0, y) (Sum.elim pc cap') cap M.left)
    (he : Ev (T 0 y = x)) (hb : Like B (pull A T) y) :
    Zoom ⟨M, pc, cap, x, A⟩ ⟨M, pc, cap', y, B⟩ := by
  intro E i j f w h
  have hu : K.g.Sym ⊤ (uncurry (pull f A)) (0, T 0 y) (Sum.elim pc cap) w M.left := by
    evrw [he]
    exact h
  exact (Gauge.Sym.fiber (f := uncurry (pull f A)) hu ht).congr (hb.pull_right f)

/-- Insert a reading. -/
lemma fits
    (ht : K.g.Fits ⊤ (uncurry A) (0, y) (Sum.elim pc cap') cap M.left)
    (he : Ev (A 0 y = x)) :
    Zoom (port M pc x cap) ⟨M, pc, cap', y, A⟩ :=
  fiber A ht he Like.refl

end Zoom

variable [Epoch] [Ladder] [Buffer] [Basis]

/-! ## Fixed alignment

Across the tuned chart, flat costs between RI and the wheel cost
can be kept unchanged. Get this from the zero-stroke harness by
slicing at plot zero.
-/

abbrev Fair (r : ℋ ℝ) := Harness.fare RI r

lemma Mode.fair (m : Mode) : Fair m.cap := by
  have hi := m.cap_solver
  have hl := m.bounds.mono fun h => h.1
  unfold Fair Harness.fare
  unfold RI at *
  constructor
  · dominance only [hl]
  · dominance only [hi]

lemma fair_wheel (x : ℋ Event) : Fair (wheelCost x) := by
  refine ⟨Mode.low.cap_wheel _, ?_⟩
  dominance only [wheel_pos x, wheel_lo x]

lemma fair_glint : Fair glint :=
  ⟨Mode.low.cap_glint, by dominance only⟩

private lemma slice_fit
    (h : K.g.Fits ⊤ (uncurry A) (0, x) (Sum.elim pc cap) cap) :
    K.g.Fits ⊤ (A 0) x cap cap :=
  Gauge.Fits.comp (f := fun y => (0, y)) h
    ((Gauge.Fits.const _).prodMk Gauge.Fits.id)

lemma tail_tube (hx : Ev (x ∈ Cyl.tube 1)) : ordinary.Dom (X.tail x) 1 :=
  .of_le (hx.mono fun hx => by simpa using (norm_le_len _).trans hx)

lemma Full.tail (hx : Full x) : ordinary.Dom (X.tail x) 1 :=
  tail_tube hx.aligned

lemma Full.lab_tail (hx : Full x) : ordinary.Dom (X.tail (chart x)) 1 :=
  tail_tube hx.lab

lemma fixed_fit (hr : Fair r) (hx : ordinary.Dom (X.tail x) 1) :
    K.g.Fits ⊤ chart x (fun _ => r) (fun _ => r) ∧
      K.g.Fits ⊤ chartInv x (fun _ => r) (fun _ => r) := by
  have u : Rigged .low 1 0 := fun _ => Rig.zero (Step.const (Ev.all one_pos))
  obtain ⟨f, g⟩ := (u.healthy.reference (x 0)).fits (Ev.all rfl) hx hr
  constructor
  · have a := slice_fit f
    evrw [Strokes.reference_zero (0 : ℋ Strokes)] at a
    exact a
  · have a := slice_fit g
    evrw [Strokes.reference_zero (0 : ℋ Strokes)] at a
    exact a

lemma chart_tendsto (x : ℋ Event) :
    Ev (Tendsto chart (𝓝 x) (𝓝 (chart x))) := by
  evt [(stories.raw.maps.high_chart x).uc.continuous] with h
  simpa using! h.add continuousAt_id

lemma inv_tendsto (x : ℋ Event) :
    Ev (Tendsto chartInv (𝓝 (chart x)) (𝓝 x)) := by
  evt [(stories.raw.maps.high_inv (chart x)).uc.continuous, chart_left] with h e
  have a := h.add continuousAt_id
  simpa [ContinuousAt, e x] using a

lemma chart_aims (x : ℋ Event) : Aims (fun _ => chart) x (chart x) := by
  evt [chart_tendsto x] with h
  exact h.comp continuousAt_snd

lemma inv_aims (x : ℋ Event) : Aims (fun _ => chartInv) (chart x) x := by
  evt [inv_tendsto x] with h
  exact h.comp continuousAt_snd

lemma target_seat {γ T : ℋ ℝ} : (seat γ x T).Targets (chart x) :=
  target_box.through (chart_aims x)

namespace Full

variable (hx : Full x)
include hx
variable {k : ℕ∞} {a : ℋ (Event → E)}

lemma lab_sym (hr : Fair r)
    (h : K.g.Sym k a x (fun _ => r) w) :
    K.g.Sym k (a ∘ chartInv) (chart x) (fun _ => r) w := by
  refine Gauge.Sym.comp ?_ ((fixed_fit hr hx.lab_tail).2.lower le_top)
  evrw [chart_left.mono (fun h => h x)]
  exact h

lemma aligned_sym (hr : Fair r)
    (h : K.g.Sym k a (chart x) (fun _ => r) w) :
    K.g.Sym k (a ∘ chart) x (fun _ => r) w :=
  h.comp ((fixed_fit hr hx.tail).1.lower le_top)

lemma lab_rich {n : ℕ} {g : ℋ TenF} (h : Rich x n w g x) :
    Rich x n w (g ∘ chartInv) (chart x) :=
  let ⟨_, p, q⟩ := h
  ⟨_, hx.lab_sym fair_glint p, hx.lab_sym (fair_wheel x) q⟩

lemma zoom_aligned (hr : Fair r) :
    Zoom (flat M pc (chart x) r) ((flat M pc x r).through (fun _ => chart)) := by
  refine Zoom.fits (A := fun _ => chart) ?_ (Ev.all rfl)
  exact Gauge.Fits.comp (f := Prod.snd) (fixed_fit hr hx.tail).1 Gauge.Fits.snd_proj

lemma zoom_inv (hr : Fair r) :
    Zoom (flat M pc x r) ((flat M pc (chart x) r).through (fun _ => chartInv)) := by
  refine Zoom.fits (A := fun _ => chartInv) ?_ (chart_left.mono fun h => h x)
  exact Gauge.Fits.comp (f := Prod.snd) (fixed_fit hr hx.lab_tail).2 Gauge.Fits.snd_proj

end Full

/-! ## The level 50 wedge -/

abbrev Cleat (x : ℋ Event) := Ev (chart x ∈ wedge 50)

lemma level_50 : (50 : ℝ) ∈ levels := by constructor <;> norm_num

lemma cleat_inv (h : Ev (x ∈ wedge 50)) : Cleat (chartInv x) := by
  evt [h, chart_right] with h e
  rwa [e x]

lemma on_50 (h : Ev (x ∈ wedge 50)) : On (chartInv x) :=
  Basis.wedge.to_uncut level_50 level_on (by norm_num) h

lemma Cleat.on (h : Cleat x) : On x := by
  evt [on_50 h, chart_left] with h e
  rwa [e x] at h

lemma port_50 (h : Ev (x ∈ readPatch)) : Ev (x ∈ wedge 50) := by
  have k : Ev (chart (chartInv x) ∈ readPatch) := by
    evt [h, chart_right] with h e
    rwa [e x]
  have l : (20 : ℝ) ∈ levels := by constructor <;> norm_num
  exact Basis.wedge.from_uncut l level_50 (by norm_num) ((port_region l k).mono fun h => h.1)

variable {field : ℋ TenF}

lemma gap_of (h : ∀ x : ℋ Event, Cleat x → Ev (field =ᶠ[𝓝 (chart x)] 0)) :
    Gap field := by
  intro n b y hy
  refine Gauge.Sym.zero.congr ?_
  evt [h (chartInv y) (cleat_inv hy), chart_right] with h e
  rwa [e y] at h

lemma Gap.evap (h : Gap field) (hx : Ev (x ∈ wedge 50)) :
    Evap ⊤ field x := by
  unfold Gap at h
  exact ⟨h.uc x hx, fun w _ b => ((h.pds w).bd b).of_val x hx⟩

lemma Gap.harmless (h : Gap field) (hx : Cleat x) : Harmless field x where
  here := h.evap hx
  patch _ hy := h.evap (port_50 hy)

lemma evap_sym (h : Evap ⊤ field x) (b : ℝ) :
    K.g.Sym ⊤ field x (fun _ => 1) (pay b) := by
  refine ⟨h.uc, fun w hw _ => ?_⟩
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one]
  exact (h.bound w hw b).dom

lemma evap_zero (x : ℋ Event) : Evap ⊤ (0 : ℋ TenF) x :=
  let h : K.g.Sym ⊤ (0 : ℋ TenF) x (fun _ => 1) 0 := .zero
  ⟨h.uc, fun w hw => by dominance only [h.bound w hw]⟩

lemma harmless_zero (x : ℋ Event) : Harmless 0 x :=
  ⟨evap_zero _, fun _ _ => evap_zero _⟩

/-! ## Band pricing -/

variable {n m : ℕ} {b c : ℝ}

private lemma band_of {d : View K Event}
    (hn : n ≤ highN) (hc : c + Rich.charge + (m-n:ℕ)*(2*p) ≤ b)
    (h : ∀ y : ℋ Event, d.has y →
      Rich (chartInv y) n (d.w y * pay c) field (chart (chartInv y))) :
    d.Band m (2*p) b field := by
  have hp : 0 ≤ 2*p := by price only
  have hs : d.Band n (2*p) (c + Rich.charge) field := by
    intro k y hy
    have hh := (h y hy).band hn k
    evrw [chart_right.mono (fun h => h y)] at hh
    exact hh.mono (by rw [max_eq_left hp]; dominance only)
  exact (hs.trade m).grow (by rwa [max_eq_left hp])

lemma splice_band {c : ℝ}
    (h : ∀ x : ℋ Event, On x → Rich x n (pay c) field (chart x))
    (hn : n ≤ highN) (hc : c + Rich.charge + (m-n:ℕ)*(2*p) ≤ b) :
    spliceV.Band m (2*p) b field :=
  band_of hn hc fun _ hy => (h _ hy).mono (show K.g.Dom _ (1 * _) by dominance only)

lemma wedge_band {γ : ℋ ℝ} {c : ℝ}
    (h : ∀ x : ℋ Event, Cleat x → Rich x n (rate γ c (x 0)) field (chart x))
    (hn : n ≤ highN) (hc : c + Rich.charge + (m-n:ℕ)*(2*p) ≤ b) :
    (Fourth.I.wed 50 γ).Band m (2*p) b field :=
  band_of hn hc fun _ hy => h _ (cleat_inv hy)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
