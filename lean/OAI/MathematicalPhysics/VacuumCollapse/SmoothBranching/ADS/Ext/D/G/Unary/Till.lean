module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Unary.Fee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.KCloud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Register
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Transition waves: cold pullback, pairing, and micropulses

Part of the single-color calculus for the G waves (F.C / ADS dann).
See the slots and chirp arguments of ADS bchirp and `K.Cloud`.

* In the **unmarked** setting of `Pump.Armed`, we discharge the
  engine and return conditions. The pair request happens to be for
  the DSL retarded class, and is handled at palette bandwidth at
  the active ticket. Nothing here requires a lower bound on that
  bandwidth in terms of the stationary frequency. For the cold
  grammar pullback we need width only through the visible region.
* Once we have any engine, engine assumptions plus basic geometry
  start up the cloud calculus. Here cloud lanes represent pools, the
  dummy variable ranges within a lane and fine slots are arranged on
  a lattice there. Integer modes above the lattice frequency are
  steep, zero mode has zero weight (in fact we take all key weights
  zero).
* `Pump.Hot.ripple`: a micropulse synthesis. Taylor and separation
  pay for the slotting. This permits sampling paired profiles at
  discrete dummy slopes. We use it in two forms:
    - `Hot.sticker`, unconstrained off the true slots, useful e.g. as
      a multiplier when another factor is already slotted.
    - `Paint.imprint`, an exact array of pulses at the slots, useful
      e.g. for depositing a new wave.

Importantly we have not specified *which* slots will actually be
used by a through wave. That will be handled separately in the
clock-address logic. All we need here are the two syntheses and
some arithmetic.

* We put these tools to use below in the section "paying with the
  unary geometry", including paying for slot-dependent
  multipliers and flow operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Unary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped ZoomCalc.KGrow ZoomCalc.ZMove
section
open scoped ZoomCalc.ZMove.Side

open ZoomCalc DSL ChirpPair Head

variable [SmoothBranching.ADS.Request] [Design] [Forecast] {m : Menu}
variable [Zoom] {σ β α : Type} {ι : α → Type} {ρ : Type}

namespace Pump

variable {p : Pump m}

namespace Armed

variable [LinearOrder α] {D : Set (MI σ)} {T : Grammar σ β ι ρ}
  {A : Ground β ρ → Prop} {s : Set α} {H w η cost W v : ℝ}
  (h : p.Armed D T A s H w η cost W v)

include h

theorem leH : p.band ≤ H :=
  (le_add_of_nonneg_right h.ready.quality.cost_nonneg).trans h.ready.out

theorem small : 4 * (H + cost) ≤ p.gap :=
  (le_add_of_nonneg_left (mul_nonneg (by norm_num) h.ready.quality.nonneg)).trans
    h.ready.width

theorem budget_v : v + η ≤ p.gap :=
  (le_add_of_nonneg_right h.ready.quality.nonneg).trans h.budget

theorem chart (b : β) : p.chart.Legal :=
  (h.ready.quality.chart b).legal 0

theorem warp (b : β) : p.warp.Legal p.chart :=
  (h.ready.quality.warp b).legal 0

/-- Pad cutoffs act on the cold grammar. -/
theorem marked {d y} (hd : d ∈ D) (hy : T d y) (n) :
    T d (fun b z => flare n (p.chart.pad z.2.2) * y b z) := by
  have t : T 0 (fun _ z => flare n (p.chart.pad z.2.2)) :=
    h.active.base (h.ready.installed.pad n)
  have t' := h.active.sound.mul (by rwa [zero_add]) t hy
  rw [zero_add] at t'
  exact t'

/-- On a section the pullback reads off the original light and chart coordinate. -/
theorem sectionAt (n) (y : Sheet β ι ρ) (u b θ v a) :
    (p.palette 0).sectionAt u (p.haul n y) b (θ, v, a) =
      flare n (p.chart.light a) * y b (θ, v, p.chart.pos a) := by
  change flare n (p.chart.light (p.warp.unbend (p.warp.bend a))) *
    y b (θ, v, p.chart.pos (p.warp.unbend (p.warp.bend a))) = _
  rw [(h.warp b).unbend_bend]

variable [ChartTheory]

theorem admits {d y} (hd : d ∈ D) (hy : T d y) (n u) :
    (p.palette 0).Admits (T d) ((p.palette 0).sectionAt u (p.haul n y)) := by
  intro l
  refine ⟨_, h.marked hd hy n, ?_⟩
  intro b θ v a hf
  have vis : Visible (p.chart.light a) := ⟨l, hf⟩
  rw [h.sectionAt, ← (h.chart b).pad_at vis.pos]
  rfl

end Armed

theorem pad_affine {x} (c : p.chart.Legal) (hx : 0 < p.chart.pad x) :
    ∃ a, p.chart.pos a = x ∧ p.chart.light a = p.chart.pad x := by
  have : ∃ j, 0 < p.chart.share j x := by
    by_contra! hc
    apply not_le_of_gt (zero_lt_one (α := K))
    exact (c.sum_share hx).symm.le.trans (Finset.sum_nonpos fun j _ => hc j)
  obtain ⟨j, hj⟩ := this
  exact ⟨_, c.pos_back hx hj, c.light_back hx hj⟩

theorem pad_slope {x} (c : p.chart.Legal) (w : p.warp.Legal p.chart)
    (hx : 0 < p.chart.pad x) :
    ∃ a, p.pos a = x ∧ p.light a = p.chart.pad x := by
  obtain ⟨a, h⟩ := pad_affine c hx
  exact ⟨p.warp.bend a, by rw [pos, light, w.unbend_bend]; exact h⟩

omit [SmoothBranching.ADS.Request] [Design] [Forecast] in
theorem flare3 [ChartTheory] {x} (h : 1/2 ≤ x) : flare 3 x = 1 :=
  flare_one ((show (1 : K) ≤ 2^3 * (1/2) by norm_num).trans
    (mul_le_mul_of_nonneg_left h (by positivity)))

namespace Armed

variable [LinearOrder α] {D : Set (MI σ)} {T : Grammar σ β ι ρ}
  {A : Ground β ρ → Prop} {s : Set α} {H w η cost W v : ℝ}
  (h : p.Armed D T A s H w η cost W v)

include h

/-- Return for the blank pairing uses admission at an arbitrary section. -/
theorem redeem [ChartTheory] {aperture post fee}
    (pad : ∀ x ∈ aperture, 1/2 ≤ p.chart.pad x) :
    p.Return (p.blank D T) aperture post fee := by
  intro d y hd _ _ supp hy
  obtain ⟨f, hf, eq⟩ := hy.admits 0 3
  suffices he : y = fun b z => flare 3 (p.chart.pad z.2.2) * f b z from
    he.symm ▸ h.marked hd hf 3
  funext b ⟨θ, v, x⟩
  change y _ _ = flare 3 (p.chart.pad x) * _
  have ha : flare 3 (p.chart.pad x) * (flare 3 (p.chart.pad x) * y b (θ, v, x)) =
      y b (θ, v, x) := by
    by_cases hz : y b (θ, v, x) = 0
    · simp only [hz, mul_zero]
    · rw [flare3 (pad x (supp _ _ hz)), one_mul, one_mul]
  rw [← ha]
  by_cases hz : flare 3 (p.chart.pad x) = 0
  · rw [hz, zero_mul, zero_mul]
  congr 1
  have vis : Visible (p.chart.pad x) := ⟨3, hz⟩
  obtain ⟨a, rfl, e⟩ := pad_affine (h.chart b) vis.pos
  rw [← e] at hz ⊢
  rw [← h.sectionAt 3 y 0]
  exact eq b θ v a hz

section
variable [ChartTheory] [Finite ρ]

theorem site_lifts (b : β) : Lifts (p.site (ι := ι) (ρ := ρ)) := by
  have hw := (h.ready.quality.vision.warp b).unbend.lifts
  have hc := (h.ready.quality.vision.chart b).embark.lifts
  change Lifts fun z : Axle ι ρ => (z.1.1, Chart.embark ((p.palette H).chart b)
    (Warp.unbendAt ((p.palette H).warp b) (z.1.2.1, (z.1.2.2.2, z.2))))
  zmove [hc, hw] <;> zside

/-- Through a bright center, holomorphy of the uncut read. -/
theorem read_hol {d y} (hd : d ∈ D) (hy : T d y) (b : β)
    {z : Axle ι ρ} (vis : Visible (p.light (axleCoord z)))
    {S : Set (Axle ι ρ)}
    (hs : Set.MapsTo Tent.noOffset S (disc p.gap (Tent.noOffset z))) :
    Hol (fun u => y b (p.site u)) S := by
  let c := (p.palette (ρ := ρ) H).chart b
  let r := (p.palette (ρ := ρ) H).warp b
  have hc : Chart.Vision w η c := h.ready.quality.vision.chart b
  have hr : Warp.Vision w cost c r := h.ready.quality.vision.warp b
  let F (u : Axle ι ρ) := (u.1.2.1, u.1.2.2.2, u.2)
  let G (u : Axle ι ρ) := Warp.unbendAt r (F u)
  have a : w ≤ v + η :=
    h.width.trans (le_add_of_nonneg_right h.ready.quality.fee)
  have mf : Set.MapsTo F S (disc p.gap (F z)) := by
    rw [disc_prod] at hs
    exact fun _ hu => (hs hu).2
  have mg : Set.MapsTo G S (disc (v + η) (G z)) := fun _ hu =>
    hr.maps_unbend (h.ready.quality.nonneg.trans a) (F z)
      (disc_anti h.budget (mf hu))
  have hg : Hol G S :=
    (hr.unbend.hol (F z)).comp (show Hol F S by unfold F; zmove)
      (fun _ hu => disc_anti (a.trans h.budget_v) (mf hu))
  have mx : Set.MapsTo p.site S (disc v (p.site z)) := by
    rw [disc_prod] at hs ⊢
    intro u hu
    have vg : v ≤ p.gap :=
      (le_add_of_nonneg_right h.ready.quality.fee).trans h.budget_v
    exact ⟨disc_anti vg (hs hu).1, hc.maps_embark h.width vis (mg hu)⟩
  have hx : Hol p.site S := by
    change Hol (fun u => (u.1.1, Chart.embark c (G u))) S
    exact Hol.pair Hol.id.fst.fst
      ((hc.embark.hol (G z)).comp hg fun _ hu => disc_anti a (mg hu))
  refine (h.reach hd hy b (p.site z) ?_).comp hx mx
  change Visible (p.chart.pad (p.chart.pos (p.warp.unbend (axleCoord z))))
  rw [(h.chart b).pad_at vis.pos]
  exact vis

end

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ] [RetTheory]

/-- The cold grammar pulls to retarded profiles. -/
theorem haul_blank [ChartTheory] {d y} (hd : d ∈ D) (hy : T d y) (n) :
    (p.blank D T).Ret d (p.haul n y) := by
  let l : Axle ι ρ → KC := fun z => flare n (p.light (axleCoord z))
  have hl : (p.palette H).Ret p.gap p.gap (T 0) (fun _ => l) := (h.ready.rig h.active).light n
  refine ⟨?_, ?_, h.admits hd hy n⟩
  · intro b
    change Lifts (fun z => l z * y b (p.site z))
    zmove [show Lifts l from hl.good b, (h.active.sound.stable hd).good hy b,
      h.site_lifts b]
    zside
  · intro b z
    by_cases hz : ∃ u ∈ Tent.box p.gap p.gap z, l u ≠ 0
    · obtain ⟨u, hu, hf⟩ := hz
      have vis : Visible (p.light (axleCoord u)) := ⟨_, hf⟩
      refine (hl.hol b z).mul (h.read_hol hd hy b vis ?_)
      rw [disc_eq hu.1]
      exact fun _ hx => hx.1
    · push Not at hz
      refine (Hol.const 0).congr ?_
      intro u hu
      exact (mul_eq_zero_of_left (hz u hu) _).symm

theorem setup :
    (p.req (p.blank D T)).Setup H cost p.gap (16 * p.gap) := by
  have sec : (fun d => (p.palette 0).Ret p.gap p.gap (T d)) =
      (fun d => (p.palette H).Ret p.gap p.gap (T d)) := by
    funext d f
    exact propext ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
  have eq : p.req (p.blank D T) =
      (p.palette H).request p.gap p.gap D T p.leg p.band p.chirp True (fun _ _ => False) := by
    unfold Palette.request
    rw [← sec]
    rfl
  rw [eq]
  refine (h.ready.rig h.active).setup ?_ ?_ ?_
  · change p.gap + 4 * (H + cost) < 16 * p.gap
    linarith only [h.gap, h.small]
  · rw [show -2 * (16 * p.gap) = -(32 * p.gap) by ring]
    exact h.chirp
  · exact ⟨fun _ _ hf => hf.elim, fun _ _ hf => hf.elim⟩

/-- Engine for the unmarked grammar. Stationary scale is set by the
chirp; both this scale and the retarded width are paid with the hue gap.
Importantly, the palette band itself need not approach the stationary
frequency. -/
theorem engine [ChartTheory] [PairTheory] : p.Engine (p.blank D T) where
  toAlg := h.setup.toAlg
  dif := h.setup.dif
  guard := h.setup.guard
  edge hd hy ha he hg := by
    refine h.setup.edge hd hy ?_ he hg
    exact
      { uniform := ⟨ha.uniform.lifts, fun x => (ha.uniform.hol x).mono (disc_anti h.leH)⟩
        support := ha.support
        separation := ha.separation }
  pair := by
    refine ⟨_, ?_, ?_, (PairTheory.pair h.setup).toWorks⟩
    · linarith only [h.gap, h.leH, h.ready.quality.cost_nonneg, h.small]
    · linarith only [h.gap]
  haul := h.haul_blank

end Armed

/-! ## Micro carriers and the cloud setup -/

variable (p)

/-- Slope spacing frequency. -/
def freq : K := p.roll.tau * p.roll.mesh p.h

def lane (a : Pool m) : Interval := ⟨p.roll.pool a, p.roll.tau⟩

def key (k : K) : ChirpPair.Key β (Tent ι ρ) := ⟨k * p.freq, 0, 0⟩

/-- Use a lane for each pool and pure micro carriers (no offset,
trivial weight). -/
def cloud (r : Fuel σ β ι ρ) : Cloud σ β (Tent ι ρ) where
  q := p.req r
  lanes := Set.range p.lane
  keys _ := p.key '' {k | IntK k ∧ Price (-p.gap) k}

theorem wave_feed {r s : Fuel σ β ι ρ} (h : r.Feed s)
    {d j f} (hd : d ∈ r.box) (hf : (p.cloud r).Wave d j f) :
    (p.cloud s).Wave d j f := by
  rcases r with ⟨D, T, R, P⟩
  rcases s with ⟨D', T', R', P'⟩
  rcases h with ⟨e, _, hr, hp⟩
  dsimp only at e
  subst D'
  exact (p.cloud ⟨D, T, R, P⟩).mono (Ret := R') (Program := P') @hr @hp hd hf

/-- Conditions for the cloud to work besides having an engine. -/
structure Ready : Prop where
  band : 0 ≤ p.band
  reg : p.roll.Register p.f
  inner (a) : (p.lane a).region ⊆ Set.Ioo 0 1
  g : Lifts p.warp.g

variable {p}

namespace Ready

variable (h : p.Ready)
include h

theorem gap : 0 < p.gap := mul_pos h.reg.pos (Band.gap_pos _)

theorem freq_pos : 0 < p.freq := mul_pos h.reg.tau_pos (h.reg.mesh_pos _)

theorem freq : ExactPrice (-(256 * p.gap)) p.freq := by
  rw [show -(256 * p.gap) = 0 + -(p.f * p.h.band.grid) by unfold Pump.gap Band.grid; ring]
  exact h.reg.tau.mul (h.reg.mesh_price _)

theorem key_price {k : K} (hk : Price (-p.gap) k) :
    Price (-(257 * p.gap)) (k * p.freq) := by
  rw [show -(257 * p.gap) = -p.gap + -(256 * p.gap) by ring]
  exact hk.mul h.freq.price

theorem key_steep {k : K} (i : IntK k) (ne : k ≠ 0) {a} (ha : a < 256 * p.gap) :
    ¬Price (-a) (k * p.freq) := by
  intro hc
  have t := hc.le ((Roll.low_int i ne).mul h.freq.low)
  rw [zero_add, neg_le_neg_iff] at t
  exact ha.not_ge t

theorem valid (a) : (p.lane a).Valid := ⟨h.reg.tau, h.inner a⟩

/-- Distinct pools have disjoint lanes. -/
theorem unique {a a' t} (ht : t ∈ (p.lane a).region) (ht' : t ∈ (p.lane a').region) :
    a = a' := by
  obtain ⟨v, hv, rfl⟩ := ht
  obtain ⟨v', hv', e⟩ := ht'
  change |v| < 8 at hv
  change |v'| < 8 at hv'
  change p.roll.pool a' + p.roll.tau * v' = p.roll.pool a + p.roll.tau * v at e
  have e' : p.roll.pool a - p.roll.pool a' = p.roll.tau * (v' - v) := by
    linear_combination -e
  by_contra neq
  have small : |(1 : K)| ≤ p.roll.limit ^ 2 := by kgrow [h.reg.growing]
  have space := h.reg.space a a' 1 0 neq .one one_ne_zero small .zero
  rw [one_mul, sub_zero, e'] at space
  kgrow [hv, hv', space, h.reg.tau_halo]

variable {r : Fuel σ β ι ρ}

omit h in
theorem key_zero : p.key 0 = (0 : ChirpPair.Key β (Tent ι ρ)) := by
  rw [Pump.key, zero_mul]; rfl

omit h in
theorem key_add (k l : K) :
    p.key (β := β) (ι := ι) (ρ := ρ) (k+l) = p.key k + p.key l := by
  rw [Pump.key, add_mul]
  change _ = ChirpPair.Key.mk _ (0+0) (0+0)
  rw [zero_add, zero_add]
  rfl

theorem key_hol [ElemTheory] {k} (hk : Price (-p.gap) k) (b : β) (x : Tent ι ρ) :
    Hol ((p.key k).wave b) (disc (257 * p.gap) (x, 0)) := by
  rw [disc_prod]
  intro f hf hm
  change Arc fun t => KC.wave (0 + (k * p.freq) * (f t).2)
  simp only [zero_add]
  refine ((Arc.const (k * p.freq)).mul hf.snd).wave ?_
  have ht (t) (ht : t ∈ delta) : Price 0 ((k * p.freq) * (f t).2) := by
    have a : High (257 * p.gap) ((f t).2 - 0) := (hm ht).2
    rw [sub_zero] at a
    simpa only [neg_add_cancel] using (h.key_price hk).mul a.price
  exact fun t tt => (ht t tt).sub (ht 0 zero_mem_delta)

theorem setup [ElemTheory] (e : p.Engine r) {W} (hW : p.band ≤ W) (hW' : W ≤ 100 * p.gap)
    (pair : (p.req r).Works W) : (p.cloud r).Setup W where
  toAlg := e.toAlg
  dirs := ⟨rfl, rfl⟩
  u_nonneg := h.band
  u_le_w := hW
  dif := e.dif
  g b := by
    change Lifts (fun z : Axle ι ρ => p.warp.g (z.1.2.2.2, z.2))
    zmove [h.g]
    zside
  guard := e.guard
  edge := e.edge
  pair := pair
  valid := by rintro _ ⟨a, rfl⟩; exact h.valid a
  disjoint := by
    rintro _ _ _ ⟨a, rfl⟩ ⟨a', rfl⟩ ha ha'
    rw [h.unique ha ha']
  key_zero _ := ⟨0, ⟨.zero, .zero⟩, key_zero⟩
  key_add := by
    rintro _ _ _ _ ⟨k, ⟨i, g⟩, rfl⟩ ⟨l, ⟨j, g'⟩, rfl⟩
    exact ⟨_, ⟨i.add j, g.add g'⟩, key_add k l⟩
  key_steep := by
    rintro _ _ _ ⟨k, ⟨i, _⟩, rfl⟩ ne
    refine h.key_steep i (by rintro rfl; exact ne key_zero) (a := W + p.band) ?_
    linarith only [hW, hW', h.gap]
  offset := by
    rintro _ _ _ ⟨k, _, rfl⟩ b
    change Lifts (fun _ : Tent ι ρ => (0 : K))
    zmove
  common b _ := by
    refine ⟨257 * p.gap, ?_⟩
    rintro _ _ _ ⟨k, ⟨_, g⟩, rfl⟩ x _
    exact ⟨h.key_price g, .const 0, h.key_hol g b x⟩
  dif_offset := by
    rintro _ _ u _ ⟨k, _, rfl⟩ _
    change r.Ret 0 (fun _ z => ↑(difZ (fun _ => (0 : K)) z.1 u))
    simp only [difZ_const, KC.ofK_zero]
    exact (e.stable e.down.zero).zero

end Ready

/-- Collect the working engine and cloud. -/
structure Hot (p : Pump m) (r : Fuel σ β ι ρ) : Prop extends p.Ready where
  engine : p.Engine r
  works : (p.cloud r).Works

theorem Ready.hot [ElemTheory] [CloudTheory] [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
    {r : Fuel σ β ι ρ} (h : p.Ready) (e : p.Engine r) : p.Hot r := by
  obtain ⟨_, a, b, c⟩ := e.pair
  exact ⟨h, e, CloudTheory.cloud (h.setup e a b c)⟩

variable {r : Fuel σ β ι ρ}

namespace Hot

variable (h : p.Hot r)
include h

theorem zero : 0 ∈ r.box := h.engine.down.zero

theorem closed : (p.req r).Closed (p.req r).Paired := by
  obtain ⟨_, _, _, a⟩ := h.engine.pair
  exact a.closed

theorem width {d μ y} (hd : d ∈ r.box) (hy : (p.req r).Paired d μ y) (b : β)
    {z : Axle ι ρ} {v} (hz : Price 0 z.2) (hv : Price 0 v) :
    Hol (fun x => y b (z, x)) (disc (100 * p.gap) v) := by
  obtain ⟨_, _, hw, a⟩ := h.engine.pair
  exact (a.widthV hd hy _ _ _ hz hv).mono (disc_anti hw)

section
variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]

theorem hol_pair {d μ y} (hd : d ∈ r.box) (hy : (p.req r).Paired d μ y) (b z) :
    HolAt (y b) z := by
  obtain ⟨_, _, _, a⟩ := h.engine.pair
  obtain ⟨q, hq⟩ := exists_price z
  obtain ⟨_, b⟩ := a.common b q
  exact ⟨_, b hd hy z hq⟩

theorem hol_wave {d μ y} (hd : d ∈ r.box) (hy : (p.cloud r).Wave d μ y) (b z) :
    HolAt (y b) z := by
  obtain ⟨q, hq⟩ := exists_price z
  obtain ⟨_, b⟩ := h.works.common b q
  exact ⟨_, b hd hy z hq⟩

end

theorem shape {d μ y} (hd : d ∈ r.box) (hy : (p.req r).Paired d μ y)
    {χ : K → KC} (hc : UniformZ 0 χ) :
    (p.req r).Paired d μ (fun b z => χ z.2 * y b z) := by
  have hu : UniformZ p.band χ :=
    ⟨hc.lifts, fun x => (hc.hol x).mono (disc_anti h.band)⟩
  have hd' : 0 + d ∈ r.box := by rwa [zero_add]
  have hf := h.closed.mul hd' (h.closed.shape hu) hy
  rw [zero_add, zero_add] at hf
  exact hf

end Hot
end Pump

/-! ## Reading from a lane

Time multiplies a one-point interval by τ (width cost zero), then
the whole thing lives in a circle. We crop gently in dummy slope
before reading so the endpoints of [0, 1] are harmless. These lemmas
include a proxy read which lifts everywhere; this is convenient in
the Fourier syntheses below.
-/

section
omit [SmoothBranching.ADS.Request] [Design] [Forecast]

theorem floor_eq {x j : K} (i : IntK j) (h : x-j ∈ Set.Ico 0 1) :
    x.floor = j := by
  refine le_antisymm ?_ (i.le_floor_iff.mpr (sub_nonneg.mp h.1))
  by_contra! h'
  exact (sub_lt_iff_lt_add'.mp h.2).not_ge
    ((i.add_one_le (.floor x) h').trans x.floor_le)

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
  [Cart B] [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem lifts_turn [IntegrationTheory] {f : K → B} (hf : Lifts f)
    (supp : ∀ x, f x ≠ 0 → x ∈ Set.Ico 0 1) :
    Lifts (fun t => f (t-t.floor)) := by
  have hint : IntegrableZ f volumeZ := by
    exact integrableZ_volumeZ.mpr ⟨hf, 0, fun x hx => by kgrow [(supp x hx).1, (supp x hx).2]⟩
  have e : (fun t => ∫ᶻ z, f (t + z) ∂gridZ) = fun t => f (t-t.floor) := by
    funext t
    rw [sub_eq_add_neg]
    refine gridZ_eq_single (cartInt_k.mpr (IntK.floor t).neg) ?_
    intro y iy ne
    by_contra h
    have he : t.floor = -y := floor_eq (cartInt_k.mp iy).neg
      (by rw [sub_neg_eq_add]; exact supp _ h)
    exact ne (by rw [he, neg_neg])
  rw [← e]
  exact lifts_gridZ_periodize hint

theorem lifts_read [IntegrationTheory] {I : Interval} (h : I.Valid)
    {f : K → B} (hf : Lifts f) (supp : ∀ v, f v ≠ 0 → |v| < 8) :
    Lifts (fun t => f (I.read t)) := by
  refine lifts_turn (f := fun t => f ((t-I.center)/I.step)) ?_ ?_
  · simp only [div_eq_mul_inv]
    zmove [hf]
    zside
  · intro t ht
    apply Set.Ioo_subset_Ico_self
    apply h.inner
    exact ⟨_, supp _ ht, by rw [Interval.time, mul_div_cancel₀ _ h.step.ne_zero,
      add_sub_cancel]⟩

def cuff (v : K) : KC := Hull.disk (v * 5⁻¹)

theorem cuff_support (v : K) (h : cuff v ≠ 0) : |v| < 5 := by
  by_contra! hv
  refine h (Hull.disk_zero ?_)
  rw [abs_mul, abs_inv, abs_of_pos (by norm_num : (0:K) < 5)]
  linarith only [hv]

theorem cuff_one {v : K} (h : |v| ≤ 5/2) : cuff v = 1 := by
  refine Hull.disk_one ?_
  rw [abs_mul, abs_inv, abs_of_pos (by norm_num : (0:K) < 5)]
  linarith only [h]

theorem cuff_reg [Hull.SepTheory] : UniformZ 0 cuff := by
  unfold cuff
  constructor
  · zmove [Hull.uniform_disk.lifts]
    zside
  · intro x
    refine (Hull.uniform_disk.hol (x * 5⁻¹)).comp (by zmove) ?_
    intro y hy
    change High 0 (y * 5⁻¹ - x * 5⁻¹)
    rw [← sub_mul]
    kgrow [hy]

def proxy (v : K) : K :=
  v * (1 - (1 - (cuff (v+5/2)).re) * (1 - (cuff (v-5/2)).re))

theorem proxy_eq {v} (h : cuff v ≠ 0) : proxy v = v := by
  obtain ⟨a, b⟩ := abs_lt.mp (cuff_support v h)
  rcases le_total v 0 with h'|h'
  · have : |v+5/2| ≤ 5/2 := abs_le.mpr ⟨by linarith only [a], by linarith only [h']⟩
    simp [proxy, cuff_one this]
  · have : |v-5/2| ≤ 5/2 := abs_le.mpr ⟨by linarith only [h'], by linarith only [b]⟩
    simp [proxy, cuff_one this]

variable [IntegrationTheory] [Hull.SepTheory]

theorem lifts_cuff {I : Interval} (h : I.Valid) :
    Lifts fun t => cuff (I.read t) :=
  lifts_read h cuff_reg.lifts fun _ ne => (cuff_support _ ne).trans (by norm_num)

theorem lifts_proxy {I : Interval} (h : I.Valid) :
    Lifts fun t => proxy (I.read t) := by
  refine lifts_read h ?_ ?_
  · unfold proxy
    zmove [cuff_reg.lifts] <;> zside
  · intro v hv
    by_contra! hg
    have kill (u : K) (e : |u-v| ≤ 3) : cuff u = 0 := by
      by_contra ne
      have : |v| ≤ |u|+|u-v| := by simpa only [sub_sub_cancel] using abs_sub (u) (u-v)
      linarith only [this, e, hg, cuff_support _ ne]
    apply hv
    rw [proxy, kill (v+5/2) (by rw [add_sub_cancel_left]; norm_num),
      kill (v-5/2) (by rw [sub_right_comm, sub_self]; norm_num)]
    simp

end

abbrev Profile (β : Type) (ι : α → Type) (ρ : Type) := Cloud.Profile β (Tent ι ρ)

/-- Restricted support in the *real* slope. -/
def SmallBack (y : Profile β ι ρ) : Prop :=
  ∀ b z, y b z ≠ 0 → Price 0 z.1.2

namespace Pump

/-! ## The micropulse synthesis lemma

If the read of clock time in a lane is `v`, let `x = freq*v`
measure the lattice position. At debt `-μ`, in the wave class we can
synthesize
```
  cuff(v) * mask(x) * y(v+t*shift(x))
```
at t=1. Here y is a paired input at charge μ (the argument shown
is its dummy slope). The mask and shift are periodic with the gap
width; the shift is tiny (scale of one slot).

Indeed t=0 works by Fourier separation, just using cloud atoms.
Taking t derivatives leaves the form unchanged. Taylor's theorem
works because of the dummy width guaranteed by the pair calculus.

This will permit the use of an array of distinct pulses inside the
lane, with frequencies, sampling positions, etc., only depending on
the slot. The slotting doesn't impair the chirp calculus.
-/

variable (p : Pump m)

def ripple (a : Pool m) (shift : K → K) (mask : K → KC)
    (y : Profile β ι ρ) (b : β) (z : Axle ι ρ × K) (t : K) : KC :=
  let v := (p.lane a).read z.2
  let x := p.freq * v
  cuff v * y b (z.1, v + t * shift x) * mask x

namespace Hot

variable {p} {r : Fuel σ β ι ρ} (h : p.Hot r) {d : MI σ} (hd : d ∈ r.box)
  {μ : ℤ} {y : Profile β ι ρ} {mask : K → KC}

include h hd

theorem ripple_zero [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
    [Hull.SepTheory] [IntegrationTheory] (a : Pool m) (shift : K → K)
    (ms : UniformZ p.gap mask) (mp : PeriodicZ mask)
    (hy : (p.req r).Paired d μ y) (sm : SmallBack y) :
    (p.cloud r).Wave d (-μ) (fun b z => p.ripple a shift mask y b z 0) := by
  let c : Profile β ι ρ := fun b z => cuff z.2 * y b z
  have hc : (p.req r).Paired d μ c := h.shape hd hy cuff_reg
  have ic : Cloud.Inside c := by
    constructor
    · exact fun b z hn => sm b z (right_ne_zero_of_mul hn)
    · refine ⟨0, fun b z hn => ?_⟩
      exact (cuff_support _ (left_ne_zero_of_mul hn)).le.trans (by norm_num)
  let v (t : K) := (p.lane a).read t
  let u (_ : β) (z : Axle ι ρ × K) := p.freq * proxy (v z.2)
  have ul (b) : Lifts (u b) := by
    unfold u
    exact (LiftsOn.const _).mul ((lifts_proxy (h.valid a)).comp LiftsOn.id.snd (by zside))
  have plug (f : K → KC) b z :
      c b (z.1, v z.2) * f (u b z) = c b (z.1, v z.2) * f (p.freq * v z.2) := by
    by_cases hz : c b (z.1, v z.2) = 0
    · simp only [hz, zero_mul]
    · rw [show u b z = _ from
        congrArg (p.freq * ·) (proxy_eq (left_ne_zero_of_mul hz))]
  have e : (fun b z => p.ripple a shift mask y b z 0) =
      fun b z => c b (z.1, v z.2) * mask (u b z) := by
    funext b z
    rw [plug, ripple]
    simp only [zero_mul, add_zero]
    rfl
  rw [e]
  refine (h.works.stable hd).separate_periodic ul ms mp ?_
  intro k i hk
  have hw : (p.key (β := β) (ι := ι) (ρ := ρ) k).weight - μ = -μ := zero_sub _
  have es : (fun b z => c b (z.1, v z.2) * waveZ k (u b z)) =
      Cloud.slot (p.lane a) (p.key k) c := by
    funext b z
    rw [plug, mul_comm, waveZ, pairZ_k, ← mul_assoc k]
    change _ = KC.wave (0 + k * p.freq * v z.2) * c b _
    rw [zero_add]
  rw [es, ← hw]
  exact h.works.of_atom hd (.slot ⟨a, rfl⟩ ⟨k, ⟨cartInt_k.mp i, hk⟩, rfl⟩ hc ic)

theorem ripple_lifts [Hull.SepTheory] [IntegrationTheory]
    (a : Pool m) {s : K → K} (ls : Lifts s) (lm : Lifts mask)
    (hy : (p.req r).Paired d μ y) (b : β) :
    Lifts (Function.uncurry (p.ripple a s mask y b)) := by
  let v (t : K) := proxy ((p.lane a).read t)
  let c (t : K) := cuff ((p.lane a).read t)
  have lc : Lifts c := lifts_cuff (h.valid a)
  have lv : Lifts v := lifts_proxy (h.valid a)
  have ly := (h.closed.stable hd).good hy b
  have e : Function.uncurry (p.ripple a s mask y b) = fun z =>
      c z.1.2 * y b (z.1.1, v z.1.2 + z.2 * s (p.freq * v z.1.2)) *
        mask (p.freq * v z.1.2) := by
    funext z
    simp only [Function.uncurry, ripple, c, v]
    by_cases hz : cuff ((p.lane a).read z.1.2) = 0
    · simp only [hz, zero_mul]
    · rw [proxy_eq hz]
  rw [e]
  clear e
  clear_value v c
  zmove [lc, lv, ly, ls, lm] <;> zside

theorem ripple_hol (a : Pool m) {s : K → K} (hs : ∀ x, Price (256*p.gap) (s x))
    (hy : (p.req r).Paired d μ y) (sm : SmallBack y) (b : β) (z : Axle ι ρ × K) :
    Hol (p.ripple a s mask y b z) (disc (-p.gap) 0) := by
  let v := (p.lane a).read z.2
  let u := s (p.freq * v)
  have hu : Price (256*p.gap) u := hs _
  change Hol (fun t => cuff v * y b (z.1, v+t*u) * mask (p.freq * v)) _
  refine Hol.mul ?_ (.const _)
  by_cases cv : cuff v = 0
  · simp only [cv, zero_mul]; exact .const _
  refine Hol.mul (.const _) ?_
  by_cases gz : Price 0 z.1.2
  · have hv : Price 0 v := by kgrow [cuff_support v cv]
    refine (h.width hd hy b gz hv).comp (by zmove) ?_
    intro t ht
    change High (-p.gap) (t-0) at ht
    rw [sub_zero] at ht
    change High (100*p.gap) (v+t*u-v)
    rw [add_sub_cancel_left]
    exact (ht.mul_price hu).mono (by linarith only [h.gap])
  · refine (Hol.const 0).congr ?_
    exact fun t _ => Eq.symm (not_ne_iff.mp fun ne => gz (sm b (z.1, v+t*u) ne))

variable [ArcTheory] [Finite α] [∀ a, Finite (ι a)] [Finite ρ]

theorem small_dif (hy : (p.req r).Paired d μ y) (sm : SmallBack y) :
    SmallBack (fun b z => difZ (y b) z (0, 1)) := by
  intro b z ne
  by_contra bad
  have ha := ((HasDifZ.const z.1).pair (HasDifZ.id (x := z.2) (v := 1))).comp
    (h.hol_pair hd hy b z)
  have eq : (fun x => y b (z.1, x)) = fun _ => 0 := by
    funext x
    exact not_ne_iff.mp fun hn => bad (sm b (z.1, x) hn)
  apply ne
  change difZ (y b) (z.1, z.2) (0, 1) = 0
  rw [← ha.difZ, eq, difZ_const]

theorem dif_ripple (a : Pool m) (s : K → K) (hy : (p.req r).Paired d μ y) b z t :
    difZ (p.ripple a s mask y b z) t 1 =
      p.ripple a s (fun x => s x • mask x) (fun b z => difZ (y b) z (0, 1)) b z t := by
  let v := (p.lane a).read z.2
  let x := p.freq * v
  let F (t : K) := (z.1, v + t * s x)
  have hf : HasDifZ F t 1 (s x • (0, 1)) := by
    simpa only [one_mul, mul_zero, add_zero, zero_add, Prod.smul_mk, smul_zero,
      smul_eq_mul, mul_one]
      using (HasDifZ.const z.1).pair ((HasDifZ.const v).add
        ((HasDifZ.id (x := t) (v := 1)).mul (.const (s x))))
  have hk := h.hol_pair hd hy b (F t)
  have ht := (((HasDifZ.const (cuff v)).mul (hf.comp hk)).mul (.const (mask x))).difZ
  change difZ (fun u => cuff v * y b (F u) * mask x) t 1 =
    cuff v * difZ (y b) (F t) (0, 1) * (s x • mask x)
  rw [ht, zero_mul, zero_add, mul_zero, add_zero, hk.difZ_dir_smul]
  rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm]

variable [Hull.SepTheory] [IntegrationTheory]

theorem ripple (a : Pool m) {s : K → K}
    (hs : UniformZ p.gap s) (hp : PeriodicZ s) (hb : ∀ x, Price (256*p.gap) (s x))
    (ms : UniformZ p.gap mask) (mp : PeriodicZ mask)
    (hy : (p.req r).Paired d μ y) (sm : SmallBack y) :
    (p.cloud r).Wave d (-μ) (fun b z => p.ripple a s mask y b z 1) := by
  refine (h.works.stable hd).taylor (neg_neg_of_pos h.gap)
    (h.ripple_lifts hd a hs.lifts ms.lifts hy) (h.ripple_hol hd a hb hy sm) ?_
  intro n
  induction n generalizing mask y with
  | zero =>
      simp only [iterZ_zero]
      exact h.ripple_zero hd a s ms mp hy sm
  | succ n ih =>
      simp only [iterZ_succ', h.dif_ripple hd a s hy]
      refine ih ?_ ?_ (h.closed.dif hd hy ?_) (h.small_dif hd hy sm)
      · exact ⟨by zmove [hs.lifts, ms.lifts], fun x => (hs.hol x).smul (ms.hol x)⟩
      · intro x z hz
        simp only [hp x z hz, mp x z hz]
      · exact ⟨rfl, rfl⟩

end Hot
end Pump

/-! ## The array of slots -/

section
omit [SmoothBranching.ADS.Request] [Design] [Forecast]

def nearest (x : K) : K := (x+1/2).floor

def fraction (x : K) : K := x - nearest x

theorem int_nearest (x) : IntK (nearest x) := .floor _

theorem round_bounds (x : K) : -(1/2) ≤ fraction x ∧ fraction x < 1/2 := by
  unfold fraction nearest
  exact ⟨by linarith only [K.floor_le (x+1/2)], by linarith only [K.lt_floor_add_one (x+1/2)]⟩

theorem round_eq {x j : K} (i : IntK j) (h : |x-j| < 1/2) : nearest x = j := by
  obtain ⟨a, b⟩ := abs_lt.mp h
  exact floor_eq i ⟨by linarith only [a], by linarith only [b]⟩

theorem period_fraction : PeriodicZ fraction := by
  intro x z iz
  have h : nearest (x+z) = nearest x + z := by
    obtain ⟨a, b⟩ := round_bounds x
    unfold fraction at a b
    exact floor_eq ((int_nearest x).add (cartInt_k.mp iz))
      ⟨by linarith only [a], by linarith only [b]⟩
  rw [fraction, h, add_sub_add_right_eq_sub]; rfl

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
  [Cart B] [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem uniform_turn [IntegrationTheory] {w : ℝ} (hw : 0 ≤ w) {f : K → B}
    (hf : UniformZ w f) (supp : ∀ x, f x ≠ 0 → |x| ≤ 1/4) :
    UniformZ w (fun x => f (fraction x)) := by
  constructor
  · have ht : Lifts (fun x => f (x-x.floor-1/2)) := by
      refine lifts_turn (f := fun x => f (x-1/2)) ?_ ?_
      · zmove [hf.lifts]
        zside
      · intro x hx
        obtain ⟨a, b⟩ := abs_le.mp (supp _ hx)
        exact ⟨by linarith only [a], by linarith only [b]⟩
    have e (x : K) : fraction x = (x+1/2)-(x+1/2).floor-1/2 := by
      unfold fraction nearest
      rw [sub_right_comm, add_sub_cancel_right]
    simp only [e]
    exact ht.comp (show Lifts (fun x : K => x+1/2) by zmove) (by zside)
  · intro z
    by_cases he : ∃ x ∈ disc w z, f (fraction x) ≠ 0
    · obtain ⟨x, hx, hf'⟩ := he
      rw [← disc_eq hx]
      have map : Set.MapsTo (fun y => y-nearest x) (disc w x) (disc w (fraction x)) := by
        intro y hy
        change High w (y-nearest x-(x-nearest x))
        rw [sub_sub_sub_cancel_right]
        exact hy
      refine ((hf.hol _).comp (by zmove) map).congr ?_
      intro y hy
      have a : |y-x| < 1/4 := by kgrow [disc_anti hw hy]
      have b : |x-nearest x| ≤ 1/4 := supp _ hf'
      have d : |y-nearest x| < 1/2 :=
        (abs_sub_le _ x _).trans_lt (by linarith only [a, b])
      change f _ = f (fraction y)
      rw [fraction, round_eq (int_nearest x) d]
    · exact (Hol.const 0).congr fun x hx => Eq.symm (not_ne_iff.mp fun hn => he ⟨x, hx, hn⟩)

end

namespace Pump

variable (p : Pump m)

abbrev plot : K → K := p.roll.plot p.h

def tick (a : Pool m) (t : K) : K := p.freq * (p.lane a).read t

/-- Close to a true slot: n is an integral slot with acceptable plot
and the read tick differs from n by the slot pulse width, allowing
a fuzzy shoulder. In particular this qualification will be stable in
a disc. -/
structure Slot (a : Pool m) (t n : K) : Prop where
  int : IntK n
  plot : |p.plot n| ≤ 2
  near : Price p.gap (p.tick a t - n)

/-- The shift that locks to discrete plot positions. -/
def step (x : K) : K :=
  -(Hull.disk (fraction x * 4)).re * fraction x / p.freq

namespace Ready

variable {p} (h : p.Ready) {a a' : Pool m} {t t' n n' : K}

include h

theorem round {x} (i : IntK n) (near : Price p.gap (x-n)) :
    nearest x = n := by
  apply round_eq i
  kgrow [near, h.gap]

theorem step_eq {x} (i : IntK n) (near : Price p.gap (x-n)) :
    p.step x = -(x-n) / p.freq := by
  have hd : |(x-n)*4| ≤ 1/2 := by kgrow [near, h.gap]
  rw [Pump.step, fraction, h.round i near, Hull.disk_one hd]
  simp

theorem correct {a t} (i : IntK n) (near : Price p.gap (p.tick a t - n)) :
    (p.lane a).read t + p.step (p.tick a t) = p.plot n := by
  rw [h.step_eq i near]
  change _ + -(p.freq * _ - n) / _ = n / p.freq
  rw [neg_sub, sub_div, mul_div_cancel_left₀ _ h.freq_pos.ne', add_sub_cancel]

theorem bounded {v : K} (bound : |p.plot n| ≤ 2) (near : Price p.gap (p.freq * v - n)) :
    |v| ≤ 5/2 := by
  have near' : Price (p.gap - -(256 * p.gap)) (v - p.plot n) := by
    have q := near.div h.freq.low
    rw [sub_div, mul_div_cancel_left₀ _ h.freq_pos.ne'] at q
    exact q
  have e : |v-p.plot n| ≤ 1/2 := by kgrow [near', h.gap]
  have tri := abs_sub_le v (p.plot n) 0
  simp only [sub_zero] at tri
  linarith only [tri, e, bound]

theorem read_bound (s : p.Slot a t n) : |(p.lane a).read t| ≤ 5/2 := h.bounded s.plot s.near

theorem lane_tick (a : Pool m) (t : K) :
    p.tick a t = p.roll.mesh p.h * (t-t.floor-p.roll.pool a) := by
  change p.roll.tau * _ * ((t-t.floor-p.roll.pool a)/p.roll.tau) = _
  rw [mul_comm p.roll.tau, mul_assoc, mul_div_cancel₀ _ h.reg.tau_pos.ne']

theorem lane_hit (a : Pool m) (x : K)
    (g : |(x-p.roll.pool a)/p.roll.tau| ≤ 5/2) : x ∈ (p.lane a).region := by
  refine ⟨_, g.trans_lt (by norm_num), ?_⟩
  change p.roll.pool a + p.roll.tau * _ = _
  rw [mul_div_cancel₀ _ h.reg.tau_pos.ne', add_sub_cancel]

theorem slot_hit (s : p.Slot a t n) : t-t.floor ∈ (p.lane a).region :=
  h.lane_hit a _ (h.read_bound s)

theorem slot_unique (s : p.Slot a t n) (s' : p.Slot a' t n') : a = a' ∧ n = n' := by
  obtain rfl := h.unique (h.slot_hit s) (h.slot_hit s')
  exact ⟨rfl, (h.round s.int s.near).symm.trans (h.round s'.int s'.near)⟩

/-- Producing a true slot from unwrapped position. -/
theorem locate {j} (ij : IntK j) (i : IntK n) (bound : |p.plot n| ≤ 2)
    (near : Price p.gap (p.roll.mesh p.h * (t-j-p.roll.pool a)-n)) :
    p.Slot a t n ∧ t.floor = j := by
  have e : t.floor = j := by
    apply floor_eq ij
    refine Set.Ioo_subset_Ico_self (h.inner a (h.lane_hit a _ (h.bounded bound ?_)))
    rw [Pump.freq, mul_comm p.roll.tau, mul_assoc, mul_div_cancel₀ _ h.reg.tau_pos.ne']
    exact near
  refine ⟨⟨i, bound, ?_⟩, e⟩
  rw [h.lane_tick, e]
  exact near

theorem slot_stable (s : p.Slot a t n) (near : Price (257*p.gap) (t'-t)) :
    p.Slot a t' n := by
  refine (h.locate (.floor t) s.int s.plot ?_).1
  have e : p.roll.mesh p.h * (t'-t.floor-p.roll.pool a)-n =
      p.tick a t-n + p.roll.mesh p.h * (t'-t) := by
    rw [h.lane_tick]; ring
  rw [e]
  refine s.near.add ?_
  have g := (h.reg.mesh_price p.h).price.mul near
  rwa [show -(p.f * p.h.band.grid) + 257 * p.gap = p.gap by
    unfold Band.grid Pump.gap; ring] at g

theorem step_price (x) : Price (256*p.gap) (p.step x) := by
  have hd (y) : Price 0 (Hull.disk y).re := by
    simpa only [Hull.disk, KC.ofK_re, zero_add] using
      (Price.smoothTransition (2-2*y)).mul (Price.smoothTransition (2+2*y))
  unfold Pump.step
  kgrow [round_bounds x, h.freq, hd (fraction x * 4)]

theorem step_reg [Hull.SepTheory] [IntegrationTheory] : UniformZ p.gap p.step := by
  unfold Pump.step
  simp only [div_eq_mul_inv]
  refine uniform_turn (f := fun x => -(Hull.disk (x*4)).re * x * p.freq⁻¹) h.gap.le ?_ ?_
  · constructor
    · zmove [Hull.uniform_disk.lifts]
      zside
    · intro x
      zmove [Hull.uniform_disk.hol (x*4)]
      intro y _ hy t ht
      change High 0 (y t*4-x*4)
      rw [← sub_mul]
      kgrow [hy ht, h.gap]
  · intro x hx
    by_contra! g
    apply hx
    rw [Hull.disk_zero (by rw [abs_mul]; norm_num; linarith only [g])]
    simp

omit h in
theorem step_periodic : PeriodicZ p.step := by
  intro x z iz
  simp only [Pump.step, period_fraction x z iz]

end Ready

variable {p} {r : Fuel σ β ι ρ}

/-- A value sampled at true slots can be applied by a legal wave. Away
from true slots, where a peer wave may already provide the cutoff,
this theorem makes no assertion. -/
theorem Hot.sticker [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
    [ArcTheory] [Hull.SepTheory] [IntegrationTheory] (h : p.Hot r)
    {d μ y} (hd : d ∈ r.box) (hy : (p.req r).Paired d μ y) (sm : SmallBack y) (a : Pool m) :
    ∃ f, (p.cloud r).Wave d (-μ) f ∧ ∀ b z t n, p.Slot a t n →
      f b (z, t) = y b (z, p.plot n) := by
  have ms : UniformZ p.gap (fun _ : K => (1 : KC)) := ⟨.const _, fun _ => .const _⟩
  refine ⟨_, h.ripple hd a h.step_reg Ready.step_periodic h.step_price ms (fun _ _ _ => rfl)
    hy sm, ?_⟩
  intro b z t n s
  change cuff ((p.lane a).read t) * y b
    (z, (p.lane a).read t + 1 * p.step (p.tick a t)) * 1 = _
  rw [cuff_one (h.read_bound s), one_mul, mul_one, one_mul, h.correct s.int s.near]

/-- A pulse shape, used in both fast and dummy variables. -/
structure Paint (p : Pump m) (q : K) (χ : K → KC) : Prop where
  cotton : ExactPrice (-p.gap) q
  regular : UniformZ 0 χ
  support (x) : χ x ≠ 0 → |x| ≤ 2

namespace Paint

variable {q : K} {χ : K → KC} (hf : p.Paint q χ)
include hf

theorem shape [IntegrationTheory] (h : p.Ready) :
    UniformZ p.gap (fun x => χ (q * fraction x)) := by
  refine uniform_turn (f := fun x => χ (q*x)) h.gap.le ?_ ?_
  · constructor
    · zmove [hf.regular.lifts]
      zside
    · intro x
      refine (hf.regular.hol (q*x)).comp (by zmove) ?_
      intro y hy
      change High 0 (q*y-q*x)
      rw [← mul_sub]
      kgrow [hy, hf.cotton]
  · intro x hx
    kgrow [hf.support _ hx, h.gap, hf.cotton]

theorem near {x} (hx : χ (q * fraction x) ≠ 0) :
    Price p.gap (x-nearest x) := by
  change Price p.gap (fraction x)
  kgrow [hf.cotton, hf.support _ hx]

/-- Manufacture an actual waveform of pulses in the lane, with new
amplitudes given by sampling the paired input. -/
theorem imprint [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
    [ArcTheory] [Hull.SepTheory] [IntegrationTheory] (h : p.Hot r)
    {d μ y} (hd : d ∈ r.box) (hy : (p.req r).Paired d μ y) (sm : SmallBack y) (a : Pool m) :
    ∃ f, (p.cloud r).Wave d (-μ) f ∧
      (∀ b z t n, p.Slot a t n → f b (z, t) =
        χ (q * (p.tick a t - n)) * χ (p.plot n) * y b (z, p.plot n)) ∧
      (∀ b z t, f b (z, t) ≠ 0 → ∃ n, p.Slot a t n) := by
  let g : Profile β ι ρ := fun b z => χ z.2 * y b z
  have hg : (p.req r).Paired d μ g := h.shape hd hy hf.regular
  have sg : SmallBack g := fun b z ne => sm b z (right_ne_zero_of_mul ne)
  let mask := fun x => χ (q * fraction x)
  have mp : PeriodicZ mask := by
    intro x z iz; simp only [mask, period_fraction x z iz]
  let f := fun b z => p.ripple a p.step mask g b z 1
  have eq (b z t) : f b (z, t) = cuff ((p.lane a).read t) *
      g b (z, (p.lane a).read t + p.step (p.tick a t)) *
      χ (q * (p.tick a t - nearest (p.tick a t))) := by
    simp only [f, Pump.ripple, one_mul]
    rfl
  refine ⟨f, h.ripple hd a h.step_reg Ready.step_periodic h.step_price (hf.shape h.toReady)
    mp hg sg, ?_, ?_⟩
  · intro b z t n s
    rw [eq, h.correct s.int s.near, h.round s.int s.near, cuff_one (h.read_bound s), one_mul,
      mul_comm, mul_assoc]
  · intro b z t ne
    rw [eq] at ne
    have nr := hf.near (x := p.tick a t) (right_ne_zero_of_mul ne)
    rw [h.correct (int_nearest _) nr] at ne
    refine ⟨_, int_nearest _, hf.support _ ?_, nr⟩
    exact left_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul ne))

end Paint

end Pump

end

/-!
# G transition waves: paying with the unary geometry

Part of the proof of unary insertion. The fees (`Coffers`) are
ordinary geometry coupons; we need to use them during phase-shifted
operations in the cloud. We show that:

* Derivatives of address-dependent fields can be paid
  (`blade`). Even tick-dependent scalar factors are allowed
  provided the witness uses the right tick on a true slot.
* The money phase for a slot can be manufactured by combining a
  fee with a pairing payment and sampling. The resulting waveform
  carries debt.
* Streams along the ruling can be paid, with debt. The child weight
  is built from the aperture switch or its derivative; under
  favorable geometry the corresponding guard is satisfied.

These tools will let us separate the kernel proofs from the
pointwise identifications with actual clock profiles.
-/

open ZoomCalc DSL ChirpPair Head

variable [SmoothBranching.ADS.Request] [Design] [Forecast] {m : Menu}
variable [Zoom] {σ β α : Type} {ι : α → Type} {ρ : Type}

open Lyre

/-- Two-point site for waveforms. -/
abbrev Step (ι : α → Type) (ρ : Type) := Axle ι ρ × K

namespace Pump
variable (p : Pump m) (r : Fuel σ β ι ρ)

abbrev Wave := (p.cloud r).Wave

abbrev Paired := (p.req r).Paired

/-- Convert the axle slope back to affine coordinates. -/
def aff (z : Axle ι ρ) : Coord K := p.warp.unbend (axleCoord z)

abbrev mark (n : ℕ) (z : Axle ι ρ) : KC := flare n (p.light (axleCoord z))

/-- Marked coupon. -/
def coin (n : ℕ) (F : Coord K → KC) : FieldOn β (Axle ι ρ) :=
  fun _ z => p.mark n z * F (p.aff z)

end Pump

variable {s : Skin m} {h : Hue m} {A : Ground β ρ → Prop}
  {band : ℝ} {r : Fuel σ β ι ρ}

local notation "p₀" => pump s h 0
local notation "ζp" => pump s h band
local notation "Owes" => Paid s h A
local notation "Wage" => Pump.Wave ζp r

/-! ## Paid fees -/

theorem Paid.const (g : BasisSet A) (x : KC) : Owes (fun _ => x) :=
  fun _ => ⟨_, g.const x, fun _ _ _ _ => rfl⟩

variable {f g : Coord K → KC}

theorem Paid.add (a : BasisSet A) (hf : Owes f) (hg : Owes g) :
    Owes (fun x => f x + g x) := by
  intro n
  obtain ⟨F, hF, e⟩ := hf n
  obtain ⟨G, hG, d⟩ := hg n
  exact ⟨_, a.add hF hG, fun b v x hx => congr($(e b v x hx) + $(d b v x hx))⟩

theorem Paid.mul (a : BasisSet A) (hf : Owes f) (hg : Owes g) :
    Owes (fun x => f x * g x) := by
  intro n
  obtain ⟨F, hF, e⟩ := hf n
  obtain ⟨G, hG, d⟩ := hg n
  exact ⟨_, a.mul hF hG, fun b v x hx => congr($(e b v x hx) * $(d b v x hx))⟩

theorem Paid.pow (a : BasisSet A) (hf : Owes f) (n : ℕ) :
    Owes (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Paid.const (s := s) (h := h) a 1
  | succ _ ih => simpa only [pow_succ] using Paid.mul a ih hf

theorem Paid.sum (a : BasisSet A) {I : Type} {f : Coord K → I → KC}
    (hf : ∀ i, Owes (fun x => f x i)) (t : Finset I) :
    Owes (fun x => ∑ i ∈ t, f x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Paid.const a _
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact Paid.add a (hf i) ih

variable [E.Size]

section
variable (s h A band r)

/-- Cashbox: contains fees together with a hot pump and some
immediate palette consequences. -/
structure Till where
  hot : (ζp).Hot r
  co : Coffers s h A
  basis : BasisSet A
  base {F} : A F → r.T.base F
  gear : Stave.Gear
  metric : K4 → Matrix (Fin 4) (Fin 4) K
  W : ℝ
  legal : (ζp).wing.Legal gear metric
  qual : Wing.Quality gear (fun _ : ρ → K => (ζp).wing)
  installed : ((ζp).palette 0).Installed W A
  chart : (ζp).chart.Rich gear.b gear.b
  warp : (ζp).warp.Rich gear.b gear.cost (ζp).chart
  access : ((ζp).palette 0).Access A
end

theorem till [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
    [ChartTheory] [CloudTheory] [ElemTheory]
    (co : Coffers s h A) (basis : BasisSet A) (base : ∀ ⦃f⦄, A f → r.T.base f)
    (nonneg : 0 ≤ band)
    (reg : s.b.Register s.f)
    (lanes : ∀ p v, |v| ≤ 8 → s.b.pool p + s.b.tau * v ∈ Set.Ioo 0 1)
    (e : (ζp).Engine r) :
    Nonempty (Till s h A band r) := by
  obtain ⟨j,g,hg,q,b,c⟩ := co.geom
  have qual : ((ζp).palette (β := β) (ρ := ρ) 0).Quality j.b j.b j.cost :=
    ⟨le_rfl, b, b, c, fun _ => q.chart, fun _ => q.warp⟩
  have chart := (ChartTheory.chartVision q.chart b b).rich 0
  have warp := (ChartTheory.warpVision q.warp b c).rich 0
  have ready : (ζp).Ready := by
    refine ⟨nonneg, reg, ?_, warp.g.lifts⟩
    rintro p _ ⟨v,hv,rfl⟩
    exact lanes p v (le_of_lt hv)
  obtain ⟨W,i₀⟩ := co.installed
  have i : ((ζp).palette 0).Installed W A := i₀
  exact ⟨⟨ready.hot e, co, basis, @base, j, g, W, hg, q, i, chart, warp,
    ChartTheory.access qual basis i⟩⟩

namespace Till

variable (t : Till s h A band r)
include t

theorem cash (n) (hf : Owes f) : r.Ret 0 ((ζp).coin n f) := by
  obtain ⟨F,hF,e⟩ := hf n
  have eq : (ζp).coin (β := β) (ι := ι) (ρ := ρ) n f = (ζp).haul n (Ground.inert F) := by
    funext b z
    change (ζp).mark n z * _ = (ζp).mark n z * _
    rcases eq_or_ne ((ζp).mark n z) 0 with hh|hh
    · rw [hh,zero_mul,zero_mul]
    · exact congrArg _ (e b z.1.2.1 _ hh)
  rw [eq]
  exact t.hot.engine.haul t.hot.zero (t.base hF) n

theorem mark (n) : r.Ret 0 (fun _ => (ζp).mark n) := by
  convert t.cash n (Paid.const t.basis 1) using 1
  funext b z
  exact (mul_one _).symm

theorem bound [ChartTheory] {n} {z : Axle ι ρ} (hz : (ζp).mark n z ≠ 0) :
    |z.2| ≤ 1 := by
  have lit : Stave.Bright ((ζp).chart.light ((ζp).aff z)) :=
    ChartTheory.visible_iff.mp ⟨_, hz⟩
  have q : |((ζp).warp.bend ((ζp).warp.unbend (axleCoord z))).2| ≤ 1 :=
    abs_le.mpr (t.legal.aperture.slope lit)
  rw [t.warp.bend_unbend] at q
  exact q

theorem wage_at {d} {f} (hd : d ∈ r.box) (hf : r.Ret d f) :
    Wage d 0 (Request.atW f) :=
  t.hot.works.atW hd hf

theorem wage_mul {d} {j k : ℤ} {f g} (hd : d ∈ r.box)
    (hf : Wage 0 j f) (hg : Wage d k g) :
    Wage d (j+k) (f*g) := by
  simpa only [zero_add] using t.hot.works.mul (by rwa [zero_add]) hf hg

theorem wage_const {d} {j : ℤ} {f g} (hd : d ∈ r.box)
    (hf : Wage 0 0 f) (hg : Wage d j g) :
    Wage d j (f*g) := by
  simpa only [zero_add] using t.wage_mul hd hf hg

theorem wage_cash {d} {j : ℤ} {g} (hd : d ∈ r.box) (n)
    (hf : Owes f) (hg : Wage d j g) :
    Wage d j (fun b z => (ζp).coin n f b z.1 * g b z) :=
  t.wage_const hd (t.wage_at t.hot.zero (t.cash n hf)) hg

variable [ChartTheory]

theorem price {n} {z : Axle ι ρ} (hz : (ζp).mark n z ≠ 0) :
    Price 0 z.2 := by kgrow [t.bound hz]

omit [ChartTheory] in
theorem pair_mark {d} {μ : ℤ} {y} (hd : d ∈ r.box) (hy : (ζp).Paired r d μ y) (n) :
    (ζp).Paired r d μ (fun b z => (ζp).mark n z.1 * y b z) := by
  have q := t.hot.closed.atW t.hot.zero (t.mark n)
  have r := t.hot.closed.mul (by rwa [zero_add]) q hy
  rw [zero_add,zero_add] at r
  exact r

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable [ArcTheory] [Hull.SepTheory] [IntegrationTheory]

/-- Stamp a paired profile's slot values on a waveform, paying
a light cutoff. -/
theorem sticker {d} {μ : ℤ} {y} (hd : d ∈ r.box) (hy : (ζp).Paired r d μ y) (n)
    (a : Pool m) :
    ∃ f, Wage d (-μ) f ∧ ∀ b z τ k, (ζp).Slot a τ k →
      f b (z, τ) = (ζp).mark n z * y b (z, (ζp).plot k) :=
  t.hot.sticker hd (t.pair_mark hd hy n)
    (fun _ _ ne => t.price (left_ne_zero_of_mul ne)) a

end Till

/-! ## Money stickers -/

namespace Pump

variable (p : Pump m)

/-- The full money phase, at an arbitrary slot. Affine coordinates. -/
def pay (a : Pool m) (μ : ℤ) (x : Coord K) (k : K) : KC :=
  KC.phase (μ * contract (p.wing.w 0 x) (p.roll.money p.h a 1 k))

/-- The offset part. -/
def offset (a : Pool m) (μ : ℤ) (x : Coord K) : KC :=
  KC.phase (μ * contract (p.wing.w 0 x) (p.roll.shift a))

end Pump

namespace Till

variable (t : Till s h A band r)
include t

theorem offset (a : Pool m) (μ : ℤ) (ht : solo a = false ∨ μ = 0) :
    Owes ((ζp).offset a μ) := by
  have hz : Owes ((ζp).offset a 0) := by
    unfold Pump.offset
    simp only [Int.cast_zero, zero_mul]
    exact Paid.const t.basis _
  rcases ht with ht|rfl
  · obtain ⟨p,n⟩ := t.co.tolls a ht
    refine Int.induction_on μ hz ?_ ?_
    · intro i ih
      unfold Pump.offset
      simp only [Int.cast_add, Int.cast_one, add_mul, one_mul, KC.phase_add]
      exact Paid.mul t.basis ih p
    · intro i ih
      unfold Pump.offset
      simp only [Int.cast_sub, Int.cast_one, sub_mul, one_mul]
      simp_rw [sub_eq_add_neg, KC.phase_add, ← KC.conj_phase]
      exact Paid.mul t.basis ih n
  · exact hz

theorem pay_formula {z : Axle ι ρ} (lit : Stave.Bright ((ζp).light (axleCoord z)))
    (a : Pool m) (μ : ℤ) (k : K) (b : β) :
    (ζp).pay a μ ((ζp).aff z) k =
      (ζp).offset a μ ((ζp).aff z) *
      ((ζp).req r).payment μ b (z,(ζp).plot k) := by
  let x := (ζp).aff z
  let W := (ζp).wing.w 0 x
  have c := t.legal.calibration (a := x) lit
  have e : (ζp).warp.bend x = axleCoord z := t.warp.bend_unbend _
  have p : contract W ((ζp).roll.P h) =
      z.2 * (ζp).warp.g (axleCoord z) - (ζp).wing.leg (axleCoord z) := by
    calc
      _ = contract W ((ζp).wing.p x.1) := congrArg _ (t.co.P _)
      _ = ((ζp).warp.bend x).2 * (ζp).warp.g ((ζp).warp.bend x) -
          (ζp).wing.leg ((ζp).warp.bend x) := c.wp
      _ = _ := by rw [e]; rfl
  have q : contract W ((ζp).roll.Q h) = (ζp).warp.g (axleCoord z) := by
    rw [← e]; exact (congrArg _ (t.co.Q _)).trans c.wq
  unfold Pump.pay Pump.offset Request.payment
  rw [← KC.phase_add]
  congr 1
  change (μ:K) * contract W ((ζp).roll.money h a 1 k) =
    μ * contract W ((ζp).roll.shift a) + μ * ((ζp).roll.chirp h) *
      ((z.2 - (ζp).roll.plot h k) * (ζp).warp.g (axleCoord z) -
        (ζp).wing.leg (axleCoord z))

  rw [Roll.money, one_smul, one_smul, contract_add, contract_smul,
    sub_eq_add_neg, ← neg_smul, contract_add, contract_smul, p, q]
  ring

variable [ChartTheory]

/-- Exact extension for slot-dependent money: a paired profile
that agrees (including the light cutoff) on the slot plots. -/
theorem pay_paired (a : Pool m) (μ : ℤ) (ht : solo a = false ∨ μ = 0) (n : ℕ) :
    ∃ y, (ζp).Paired r 0 μ y ∧ SmallBack y ∧
      ∀ b z k, y b (z,(ζp).plot k) = (ζp).mark n z * (ζp).pay a μ ((ζp).aff z) k := by
  have y := t.hot.closed.atW t.hot.zero (t.cash n (t.offset a μ ht))
  have m := t.hot.closed.mul (by rw [zero_add]; exact t.hot.zero) y
    (t.hot.closed.payment μ trivial)
  rw [zero_add,zero_add] at m
  refine ⟨_, m, fun _ _ ne => t.price (left_ne_zero_of_mul (left_ne_zero_of_mul ne)), ?_⟩
  intro b z k
  change (ζp).mark n z * _ * _ = _
  rw [mul_assoc]
  rcases eq_or_ne ((ζp).mark n z) 0 with e|e
  · rw [e, zero_mul, zero_mul]
  · rw [t.pay_formula (ChartTheory.visible_iff.mp ⟨_, e⟩) a μ k b]

theorem pay_wave [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
    [ArcTheory] [Hull.SepTheory] [IntegrationTheory]
    (a : Pool m) (μ : ℤ) (ht : solo a = false ∨ μ = 0) :
    ∃ g, Wage 0 (-μ) g ∧ ∀ b z τ k, (ζp).Slot a τ k → (ζp).mark 3 z ≠ 0 →
      g b (z, τ) = (ζp).pay a μ ((ζp).aff z) k := by
  obtain ⟨y,hy,sm,e⟩ := t.pay_paired a μ ht 4
  obtain ⟨g,hg,q⟩ := t.hot.sticker t.hot.zero hy sm a
  refine ⟨_, hg, ?_⟩
  intro b z τ k s hz
  have four : (ζp).mark 4 z = 1 :=
    ChartTheory.flare_one (ChartTheory.flare_nonzero hz).le
  rw [q _ _ _ _ s, e, four, one_mul]

end Till

/-! ## Paying for derivatives -/

/-- Direction supported in the ruling coordinates and the cloud
mask variable. -/
def stroke : Coord K × K →ₗ[K] Step ι ρ where
  toFun z := (((0,0,0,z.1.1),z.1.2),z.2)
  map_add' _ _ := by simp only [Prod.mk_add_mk, zero_add]; rfl
  map_smul' _ _ := by simp [Prod.smul_mk]

section

open scoped Matrix

namespace Pump

variable (p : Pump m) (i : K4)

/-- The affine chart direction corresponding to a given spatial derivative. -/
def observer (a : Coord K) : Coord K := p.chart.inverse (p.chart.pos a) i

/-- Advance in clock phase in response to this direction. We use
the windless gear and interpolate linearly in direction. Thus even
without regard for bright support, we have a paid coupon. -/
def advance (a : Coord K) : Mode m K :=
  letI := Fintype.ofFinite (Cart.Index (Coord K))
  ∑ d, Cart.coord (p.observer i a) d • difZ (Yard.calm p.roll p.h) a (Cart.unit d)

/-- Total direction in slope coordinates and on the cloud mask.
The mask address must follow the mask part of the phase advance. -/
def course (a : Coord K) : Coord K × K :=
  (difZ p.warp.bend a (p.observer i a), p.advance i a (Yard.clock p.h .mask))

/-- Twist from a carrier. -/
def tip (a : Coord K) (v : Mode m K) : KC :=
  KC.I * (2 * K.pi) * (v ⬝ᵥ p.advance i a)

/-- Covariant derivative of a waveform, with carrier `v`. Includes
an extra light cutoff at level 4 for payment purposes. -/
def blade (v : Mode m K) (y : Profile β ι ρ) : Profile β ι ρ :=
  fun b z =>
    p.mark 4 z.1 * (difZ (y b) z (stroke (p.course i (p.aff z.1))) +
      p.tip i (p.aff z.1) v * y b z)

theorem blade_affine {v : K → Mode m K} {k} {v₁} (e : v k = v 0 + k • v₁)
    (y : Profile β ι ρ) (b z) :
    p.blade i (v k) y b z =
      p.blade i (v 0) y b z + k *
        (p.mark 4 z.1 * p.tip i (p.aff z.1) v₁ * y b z) := by
  unfold blade tip
  rw [e, add_dotProduct, smul_dotProduct, smul_eq_mul, KC.ofK_add, KC.ofK_mul]
  ring

theorem advance_eq [ArcTheory] {F : Coord K → Mode m K} {a}
    (ha : HolAt F a)
    (d : difZ F a = difZ (Yard.calm p.roll p.h) a) :
    difZ F a (p.observer i a) = p.advance i a := by
  let := Fintype.ofFinite (Cart.Index (Coord K))
  rw [ha.difZ_eq_sum, d]
  rfl

end Pump

namespace Till

variable (t : Till s h A band r) (i : K4)
include t

theorem observer (d) :
    Owes (fun a => Cart.coord ((ζp).observer i a) d) := by
  rcases d with (⟨j,_⟩|_)
  · exact t.installed.inv_fst i j
  · exact t.installed.inv_snd i

theorem advance (j) :
    Owes (fun a => (ζp).advance i a j) := by
  let := Fintype.ofFinite (Cart.Index (Coord K))
  unfold Pump.advance
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, KC.ofK_sum, KC.ofK_mul]
  exact Paid.sum t.basis
    (fun d => Paid.mul t.basis (t.observer i d) (t.co.dif _ _)) _

theorem tip (v) :
    Owes (fun a => (ζp).tip i a v) := by
  unfold Pump.tip dotProduct
  simp_rw [KC.ofK_sum, KC.ofK_mul]
  exact Paid.mul t.basis (Paid.const t.basis _)
    (Paid.sum t.basis (fun d => Paid.mul t.basis (Paid.const t.basis _) (t.advance i d)) _)

theorem hol_slope (a) : HolAt (ζp).warp.slope a :=
  ⟨_, t.warp.slope.hol _⟩

variable [ArcTheory]

theorem diff {F : Coord K → K} (hF : ∀ a, HolAt F a)
    (paid : Owes (fun a => F a)) (u : Coord K) :
    Owes (fun a => (difZ F a u : K)) := by
  have eq (a) : ((difZ F a u : K) : KC) = difZ (fun x => (F x : KC)) a u :=
    ((hF a).difZ_linear (Algebra.linearMap K KC) u).symm
  simp_rw [eq]
  exact t.access.diff paid u

theorem slope (i) :
    Owes (fun a => (difZ (ζp).warp.slope a ((ζp).observer i a) : K)) := by
  let := Fintype.ofFinite (Cart.Index (Coord K))
  conv =>
    rhs; ext a; rw [(t.hol_slope a).difZ_eq_sum, KC.ofK_sum]
  simp_rw [smul_eq_mul, KC.ofK_mul]
  exact Paid.sum t.basis
    (fun d => Paid.mul t.basis (t.observer i d)
      (t.diff t.hol_slope t.installed.slope.val _)) _

theorem course (d) :
    Owes (fun a => Cart.coord ((ζp).course i a) d) := by
  have eq (a v) : difZ (ζp).warp.bend a v = (v.1, difZ (ζp).warp.slope a v) := by
    unfold Warp.bend
    rw [HolAt.id.fst.difZ_pair (t.hol_slope _), HolAt.id.difZ_fst, difZ_id]
  unfold Pump.course
  simp_rw [eq]
  rcases d with ((d|d)|d)
  · exact t.observer i (.inl d)
  · exact t.slope i
  · exact t.advance i _

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable {d : MI σ} {j : ℤ} {y : Profile β ι ρ}

theorem wage_blade (hd : d ∈ r.box) (hy : Wage d j y) (v) :
    Wage d j ((ζp).blade i v y) := by
  let := Fintype.ofFinite (Cart.Index (Coord K × K))
  let st := t.hot.works.stable (j := j) hd
  have hdif (u : Coord K × K) :
      Wage d j (fun b z => difZ (y b) z (stroke u)) :=
    t.hot.works.dif hd hy ⟨rfl,rfl⟩
  have q := st.add
    (st.sum (u := Finset.univ) (fun k _ =>
      t.wage_cash hd 4 (t.course i k) (hdif (Cart.unit k))))
    (t.wage_cash hd 4 (t.tip i v) hy)
  convert q using 1
  funext b z
  have hol := t.hot.hol_wave hd hy b z
  simp only [Pump.blade, mul_add, Pi.add_apply, Finset.sum_apply, Pump.coin]
  congr 1
  · conv =>
      lhs; rw [← Cart.sum_coord ((ζp).course i _), map_sum, hol.difZ_dir_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_smul, hol.difZ_dir_smul, Algebra.smul_def, mul_assoc]
    rfl
  · rw [mul_assoc]

variable [ChartTheory] [Hull.SepTheory] [IntegrationTheory]

/-- Tick index, as a multiplier. -/
theorem tick (p : Pool m) (n) :
    ∃ g, Wage 0 0 g ∧ ∀ b z τ k, (ζp).Slot p τ k → g b (z,τ) = (ζp).mark n z * k := by
  have y := t.hot.closed.shape (χ := fun v => ((ζp).freq * v : K))
    ⟨by zmove, fun _ => by zmove⟩
  obtain ⟨g,hg,e⟩ := t.sticker t.hot.zero y n p
  refine ⟨g,hg,?_⟩
  intro b z τ k s
  rw [e _ _ _ _ s]
  change (ζp).mark n z * ((ζp).freq * (k/(ζp).freq) : K) = _
  rw [mul_div_cancel₀ _ t.hot.freq_pos.ne']

/-- Payment criterion for slot-dependent carriers. Match at a true
slot or (e.g., off slot) match even with arbitrary slot number.
For a constant carrier, with no slot dependence or pool, use
`wage_blade` directly. -/
theorem blade (hd : d ∈ r.box) (hy : Wage d j y)
    (p : Pool m) (v : K → Mode m K) (hv : ∃ w, ∀ k, v k = v 0 + k • w)
    {g : Profile β ι ρ} (hg : ∀ b z,
      (∃ k, (ζp).Slot p z.2 k ∧ g b z = (ζp).blade i (v k) y b z) ∨
      (∀ k, g b z = (ζp).blade i (v k) y b z)) :
    Wage d j g := by
  obtain ⟨w,hw⟩ := hv
  obtain ⟨m,hm,e⟩ := t.tick p 5
  have ok := (t.hot.works.stable hd).add (t.wage_blade i hd hy (v 0))
    (t.wage_const hd hm (t.wage_cash hd 4 (t.tip i w) hy))
  convert ok using 1
  funext b z
  change _ = (ζp).blade i (v 0) y b z +
    m b z * ((ζp).mark 4 z.1 * (ζp).tip i ((ζp).aff z.1) w * y b z)
  rcases hg b z with ⟨k,s,eq⟩|eq
  · rcases z with ⟨z,τ⟩
    rw [eq, (ζp).blade_affine i (hw k), e _ _ _ _ s]
    rcases eq_or_ne ((ζp).mark 4 z) 0 with h|h
    · simp [h]
    have h5 : (ζp).mark 5 z = 1 := ChartTheory.flare_one (ChartTheory.flare_nonzero h).le
    rw [h5, one_mul]
  · have both := (ζp).blade_affine i (hw 1) y b z
    rw [← eq 1, ← eq 0, KC.ofK_one, one_mul, eq_comm, add_eq_left] at both
    rw [eq 0, both, mul_zero, add_zero]

end Till

end

/-! ## Streams -/

omit [SmoothBranching.ADS.Request] [Design] [Forecast] [E.Size] in
private theorem at_min {X : Type} [Add X] [SMul K X]
    {f : X → K} {x v a} (d : HasDifZ f x v a) (h : ∀ y, f x ≤ f y) :
    a = 0 := by
  by_contra ne
  obtain ⟨p,hp⟩ := exists_low ne
  obtain ⟨q,hq⟩ := d (p+1)
  let z := mon q
  have hz : 0 < z := mon_pos _
  have small : Price q z := .mon _
  rcases lt_or_gt_of_ne ne with neg|pos
  · have e := ((hq z small hz.ne').high (lt_add_one p)).abs_lt hp
    rw [abs_of_neg neg, abs_lt, smul_eq_mul] at e
    have b := mul_nonneg (inv_nonneg.mpr hz.le) (sub_nonneg.mpr (h (x + z • v)))
    linarith only [b,e.2]
  · have e := ((hq (-z) small.neg (neg_ne_zero.mpr hz.ne')).high (lt_add_one p)).abs_lt hp
    rw [abs_of_pos pos, abs_lt, smul_eq_mul] at e
    have b := mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr (neg_nonpos.mpr hz.le)) (sub_nonneg.mpr (h (x + (-z) • v)))
    linarith only [b,e.1]

namespace Pump

variable (p : Pump m)

/-- The switch factor for a move to an adjacent point. -/
def latch (o : Axis.Use) (s : Side) (a : Coord K) : K :=
  match s with
  | .plus => p.wing.aboveFactor a.1 o a.2
  | .minus => p.wing.belowFactor a.1 o a.2

/-- Weight including stretch to affine coordinates. -/
def factor (o : Axis.Use) (s : Side) (a : Coord K) : K :=
  p.warp.stretch (p.warp.bend a) * p.latch o s a

/-- The child integrand (as a waveform). -/
def weighted (o : Axis.Use) (s : Side) (y : Profile β ι ρ) : Profile β ι ρ :=
  fun b z => p.factor o s (p.aff z.1) * y b z

def flow (o : Axis.Use) (s : Side) (y : Profile β ι ρ) : Profile β ι ρ :=
  Cloud.stream s 1 (p.weighted o s y)

/-- The stream, in slope coordinates. -/
def rinse (o : Axis.Use) (cut : K4 → K) (y : Profile β ι ρ) : Profile β ι ρ :=
  fun b z =>
    p.mark 3 z.1 * cut (p.pos (axleCoord z.1)) *
      (p.flow o .minus y b z + p.flow o .plus y b z)

end Pump

omit [E.Size] in
theorem Pump.tick_eq (p : Pump m) (x : Coord K) :
    p.wing.tick x.1 x.2 = difZ p.wing.hinge x (0,1) := by
  apply difZ_congr_line
  rcases x with ⟨_,_⟩
  exact .of_forall (by simp [Wing.latch])

namespace Till

variable (t : Till s h A band r) [ArcTheory] [Finite ρ]
include t

theorem hinge (a) : HolAt (ζp).wing.hinge a :=
  HolAt.comp (g := fun z : (ρ → K) × Coord K => (ζp).wing.hinge z.2)
    ⟨_, t.qual.hinge.hol (0,a)⟩ ((HolAt.const 0).pair .id)

theorem switch (a) (ne : (ζp).wing.tick a.1 a.2 ≠ 0) :
    (ζp).wing.hinge a ≠ 0 ∧ (ζp).wing.hinge a ≠ 1 := by
  rw [Pump.tick_eq] at ne
  have d := (t.hinge a).hasDifZ (0,1)
  constructor
  · intro e
    exact ne (at_min d (fun x => e.le.trans (t.legal.aperture.hinge x).1))
  · intro e
    exact neg_ne_zero.mpr ne (at_min d.neg
      (fun x => neg_le_neg ((t.legal.aperture.hinge x).2.trans e.ge)))

theorem factor (o s') : Owes (fun a => (ζp).factor o s' a) := by
  simp_rw [Pump.factor, KC.ofK_mul]
  refine Paid.mul t.basis t.installed.stretch ?_
  have tick : Owes (fun a => (ζp).wing.tick a.1 a.2) := by
    simp_rw [Pump.tick_eq]
    exact t.diff t.hinge t.co.hinge _
  cases s'
  · cases o
    · exact tick
    · change Owes (fun a => ((ζp).wing.hinge a - 1 : K))
      simp_rw [sub_eq_add_neg, KC.ofK_add]
      exact Paid.add t.basis t.co.hinge (Paid.const t.basis _)
  · cases o
    · exact tick
    · exact t.co.hinge

theorem fence {a o s'} (ne : (ζp).factor o s' a ≠ 0)
    (lit : Stave.Bright ((ζp).chart.light a))
    (shine : 0 < (ζp).wing.shine a.1) :
    (ζp).warp.limit s' ((ζp).warp.bend a) = 1 := by
  have e : (ζp).latch o s' a ≠ 0 := right_ne_zero_of_mul ne
  cases s'
  · apply t.legal.aperture.guard_plus lit shine
    cases o
    · exact (t.switch a e).2
    · exact sub_ne_zero.mp e
  · apply t.legal.aperture.guard_minus lit shine
    cases o
    · exact (t.switch a e).1
    · exact e

variable [ChartTheory]

/-- Wage for a rinsed waveform in an illuminated stream. The debt
of this intermediate expression does not have to be zero. -/
theorem stream {d j} (hd : d ∈ r.box) {y} (hy : Wage d j y)
    (shine : ∀ b z, y b z ≠ 0 → (ζp).mark 3 z.1 ≠ 0 ∧
      0 < (ζp).wing.shine (axleCoord z.1).1)
    (o) :
    Wage d j ((ζp).rinse o s.kit.cut y) := by
  let root := (ζp).coin (β := β) (ι := ι) (ρ := ρ) 3
    (fun a => s.kit.cut ((ζp).chart.pos a))
  have rt : r.Ret 0 root := t.cash 3 t.co.cut
  have rs (b z) (ne : root b z ≠ 0) : |z.2| ≤ 1 :=
    t.bound (left_ne_zero_of_mul ne)
  have more {z : Axle ι ρ} (ne : (ζp).mark 3 z ≠ 0) : (ζp).mark 4 z = 1 :=
    ChartTheory.flare_one (ChartTheory.flare_nonzero ne).le
  have side (i) : Wage d j (Request.atW root * (ζp).flow o i y) := by
    have w : Wage d j ((ζp).weighted o i y) := by
      convert t.wage_cash hd 4 (t.factor o i) hy using 1
      funext b z
      unfold Pump.coin Pump.weighted
      rcases eq_or_ne (y b z) 0 with eq|ne
      · rw [eq, mul_zero, mul_zero]
      · rw [more (shine b z ne).1, one_mul]
    have guard : ((ζp).req r).Guard i (((ζp).palette 0).fence i 4) := ⟨_,rfl⟩
    refine t.hot.works.stream hd w guard rt one_pos .one ?_ rs
    intro b z ne
    obtain ⟨nz,pos⟩ := shine b z (right_ne_zero_of_mul ne)
    have f : (ζp).factor o i ((ζp).aff z.1) ≠ 0 := by
      intro e
      apply ne
      rw [Pump.weighted, e, KC.ofK_zero, zero_mul]
    have gg := t.fence f (ChartTheory.visible_iff.mp ⟨_,nz⟩) pos
    unfold Pump.aff at gg
    rw [t.warp.bend_unbend] at gg
    refine ⟨t.bound nz, ?_⟩
    change (ζp).mark 4 z.1 * flare 4 ((ζp).warp.limit i (axleCoord z.1)) = 1
    rw [more nz, gg, ChartTheory.flare_one (by norm_num),one_mul]
  convert (t.hot.works.stable hd).add (side .minus) (side .plus) using 1
  funext b z
  exact mul_add _ _ _

end Till

/-! ## Debt stripping at streams -/

namespace Pump
variable (p : Pump m)

/-- Keep slot number fixed and apply a money phase. -/
def cash (a : Pool m) (μ : ℤ) (k : K) (y : Profile β ι ρ) : Profile β ι ρ :=
  fun b z => p.pay a μ (p.aff z.1) k * y b z

/-- Through a slot, the incoming and outgoing money phases have
opposite signs. -/
def swirl (o : Axis.Use) (cut : K4 → K) (a : Pool m) (μ : ℤ) (k : K)
    (y : Profile β ι ρ) : Profile β ι ρ :=
  p.cash a μ k (p.rinse o cut (p.cash a (-μ) k y))

omit [E.Size] in
/-- Dependence of the stream on just one mask address. -/
theorem rinse_congr (o) (cut) {y y' : Profile β ι ρ} {b} {τ}
    (eq : ∀ z, y b (z, τ) = y' b (z, τ)) (z) :
    p.rinse o cut y b (z, τ) = p.rinse o cut y' b (z, τ) := by
  have one (s) : p.flow o s y b (z, τ) = p.flow o s y' b (z, τ) := by
    simp only [flow, Cloud.stream, weighted, eq]
  rw [rinse,rinse,one,one]

end Pump

omit [E.Size] in
theorem Pump.rinse_zero (p : Pump m) (o) (cut) {y : Profile β ι ρ} {b} {τ}
    (eq : ∀ z, y b (z, τ) = 0) (z) :
    p.rinse o cut y b (z, τ) = 0 := by
  simp [Pump.rinse, Pump.flow, Cloud.stream, Pump.weighted, eq]

namespace Till

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable [ArcTheory] [ChartTheory] [Hull.SepTheory] [IntegrationTheory]

variable (t : Till s h A band r)
include t

/-- A waveform can be streamed with the two opposite money
phases. The slot is the same through the stream; the input is
assumed zero off true slots. -/
theorem swirl {d} (hd : d ∈ r.box) {y} (hy : Wage d 0 y)
    (shine : ∀ b z, y b z ≠ 0 → (ζp).mark 3 z.1 ≠ 0 ∧
      0 < (ζp).wing.shine (axleCoord z.1).1)
    (o) (a : Pool m) (μ : ℤ) (ht : solo a = false ∨ μ = 0)
    (hit : ∀ b z, y b z ≠ 0 → ∃ k, (ζp).Slot a z.2 k) :
    ∃ g, Wage d 0 g ∧
      (∀ b z k, (ζp).Slot a z.2 k → g b z = (ζp).swirl o s.kit.cut a μ k y b z) ∧
      (∀ b z, g b z ≠ 0 → ∃ k, (ζp).Slot a z.2 k) := by
  obtain ⟨X,hX,eX⟩ := t.pay_wave a (-μ) (ht.imp_right (neg_eq_zero.mpr))
  have hx : Wage d μ (X * y) := by simpa using t.wage_mul hd hX hy
  have st := t.stream hd hx (fun b z ne => shine b z (right_ne_zero_of_mul ne)) o
  obtain ⟨Z,hZ,eZ⟩ := t.pay_wave a μ ht
  have g := t.wage_mul hd hZ st
  rw [neg_add_cancel] at g
  refine ⟨_,g,?_,?_⟩
  · rintro b ⟨z,τ⟩ k sl
    have eq (v) : (X * y) b (v,τ) = (ζp).cash a (-μ) k y b (v,τ) := by
      simp only [Pi.mul_apply, Pump.cash]
      rcases eq_or_ne (y b (v,τ)) 0 with e|ne
      · rw [e, mul_zero, mul_zero]
      · rw [eX _ _ _ _ sl (shine b _ ne).1]
    rw [Pi.mul_apply, Pi.mul_apply, (ζp).rinse_congr _ _ eq, Pump.swirl, Pump.cash]
    rcases eq_or_ne ((ζp).mark 3 z) 0 with e|ne
    · simp [Pump.rinse, e]
    · rw [eZ _ _ _ _ sl ne]
  · rintro b ⟨z,τ⟩ ne
    by_contra fail
    refine right_ne_zero_of_mul ne ((ζp).rinse_zero _ _ ?_ z)
    intro v
    exact mul_eq_zero_of_right _ (not_ne_iff.mp (fun m => fail (hit b (v,τ) m)))

end Till

/-! ## Depositing a wave -/

namespace Till

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable [ArcTheory] [ChartTheory] [Hull.SepTheory] [IntegrationTheory]

variable (t : Till s h A band r)
include t

/-- Array of pulses with a paired ink profile. The supplied charge
cancels the transaction payment; this also includes a trivial
option with both zero (e.g. for other legs). -/
theorem imprint {d} (hd : d ∈ r.box)
    {q : K} {χ : K → KC} (paint : (ζp).Paint q χ)
    (a : Pool m) (μ : ℤ) (ht : solo a = false ∨ μ = 0)
    {Y} (ink : (ζp).Paired r d (-μ) Y)
    {F} (paid : Owes F) :
    ∃ g, Wage d 0 g ∧
      (∀ b z τ k, (ζp).Slot a τ k → g b (z, τ) =
        χ (q * ((ζp).tick a τ - k)) * χ ((ζp).plot k) *
          Y b (z,(ζp).plot k) * (ζp).pay a μ ((ζp).aff z) k *
          (ζp).coin 3 F b z) ∧
      (∀ b z, g b z ≠ 0 → ∃ k, (ζp).Slot a z.2 k) := by
  obtain ⟨X,hX,sm,e⟩ := t.pay_paired a μ ht 4
  have hx : (ζp).Paired r d 0 (X * Y) := by
    simpa using t.hot.closed.mul (by rwa [zero_add]) hX ink
  obtain ⟨z,hz,eq,hit⟩ :=
    paint.imprint t.hot hd hx (fun _ _ ne => sm _ _ (left_ne_zero_of_mul ne)) a
  rw [neg_zero] at hz
  refine ⟨_, t.wage_cash hd 3 paid hz, ?_, ?_⟩
  · intro b v τ k sl
    rw [eq _ _ _ _ sl, Pi.mul_apply, Pi.mul_apply, e]
    change (ζp).coin 3 F b v * _ = _ * (ζp).coin 3 F b v
    rcases eq_or_ne ((ζp).mark 3 v) 0 with h|h
    · simp [Pump.coin,h]
    · rw [show (ζp).mark 4 v = 1 from ChartTheory.flare_one (ChartTheory.flare_nonzero h).le]
      ring
  · rintro b ⟨v,τ⟩ ne
    exact hit b v τ (right_ne_zero_of_mul ne)

end Till

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Unary
