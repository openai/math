module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XDriver
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPairStep -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorBalance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineBandTaylor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Winning driver (EXLow)

Double sweep in the two charts.

* Variation estimates at the station. Jet expressions have fixed polynomial
  cost; a slow slope thus leaves very small overhead.
* Marker geometry, overlaps, and periodic cutoffs across a subpower gap.
* Single-side sweep (`State.sweep`).
* Successive application with zero force; using the overlap to initialize
  and preserve accuracy without losses.
* Finite difference to solve the forced linearization (`Forced.solution`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

-- begin internal

namespace Run
open scoped Dominance Epoch Price

open ER Cyl Set Filter Topology
open ER.Inp

abbrev slopeFee [Epoch] := Epoch.tiny 28000000

abbrev df := fderiv ℝ localF

/-! ## Station variation

Use the Taylor budget on the coordinate reduced equation,
a rational expression (`localF`); on relevant jets its derivative gives
the variation via `p_rep`. Only one fixed degree loss occurs
even in all-order band estimates: the metric itself (which controls
denominators) pays no jet surcharge and has the same slope as the
full input.
-/

abbrev Paid [Epoch] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Inp ℝ → E) :=
  ∃ n, TaylorCost (X 4) f n ∧ (n : ℝ) ≤ Epoch.big 99

lemma priceJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : Inp ℝ → E} (h : VReg f) :
    Usually (Paid f) := by
  obtain ⟨n, hn⟩ := h.taylor (X 4)
  exact (Early.const 99 (n : ℝ)).lt_big.mono fun h' => ⟨n, hn, h'.le⟩

lemma paid : Usually (Paid localF ∧ Paid df) :=
  (priceJet vreg_localF).and (priceJet vreg_localF.fderiv)

epoch_bundle Shop where
  marks := markersX
  sb := station_bounds
  costs := paid
  periodic := stationX_periodic
  zero := stationX_zero
  transfer := stationX_transfer
  patch := patch_cocycle
  solver := solve_stationX

attribute [local instance] Shop.sb
open scoped Real
variable [Epoch] {D : Driver} {T : ℋ ℝ} {w w' : Trial} {s : Side}
  {Y Z : ℋ (Set (X 4))} {x : ℋ (X 4)} {a a' : ℋ ℝ}
  {f g g' u v : ℋ TenF} {p q b c d : ℝ}

section

abbrev charge (b : ℝ) := (2*b) * Epoch.big 99
abbrev F [Cur] (s : Side) := (stationX s).F
abbrev P [Cur] (s : Side) := (stationX s).linF
abbrev jet [Cur] (s : Side) := (stationX s).input
abbrev tangent := (0 : Frozen).input

section
variable [Cur] {g u : TenF} {x : X 4}

lemma p_rep (h : (jet s g x).Good) :
    P s g u x = df (jet s g x) (tangent u x) :=
  (fderiv_localF h _).symm

omit [Epoch] [Cur] in
lemma input_sub (p : Frozen) (hu : CAt 2 u x) (hg : CAt 2 g x) :
    p.input u x - p.input g x = tangent (u - g) x := by
  have h := p.input_add hg (show CAt 2 (u-g) x from hu.sub hg)
  rw [add_sub_cancel] at h
  exact sub_eq_iff_eq_add'.mpr h

lemma p_raw : P s g u x =
    (jet s g x).linF (jet s g x).u (jet s g x).r (tangent u x) := rfl

lemma p_sub {v : TenF} (hu : CAt 2 u x) (hv : CAt 2 v x) :
    P s g (u-v) x = P s g u x - P s g v x := by
  rw [p_raw, p_raw, p_raw, ← input_sub 0 hu hv]
  exact (linF_linear ..).map_sub _ _

lemma p_smul (a : ℝ) : P s g (a • u) x = a • P s g u x := by
  rw [p_raw, p_raw, tangent, Frozen.input_smul, Pi.smul_apply, (linF_linear ..).map_smul]

lemma p_congr {v : TenF} (he : u =ᶠ[𝓝 x] v) : P s g u x = P s g v x := by
  have ht : tangent u =ᶠ[𝓝 x] tangent v := withData_congr he .rfl
  rw [p_raw, p_raw, ht.self_of_nhds]

lemma p_zero (he : u =ᶠ[𝓝 x] 0) : P s g u x = 0 := by
  rw [p_congr he, p_raw, tangent, Frozen.input_zero, Pi.zero_apply, (linF_linear ..).map_zero]

end

abbrev V := View.of H (E := X 4)
abbrev W := View.all H (X 4)

/-- Slow size tests used on the values of the equation; two derivatives
suffice. All order-two jets have cost at most twice the slope; denominators
only depend on the metric (temporal compact via nearness). -/
structure Body (s : Side) (Y : ℋ (Set (X 4))) (b : ℝ) (g : ℋ TenF) : Prop where
  zone : Ev (Y ⊆ tube 1)
  slope : 0 ≤ b
  near : (V Y).Bd (-0.02) (g - station.g s)
  two : (V Y).Low 2 (2*b) g

lemma Body.restrict (h : Body s Y b g) (z : Ev (Z ⊆ Y)) : Body s Z b g :=
  ⟨by evt [z, h.zone]; exact z.trans ‹_›, h.slope,
    h.near.restrict (View.of_sub z), h.two.restrict (View.of_sub z)⟩

lemma Body.body (hs : 0 ≤ b) (hg : (V Y).Band 0 b 0 g)
    (hz : Ev (Y ⊆ tube 1)) (hn : (V Y).Bd (-0.02) (g - station.g s)) :
    Body s Y b g :=
  ⟨hz, hs, hn, by simpa [max_eq_left hs] using hg 2⟩

lemma station_data [Shop] (s : Side) (hz : Ev (Y ⊆ tube 1)) :
    (V Y).Band 0 0 0 (stationX s).data := by
  refine View.Band.data ?_ .zero .zero
  intro m
  simp only [max_self, mul_zero, add_zero]
  apply View.low_of.mpr
  intro y hy
  have : Ev (y ∈ tube 1) := by evt [hy, hz]; exact hz hy
  simp only [Real.rpow_zero]
  exact ((StationBounds.aux s y this).lower le_top).of_ordinary

lemma station_body [Shop] [Ladder] (s : Side) (hz : Ev (Y ⊆ tube 1)) (hs : 0 ≤ b) :
    Body s Y b (station.g s) := by
  refine ⟨hz, hs, View.bd_of.mpr (fun _ _ => ?_), ?_⟩
  · simp only [sub_self, Pi.zero_apply]
    dominance only
  apply View.low_of.mpr
  intro y hy
  have : Ev (y ∈ tube 1) := by evt [hy, hz]; exact hz hy
  have hl : (2 : ℕ) ≤ stationLevel s := by
    have hroot : 20 ≤ root := by price only
    have : 20 ≤ cfg.r := hroot
    cases s <;> simp only [stationLevel, Station.nearLevel, Station.farLevel] <;> omega
  exact (((StationBounds.g s y this).lower (by exact_mod_cast hl)).of_ordinary).mono
    (by dominance only [hs])

lemma tangent_two (h : (V Y).Low 2 c u) (hx : Ev (x ∈ Y)) :
    H.Bd c (tangent u x) := by
  have h' : (V Y).Low 0 c (tangent u) :=
    View.Low.input h (by rw [Frozen.data_zero]; exact .zero)
  exact h'.bd.of_val x hx

namespace Body

variable (h : Body s Y b g)
include h

lemma tube (hx : Ev (x ∈ Y)) : Ev (x ∈ tube 1) := by
  evt [hx, h.zone] with hx hz
  exact hz hx

lemma delta (hx : Ev (x ∈ Y)) : Cv (g x - station.g s x) 0 := by
  have hg : H.Bd (-0.02) (g x - station.g s x) := h.near.of_val x hx
  rw [cv_zero_iff]
  dominance only [hg]

lemma regular (hx : Ev (x ∈ Y)) : Ev (CAt 2 g x) :=
  h.two.uc x hx 2 le_rfl

section
variable (h' : Body s Y b g')
include h'

lemma delta₂ (hx : Ev (x ∈ Y)) : Cv (g' x - g x) 0 := by
  simpa using (h'.delta hx).sub (h.delta hx)

lemma shift (hx : Ev (x ∈ Y)) : Ev (jet s g' x - jet s g x = tangent (g' - g) x) := by
  evt [h.regular hx, h'.regular hx] with h h'
  exact input_sub _ h' h

lemma diff_sym (hd : (V Y).Low 2 d (g'-g)) (hx : Ev (x ∈ Y)) :
    H.g.Sym 0 (fun _ => jet s g' x - jet s g x) x (fun _ => 1) (H.val ^ d) := by
  have hb := (tangent_two hd hx).congr ((h.shift h' hx).mono fun he => he.symm)
  exact .const (by dominance only [hb])

end

variable [Shop]

lemma cv (hx : Ev (x ∈ Y)) : ∃ a, Cv (g x) a ∧ Temporal (unpack a) := by
  have hy := h.tube hx
  obtain ⟨a, ha⟩ := (StationBounds.g s x hy).val.exists_cv
  obtain ⟨_, temp, hc⟩ := (StationBounds.safe s x hy).exists_cv
  have hm := ha.post (f := unpack) (continuous_pi fun _ => continuous_pi fun _ =>
    continuous_apply _).continuousAt
  refine ⟨a, ?_, (tendsto_nhds_unique hm hc).symm ▸ temp⟩
  simpa using (h.delta hx).add ha

lemma point (hx : Ev (x ∈ Y)) :
    JetSym H.g 0 (fun _ => jet s g x) x (fun _ => 1) (H.val ^ (2*b)) := by
  obtain ⟨_, hc, _⟩ := h.cv hx
  refine ⟨by dominance only [h.slope], .const ?_, .const (hc.dom.of_ordinary), h.cv hx⟩
  have hj : (V Y).Low 0 (2*b) (jet s g) :=
    View.Low.input h.two ((station_data _ h.zone).low.grow (by price only [h.slope]))
  dominance only [hj.bd.of_val x hx]

lemma good (hx : Ev (x ∈ Y)) : Ev ((jet s g x).Good) :=
  (h.point hx).good

lemma linear (hu : (V Y).Low 2 c u) : (V Y).Bd (charge b + c) (P s g u) := by
  apply View.bd_of.mpr
  intro x hx
  obtain ⟨n, t, hn⟩ := Shop.costs.2
  have p : H.Bd (charge b) (df (jet s g x)) := by
    unfold charge
    exact Scale.of_dom_bd (t.single (h.point hx)).val (by dominance only [hn, h.slope])
  refine (p.clm_apply (tangent_two hu hx)).congr ?_
  evt [h.good hx] with h
  rw [p_rep h]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Inp ℝ → E}

section
variable (h' : Body s Y b g') (hd : (V Y).Low 2 d (g'-g))
include h' hd

lemma diff_cost (hf : Paid f) (hx : Ev (x ∈ Y)) :
    H.Bd (d + charge b) (f (jet s g' x) - f (jet s g x)) := by
  obtain ⟨n, t, hn⟩ := hf
  have p := (t.diff (h.point hx) (h'.point hx) (h.delta₂ h' hx) (h.diff_sym h' hd hx)).val
  unfold charge
  exact Scale.of_dom_bd p (by dominance only [h.slope, hn])

lemma diff : (V Y).Bd (d + charge b) (F s g' - F s g) := by
  apply View.bd_of.mpr
  intro x hx
  exact h.diff_cost (f := localF) h' hd Shop.costs.1 hx

lemma diff_linear (hu : (V Y).Low 2 c u) : (V Y).Bd (d + charge b + c) (P s g' u - P s g u) := by
  apply View.bd_of.mpr
  intro x hx
  refine ((h.diff_cost h' hd Shop.costs.2 hx).clm_apply (tangent_two hu hx)).congr ?_
  evt [h.good hx, h'.good hx] with h h'
  rw [Pi.sub_apply, p_rep h, p_rep h']
  rfl

lemma quad : (V Y).Bd (2*d + charge b) (F s g' - F s g - P s g (g'-g)) := by
  apply View.bd_of.mpr
  intro x hx
  obtain ⟨n, t, hn⟩ := Shop.costs.1
  have p := (t.quad (h.point hx) (h'.point hx) (h.delta₂ h' hx) (h.diff_sym h' hd hx)).val
  refine (Scale.of_dom_bd p (by unfold charge; dominance only [hn, h.slope])).congr ?_
  evt [h.good hx, h.shift h' hx] with h he
  rw [Pi.sub_apply, p_rep h, he]
  rfl

end

variable (hg : (V Y).Band 0 b 0 g)
include hg

lemma full_sym (hx : Ev (x ∈ Y)) :
    JetSym H.g ⊤ (jet s g) x (fun _ => H.val ^ b) (H.val ^ (2*b)) := by
  have hd := ((station_data s h.zone).widen h.slope).grow
    (show 0 ≤ 2*b by price only [h.slope])
  have hj : (V Y).Band 0 b (2*b) (jet s g) := View.Band.input
    (by simpa [max_eq_left h.slope] using hg.trade 2) hd
  refine ⟨(h.point hx).size, hj.set_sym h.slope x hx, ?_, h.cv hx⟩
  simpa using! hg.set_sym h.slope x hx

lemma cap_of (hf : Paid f) : (V Y).Cap b (fun x => f (jet s g x)) := by
  obtain ⟨n, t, hn⟩ := hf
  refine ⟨charge b, (View.band_zero_of h.slope).mpr fun _ hx =>
    (t.single (h.full_sym hg hx)).mono ?_⟩
  unfold charge
  dominance only [hn, h.slope]

lemma cap : (V Y).Cap b (F s g) :=
  h.cap_of hg Shop.costs.1

lemma linear_cap (hu : (V Y).Cap b u) : (V Y).Cap b (P s g u) := by
  have ht : (V Y).Cap b (tangent u) := by
    obtain ⟨_, hu⟩ := hu
    exact ⟨_, View.Band.input (hu.trade 2) (by rw [Frozen.data_zero]; exact .zero)⟩
  refine (ht.apply (h.cap_of hg Shop.costs.2)).germ fun x hx => ?_
  evt [(h.full_sym hg hx).good_nhds] with hj
  exact hj.mono fun _ hj => (p_rep hj).symm

end Body

end

section

/-! ## Zones and levels -/

abbrev Echo (T : ℋ ℝ) := Ev (∃ n : ℕ, n > 0 ∧ T = n * Δ)

abbrev tailZone [Cur] (D : Driver) (s : Side) (q : ℝ) :=
  zoneX s 0.5 (q * D.pad)

abbrev floorView (D : Driver) (s : Side) (q : ℝ) := V (tailZone D s q)

/-- Retreat budget between inlet levels. -/
structure Gap (a' a : ℋ ℝ) : Prop where
  range : Ev (1 ≤ a' ∧ a' < a ∧ a ≤ 30)
  size : H.Lo 0 (a - a')

namespace Gap

lemma right (h : Gap a' a) : Ev (a ∈ Icc 1 30) :=
  h.range.mono fun h => ⟨h.1.trans h.2.1.le, h.2.2⟩

lemma le (h : Gap a' a) : Ev (a' ≤ a) := h.range.mono fun h => h.2.1.le

lemma fixed {i j : ℝ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 30) : Gap i j :=
  ⟨Ev.all ⟨hi, hij, hj⟩, by dominance only [hij]⟩

lemma mid (h : Gap a' a) : ∃ m, Gap a' m ∧ Gap m a := by
  refine ⟨(a'+a)/2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · evt [h.range] with k; price only [k]
  · have e : Ev ((a'+a)/2 - a' = (a-a')/2) := by evt []; ring
    dominance only [h.size, e]
  · evt [h.range] with k; price only [k]
  · have e : Ev (a - (a'+a)/2 = (a-a')/2) := by evt []; ring
    dominance only [h.size, e]

end Gap

lemma zone_tail (g : D.Good) (h : q ≤ p) :
    Ev (tailZone D s q ⊆ tailZone D s p) := by
  evt [g.room.2.2] with k
  exact fun _ y => ⟨y.1, y.2.1, y.2.2.trans (mul_le_mul_of_nonneg_right h k.le)⟩

lemma pad_cv (g : D.Good) (p : ℝ) : Cv (p * D.pad) 0 := by
  simpa using (cv_const (a := p)).mul g.room.1

lemma zone_sub (g : D.Good) (h : q ≤ p) :
    (floorView D s q).Sub (floorView D s p) :=
  View.of_sub (zone_tail g h)

lemma zone_reg [Shop] (g : D.Good) (s : Side) (q : ℝ) :
    (floorView D s q).Reg 0 :=
  Shop.marks.zone s _ _ (Ev.all ⟨by norm_num, by norm_num⟩) (pad_cv g q)

lemma inField (g : D.Good) (room : p ≤ 10) (hx : Ev (x ∈ tailZone D s p)) :
    Ev (x ∈ D.field s) :=
  (zone_sub g room _ hx).1

lemma renew [Shop] (g : D.Good) (room : p ≤ 10) (hb : 0 ≤ b)
    (cap : (floorView D s 10).Cap b f)
    (bd : (floorView D s p).Bd d f) :
    (floorView D s p).Band 0 b d f :=
  ((zone_reg g s p).mono hb).renew_bd (cap.restrict (zone_sub g room)) bd

/-! ## Cutting away the inlet -/

omit [Epoch] in
lemma tail_tube {x : X 4} (hx : x ∈ tube 1) : ‖X.tail x‖ ≤ 1 :=
  (norm_le_len _).trans (tube_mem.mp hx)

lemma lo_min {c : ℝ} {x y : ℋ ℝ} (hx : H.Lo c x) (hy : H.Lo c y) :
    H.Lo c (min x y) := by
  intro b hb
  evt [hx b hb, hy b hb] with hx hy
  rcases min_choice x y with h | h <;> rw [h] <;> assumption

structure Buffer [Cur] (D : Driver) (s : Side) (T a a' p q : ℝ) (k : ScalF) : Prop where
  smooth : COn ⊤ k univ
  periodic : Periodic k T
  plate : ∀ x ∈ tailZone D s q, a ≤ startX s x → k x = 1
  support : tsupport k ⊆ zoneX s a' (p * D.pad)

lemma fog_buffer [Shop] (g : D.Good) (s : Side) (e : Echo T) (gap : Gap a' a) (hq : q < p) :
    ∃ k : ℋ ScalF, W.Band 0 0 0 k ∧ Ev (Buffer D s T a a' p q k) := by
  obtain ⟨C, hC, m⟩ := Shop.marks.point
  replace hC : 0 < C := zero_lt_one.trans_le hC
  let r : ℋ ℝ :=
    min 0.1 (min ((a-a') / (2*(C/rimDelta))) ((p-q)*D.pad / (2*C)))
  have hr : Ev (0 < r) := by
    evt [g.room.2.2, gap.range, m] with h k m
    unfold r
    price only [h, k, hq, hC, m.delta_pos]
  have lo : H.Lo (-0) r := by
    unfold r
    refine lo_min (by dominance only) (lo_min ?_ ?_)
    · dominance only [gap.size, Shop.marks.delta, m.mono (fun m => m.delta_pos), hC]
    · dominance only [g.room.2.1, hq, hC]
  refine ⟨fog (zoneX s a (q * D.pad)) r, fog_band hr lo _, ?_⟩
  have small : Ev (p * D.pad < 0.01) := (pad_cv g p).ev (gt_mem_nhds (by norm_num))
  evt [small, e, m, gap.range, hr] with small e m ha hr
  refine ⟨fun _ _ => fog_cAt hr _ _, ?_, fun x hx hx' => fog_of_mem hr ⟨hx.1, hx', hx.2.2⟩, ?_⟩
  · obtain ⟨n, _, he⟩ := e
    rw [he]
    apply fog_periodic hr
    intro x
    simp only [zoneX, mem_ofPred_eq, ((m.start s).nat_mul n).time x,
      ((m.post s).nat_mul n).time x, tube_mem, rad, X.tail_add, X.tail_cons, add_zero]
  · intro x hx
    obtain ⟨y, ⟨hy, hya, hyb⟩, d⟩ := near_of_mem_tsupport_fog hr hx
    have h : dist x y / 2 < r := by price only [d]
    unfold r at h
    simp only [lt_min_iff] at h
    obtain ⟨d0, di, dp⟩ := h
    have jump {i j L z : ℝ} (hl : 0 < L) (hx : dist i j ≤ L * dist x y)
        (hd : dist x y / 2 < z / (2*L)) : |i-j| < z := by
      rw [Real.dist_eq] at hx
      price only [hl, hx, hd]
    have s₀ : a' ≤ startX s x := by
      price only [jump (div_pos hC m.delta_pos) (m.start_dist s x y) di, hya]
    have s₁ : postX s x ≤ p * D.pad := by
      price only [jump hC (m.post_dist s x y) dp, hyb]
    have sx : ‖X.tail x‖ ≤ π := by
      have h : ‖X.tail x - X.tail y‖ ≤ dist x y := by
        simpa [dist_eq_norm] using X.norm_tail_le (x-y)
      have yx : ‖X.tail x‖ - ‖X.tail y‖ ≤ dist x y :=
        (norm_sub_norm_le ..).trans h
      price only [tail_tube hy, yx, d0, Real.two_le_pi]
    exact ⟨tube_mem.mpr ((m.fits s x sx (by price only [ha, s₀]) (s₁.trans small.le)).trans
      (by norm_num)), s₀, s₁⟩

abbrev Seam (f : TenF) := ∀ y, ‖X.tail y‖ ∈ Icc (π-0.1) (π+0.1) → f y = 0

lemma band_fold (hf : W.Band 0 b d f) (hs : Ev (Seam f)) :
    W.Band 0 b d (f ∘ foldX) := by
  apply View.Band.intro
  · intro x _ k hk
    evt [hs, hf.uc (foldX x) trivial k hk] with hs hx
    exact cat_comp_foldX hs hx
  · intro w x _
    apply (hf.jet w (foldX x) trivial).congr
    evt [hs]
    exact (pds_comp_foldX hs w x).symm

/-- Localize across a prefix of better accuracy as well as the end.
Composing with fold gives spatial periodicity too. -/
lemma trim [Shop] (g : D.Good) (e : Echo T) (gap : Gap a' a) (hq : q < p) (slope : 0 ≤ b)
    (hf : (floorView D s p).Band 0 b d f) (hp : Ev (Periodic f T))
    (clean : (V {x ∈ tailZone D s p | startX s x < a}).Bd c f) :
    ∃ u : ℋ TenF,
      Ev (PerX T u ∧ StartsX s a' u ∧ (COn ⊤ f univ → COn ⊤ u univ)) ∧
      W.Band 0 b d u ∧ (floorView D s q).Bd c (u-f) := by
  obtain ⟨k, hk, m⟩ := fog_buffer g s e gap hq
  let v : ℋ TenF := fun x => k x • f x
  have supp : Ev (tsupport v ⊆ zoneX s a' (p * D.pad)) := by
    evt [m]
    exact (tsupport_smul_subset_left k f).trans m.support
  have seam : Ev (Seam v) := by
    evt [supp]
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => by price only [hy.1, tail_tube (supp h).1, Real.two_le_pi]
  have bv : W.Band 0 b d v := by
    have h := hf.smul_left ((hk.widen slope).restrict View.of_sub_all)
    rw [zero_add] at h
    refine h.of_supported ?_
    evt [supp, gap.range] with supp ha
    refine supp.trans fun x hy => ⟨hy.1, le_trans ?_ hy.2.1, hy.2.2⟩
    price only [ha]
  refine ⟨v ∘ foldX, ?_, band_fold bv seam, View.bd_of.mpr fun x hx => ?_⟩
  · obtain ⟨_, _, mk⟩ := Shop.marks.point
    evt [m, seam, supp, hp, mk]
    refine ⟨perX_fold (fun x => by dsimp [v]; rw [m.periodic x, hp]), ?_, fun sm x _ =>
      cat_comp_foldX seam ((m.smooth _ trivial).smul (sm _ trivial))⟩
    intro x hx
    change v (foldX x) = 0
    exact image_eq_zero_of_notMem_tsupport fun hy =>
      hx.not_ge (((mk.start s).fold x) ▸ (supp hy).2.1)
  · have ex : Ev (foldX x = x) := by
      evt [hx]
      exact foldX_of_lt ((tail_tube hx.1).trans_lt (by price only [Real.two_le_pi]))
    by_cases he : Ev (startX s x < a)
    · have cf := clean.of_val x (by
        evt [hx, he, zone_tail g (s := s) hq.le] with hx he sub
        exact ⟨sub hx, he⟩)
      refine (((hk.bd.all_val x).smul cf).mono (by price only)).sub cf |>.congr ?_
      evt [ex]
      simp [v, ex]
    · refine (show H.Bd c (0 : ℋ (Ten ℝ)) by dominance only).congr ?_
      evt [ex, m, hx, Ev.not_iff.mpr he] with ex m hx he
      simp [v, ex, m.plate x hx (le_of_not_gt he)]

/-! ## Overlaps -/

variable [Shop]

lemma high_start : Ev (∀ x ∈ over, 30 ≤ startX .inner x) := by
  obtain ⟨C, _, mk⟩ := Shop.marks.point
  have small : Ev (rimDelta < 0.001) :=
    Shop.marks.delta_cv.ev (gt_mem_nhds (by norm_num))
  evt [small, mk]
  intro x hx
  rw [mk.start_annulus]
  have e := (mk.post_annulus x).symm.trans (mk.post_overlap x hx).1
  price only [small, mk.delta_pos, e, (over_mem.mp hx).1]

lemma entrance_inside :
    Ev (∀ x ∈ tube 1, gate .inner x < 26 → gate .outer x < 18) := by
  evt [high_start] with h
  intro x hx hy
  have : rad x < 0.5 := lt_of_not_ge fun hr =>
    hy.not_ge (le_trans (by norm_num) (h x (over_mem.mpr ⟨hr, tube_mem.mp hx⟩)))
  simp only [gate]
  price only [this]

lemma covers_outer (g : D.Good) (q : ℝ) :
    Ev (∀ x ∈ tube 1, startX .outer x ≤ 20 →
      x ∈ over ∧ cross .outer x ∈ tailZone D .inner q) := by
  obtain ⟨C, _, mk⟩ := Shop.marks.point
  have hq : Ev (-0.1 < q * D.pad) := (pad_cv g q).ev (lt_mem_nhds (by norm_num))
  evt [high_start, mk, hq] with h mk hq
  intro x hx hy
  have hx' : x ∈ over := over_mem.mpr ⟨le_of_not_gt (fun h => by
    price only [(mk.short x h.le).2, hy]), tube_mem.mp hx⟩
  have hc : cross .outer x ∈ over := cross_over hx'
  refine ⟨hx', over_subset hc, le_trans (by norm_num) (h _ hc), ?_⟩
  rw [(mk.post_overlap _ hc).1, rad_cross (over_rad hx')]
  price only [hy, mk.start_overlap x hx', hq]

lemma covers_inner (g : D.Good) (q : ℝ) :
    Ev (∀ x ∈ tube 1, 10 < gate .outer x →
      x ∈ over ∧ cross .inner x ∈ tailZone D .outer q) := by
  obtain ⟨C, _, mk⟩ := Shop.marks.point
  have hq : Ev (-0.1 < q * D.pad) := (pad_cv g q).ev (lt_mem_nhds (by norm_num))
  evt [mk, hq]
  intro x hx hy
  simp only [gate] at hy
  have hx' : x ∈ over := over_mem.mpr ⟨by price only [hy], tube_mem.mp hx⟩
  have hc : cross .inner x ∈ over := cross_over hx'
  refine ⟨hx', over_subset hc, ?_, ?_⟩
  · rw [mk.start_overlap _ hc, rad_cross (over_rad hx')]
    price only [hy]
  · rw [(mk.post_overlap _ hc).2]
    price only [(over_mem.mp hc).1, hq]

end

/-! ## Single-side sweep -/

section
open StableAttractors.Extensions

abbrev debt := -1000 * (lowX : ℝ)

abbrev hall (D : Driver) (s : Side) := floorView D s 10
abbrev raw (D : Driver) (w : Trial) (s : Side) [Cur] := F s (D.emit w s)

lemma plus (hf : (V Y).Bd c f) (hv : (V Y).Bd c v) :
    (V Y).Bd c (f+v) :=
  View.bd_of.mpr fun x hx => (hf.of_val x hx).add (hv.of_val x hx)

lemma minus (hf : (V Y).Bd c f) (hv : (V Y).Bd c v) :
    (V Y).Bd c (f-v) :=
  View.bd_of.mpr fun x hx => (hf.of_val x hx).sub (hv.of_val x hx)

lemma scaled_eq [Cur] : D.scaled w s = F s (w.g s) + D.extra w s :=
  (add_sub_cancel _ _).symm

lemma field_in (D : Driver) (s : Side) : Ev (D.field s ⊆ tube 1) :=
  Ev.all fun h => h.1

structure Ready (D : Driver) (T : ℋ ℝ) (w : Trial) : Prop where
  g : D.Good
  ok : D.Eligible T w

namespace Ready

variable (h : Ready D T w)
include h

lemma works : D.Works T w := h.g.works h.ok
lemma hi : w.slope ≤ σX := h.ok.budget.2
lemma lo : 0 ≤ w.slope :=
  (mul_nonneg (by norm_num) (Epoch.tiny_pos _).le).trans h.ok.budget.1

lemma host (s : Side) : (hall D s).Band 0 w.slope 0 (w.g s) := by
  have b := (h.g.band s).widen h.ok.budget.1
  exact (((h.ok.change s).grow (by norm_num)).add b).congr
    (Ev.all (sub_add_cancel _ _)) |>.restrict View.of_sub_all

lemma emit (s : Side) : (hall D s).Band 0 5 0 (D.emit w s) :=
  (h.works.band s).restrict View.of_sub_all

lemma factor (hx : Ev (x ∈ D.field s)) : H.Mag 0 (D.factor w s x) := by
  have k : H.Bd (-0.1) (D.emit w s x - w.g s x) := (h.works.close s).of_val x hx
  dominance only [k, h.works.ratio s x hx]

lemma rescale (hz : Ev (Y ⊆ D.field s)) :
    (V Y).Bd c (D.scaled w s) ↔ (V Y).Bd c (raw D w s) := by
  simp only [V, View.bd_of]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro hx
  have k := h.factor (show Ev (x ∈ D.field s) by evt [hx, hz]; exact hz hx)
  change H.Bd c (D.factor w s x • raw D w s x) ↔ _
  constructor <;> intro hc <;> dominance only [k, hc]

variable [Ladder]

lemma charge_small : charge w.slope ≤ 0.001 :=
  calc
    _ ≤ charge σX := by unfold charge; price only [h.hi]
    _ ≤ 0.001 := by unfold charge; price only

lemma host_delta (hd : -0.1 ≤ d) (k : W.Band 0 w.slope d (w.g s - D.origin s)) :
    (hall D s).Low 2 (d+0.001) (w.g s - station.g s) := by
  have b := (h.g.near s).weaken (View.of_sub (field_in D s)) (by decide : 2 ≤ 5)
    (by price only [hd] : -0.1 ≤ d+0.001)
  refine (((k 2).weaken View.of_sub_all le_rfl ?_).add b).congr
    (Ev.all (sub_add_sub_cancel ..))
  price only [h.hi]

lemma host_close (s : Side) :
    (hall D s).Low 2 (-0.039) (w.g s - station.g s) :=
  (h.host_delta (by norm_num) (h.ok.change s)).grow (by norm_num)

lemma host_body {b : ℝ} (hs : w.slope ≤ b) (s : Side) : Body s (D.field s) b (w.g s) :=
  Body.body (h.lo.trans hs) ((h.host s).widen hs) (field_in D s)
    ((h.host_close s).bd.mono (by norm_num))

lemma emit_body (s : Side) : Body s (D.field s) 5 (D.emit w s) :=
  Body.body (by norm_num) (h.emit s) (field_in D s)
    ((plus ((h.works.close s).mono (by norm_num)) (h.host_body le_rfl s).near).congr
      (Ev.all (sub_add_sub_cancel ..)))

variable [Shop]

lemma scaled_cap (s : Side) : (hall D s).Cap w.slope (D.scaled w s) :=
  (((h.host_body le_rfl s).cap (h.host s)).add (h.works.slow s).cap).congr
    (Ev.all scaled_eq.symm)

/-- Accuracy persists where retardedness applies. -/
lemma keep (h' : Ready D T w') (hz : Ev (Y ⊆ D.field s))
    (k : (V Y).Null (D.emit w' s - D.emit w s)) (hx : Ev (x ∈ Y))
    (base : H.Bd c (raw D w s x)) :
    H.Bd c (raw D w' s x) := by
  have r := ((h.emit_body s).restrict hz).diff ((h'.emit_body s).restrict hz)
    (k 2 (c - charge 5))
  rw [sub_add_cancel] at r
  exact ((r.of_val x hx).add base).congr (Ev.all (sub_add_cancel _ _))

/-- Scaled finite difference against the station linearization. -/
lemma update (h' : Ready D T w') (hd : d ≤ -0.07) (hs : w.slope ≤ w'.slope)
    (k : ∀ r : Side, W.Band 0 w'.slope (d+0.001) (w'.g r - w.g r)) (s : Side) :
    (hall D s).Bd (d-0.02) (D.scaled w' s - D.scaled w s -
      P s (station.g s) (w'.g s - w.g s)) := by
  have low : (hall D s).Low 2 (d+0.002) (w'.g s - w.g s) :=
    (k s 2).weaken View.of_sub_all le_rfl (by price only [h'.hi])
  have step := ((h.host_body hs s).quad (h'.host_body le_rfl s) low).mono
    (show _ ≤ d-0.02 by price only [hd, h'.charge_small])
  have diff := (station_body s (field_in D s) h'.lo).diff_linear
    (h.host_body hs s) (h.host_close s) low
  have response := (h.g.response h.ok h'.ok _ (by price only [hd]) hs k s).2
  refine (plus (plus step (diff.mono (by price only [h'.charge_small])))
    (response.mono (by price only))).congr ?_
  evt []
  rw [scaled_eq, scaled_eq]
  abel

end Ready

/-! ## Correction in one chart -/

lemma Gap.weaker (h : Gap a' a) :
    Ev (1 ≤ a' ∧ a' ≤ a ∧ a ≤ 30) :=
  h.range.mono fun k => ⟨k.1, k.2.1.le, k.2.2⟩

/-- Correct for an error f at cost d, already good enough before level a.
Solve for minus the trimmed error; the equation even holds for the untrimmed
error, up to cost `debt`, everywhere on the slightly smaller zone. -/
lemma correction [Shop] [Ladder] (g : D.Good)
    {b b' : ℝ} (hb : 0 ≤ b) (hi : b ≤ σX) (fee : b + slopeFee ≤ b')
    (e : Echo T) (gap : Gap a' a) (hq : q < p) (hd : d ≤ -0.07)
    (hf : (floorView D s p).Band 0 b d f) (hp : Ev (Periodic f T))
    (clean : (V {x ∈ tailZone D s p | startX s x < a}).Bd debt f) :
    ∃ v : ℋ TenF, Ev (Periodic v T ∧ StartsX s a' v) ∧
      W.Band 0 b' (d+0.001) v ∧
      (floorView D s q).Bd debt (P s (station.g s) v + f) := by
  obtain ⟨m, lo, hi'⟩ := gap.mid
  obtain ⟨u, hu, bu, small⟩ := trim g e hi' hq hb hf hp clean
  have start : Ev (PerX T (-u) ∧ StartsX s m (-u)) := by
    evt [hu]
    exact ⟨hu.1.neg, fun x hx => neg_eq_zero.mpr (hu.2.1 x hx)⟩
  obtain ⟨v, hv, bv, eqn⟩ := Shop.solver s m a' _ _ _ _ _ (by
    evt [lo.range] with h; price only [h]) lo.size (pad_cv g q) e hb
    (by price only [hi]) fee _ start bu.neg
  refine ⟨v, hv.mono (fun h => ⟨h.2.1.time, h.2.2⟩), bv, ?_⟩
  have r : (floorView D s q).Bd debt (P s (station.g s) v - -u) := by
    apply View.bd_of.mpr
    intro x hx
    by_cases hy : Ev (a' ≤ startX s x)
    · apply (eqn.bd.of_val x ?_).mono
      · unfold debt; price only [hd]
      · evt [hx, hy]
        exact ⟨hx.1, hy, hx.2.2⟩
    · obtain ⟨_, _, mk⟩ := Shop.marks.point
      refine (show H.Bd debt (0 : ℋ (Ten ℝ)) by dominance only).congr ?_
      evt [mk, Ev.not_iff.mpr hy, hv, start, lo.le] with mk hy hv start he
      have ha := lt_of_not_ge hy
      have germ : v =ᶠ[𝓝 x] 0 :=
        ((mk.start_reg s x trivial).continuousAt.eventually (gt_mem_nhds ha)).mono
          (fun y h => hv.2.2 y h)
      rw [Pi.sub_apply, p_zero germ, start.2 x (ha.trans_le he), sub_zero]
  refine (minus r small).congr ?_
  evt []
  abel

/-! ## The sweep invariant and cumulative budgets -/

/-- A run at accuracy d, keeping a cleaner through inlet level a
and reaching post-width factor p. The force is not assumed smooth on
the nose; like trial changes it is in a global band (passed separately).
Periodicity in this invariant only needs to be in time. -/
structure State (D : Driver) (T : ℋ ℝ) (s : Side) (f : ℋ TenF) (a : ℋ ℝ) (p d : ℝ)
    (w : Trial) : Prop extends Ready D T w where
  room : p ≤ 10
  floor : debt ≤ d
  rough : d ≤ -0.07
  start : Ev (Periodic f T ∧ StartsX s a f)
  error : (floorView D s p).Bd d (D.scaled w s - f)
  clean : (V {x ∈ tailZone D s p | startX s x < a}).Bd debt (raw D w s)

/-- Cumulative update. -/
structure Link (s : Side) (a : ℋ ℝ) (d : ℝ) (w w' : Trial) : Prop where
  slope : w.slope ≤ w'.slope
  late : Ev (Late s a (w'.g - w.g))
  change (r : Side) : W.Band 0 w'.slope (d+0.001) (w'.g r - w.g r)

section
variable [Cur] {z z' : ℝ} {u v w : Duo}

lemma late_weaken (hz : z' ≤ z) (h : Late s z u) : Late s z' u :=
  fun x hx hy => h x hx (hy.trans_le hz)

lemma late_step (h : Late s z (v-u)) (h' : Late s z (w-v)) : Late s z (w-u) := by
  rw [← sub_add_sub_cancel w v u]
  intro x hx hy
  exact (add_eq_zero_iff_eq_neg.mpr (by rw [h x hx hy, h' x hx hy, neg_zero]))

end

lemma Link.step {w'' : Trial} (h : Link s a d w w') (h' : Link s a' c w' w'')
    (le : Ev (a' ≤ a)) (lt : c ≤ d) : Link s a' d w w'' where
  slope := h.slope.trans h'.slope
  late := by
    evt [le, h.late, h'.late] with le l l'
    exact late_step (late_weaken le l) l'
  change r :=
    (((h'.change r).grow (by price only [lt])).add ((h.change r).widen h'.slope)).congr
      (Ev.all (sub_add_sub_cancel ..))

def improve (d : ℝ) := max debt (d-0.02)

namespace State

variable (h : State D T s f a p d w)
include h

lemma improved : improve d ≤ d := max_le h.floor (by price only)

lemma subset : Ev ({x ∈ tailZone D s p | startX s x < a} ⊆ D.field s) := by
  evt [zone_tail (s := s) h.g h.room] with sub
  exact fun _ hx => sub hx.1

lemma inlet :
    (V {x ∈ tailZone D s p | startX s x < a}).Bd debt (D.scaled w s - f) := by
  apply View.bd_of.mpr
  intro x hx
  refine (((h.rescale h.subset).mpr h.clean).of_val x hx).congr ?_
  evt [hx, h.start] with hx hs
  rw [Pi.sub_apply, hs.2 x hx.2, sub_zero]

variable [Ladder] [Shop]

lemma band {b : ℝ} (k : W.Cap b f) (hs : w.slope ≤ b) :
    (floorView D s p).Band 0 b d (D.scaled w s - f) := by
  have cap := ((h.scaled_cap s).mono hs).sub (k.restrict View.of_sub_all)
  exact renew h.g h.room (h.lo.trans hs) cap h.error

lemma progress {m : ℋ ℝ} (gap : Gap a' a) (early : Gap a' m) (hq : q < p)
    (h' : Ready D T w') (link : Link s m d w w')
    (step : (floorView D s q).Bd debt
      (P s (station.g s) (w'.g s - w.g s) + (D.scaled w s - f))) :
    State D T s f a' q (improve d) w' where
  toReady := h'
  room := hq.le.trans h.room
  floor := le_max_left ..
  rough := h.improved.trans h.rough
  start := by
    evt [h.start, gap.le] with k le
    exact ⟨k.1, fun x hx => k.2 x (hx.trans_le le)⟩
  error := by
    have diff := h.update h' h.rough link.slope link.change s
    refine (plus (diff.weaken (zone_sub h.g (hq.le.trans h.room)) (le_max_right ..))
      (step.mono (le_max_left ..))).congr ?_
    evt []
    abel
  clean := by
    have k := (h.g.retarded h.ok h'.ok s m a' early.weaker early.size link.late).2
    apply View.bd_of.mpr
    intro x hx
    have hy := inField h.g (hq.le.trans h.room)
      (show Ev (x ∈ tailZone D s q) from hx.mono fun h => h.1)
    refine h.keep h' (Ev.all fun x => x.1) k ?_ (h.clean.of_val _ ?_)
    · evt [hx, hy]; exact ⟨hy, hx.2.le⟩
    · evt [hx, gap.le, zone_tail (s := s) h.g hq.le] with hx le sub
      exact ⟨sub hx.1, hx.2.trans_le le⟩

end State

lemma per_F [Cur] {T : ℝ} {u : TenF} (ha : Periodic (stationX s).a T) (hu : Periodic u T) :
    Periodic (F s u) T := by
  intro x
  let y := x + X.cons T 0
  have pp : Function.Periodic u (X.cons T 0) := hu
  have pa : Function.Periodic (stationX s).a (X.cons T 0) := ha
  have dp : grad4 u y = grad4 u x := funext fun i => pp.pd i x
  have dd : hes4 u y = hes4 u x := funext fun i => funext fun j => (pp.pd j).pd i x
  have da : grad4 (stationX s).a y = grad4 (stationX s).a x := funext fun i => pa.pd i x
  unfold F Frozen.F
  rw [dp, dd, da, ha x, hu x]
  rfl

lemma State.periodic [Shop] (h : State D T s f a p d w) :
    Ev (Periodic (D.scaled w s - f) T) := by
  evt [h.start, h.ok.period, h.works.periodic s, Shop.periodic] with c t m ha
  have k : Periodic (stationX s).a T := by
    obtain ⟨n, _, e⟩ := t
    rw [e]
    exact (ha s).nat_mul n
  intro x
  rw [Pi.sub_apply, Pi.sub_apply, c.1 x]
  change D.factor w s _ • F s (D.emit w s) _ - _ = _
  rw [m.2 x, per_F k m.1.time x]
  rfl

lemma State.extend (h : State D T s f a p d w)
    {b : ℝ} (hs : w.slope ≤ b) (hi : b ≤ σX) {m : ℋ ℝ} {j : ℋ Duo}
    (k : Ev (Cocycle T j ∧ Late s m j ∧ Late .inner 1 j))
    (band : ∀ r : Side, W.Band 0 b (d+0.001) (j r)) :
    ∃ w', Ready D T w' ∧ Link s m d w w' ∧ w'.slope = b ∧
      Ev (w'.g - w.g = j) := by
  let z : Trial := ⟨b, w.g + j⟩
  have e : Ev (z.g - w.g = j) := by evt []; exact add_sub_cancel_left _ _
  have move (r : Side) : W.Band 0 b (d+0.001) (z.g r - w.g r) :=
    (band r).congr (by evt [e]; exact congrFun e.symm r)
  refine ⟨z, ⟨h.g, h.ok.period, ⟨h.ok.budget.1.trans hs, hi⟩, ?_, ?_, ?_⟩, ⟨hs, ?_, move⟩, rfl, e⟩
  · evt [h.ok.cocycle, k] with w k
    exact w.add k.1
  · evt [h.ok.late, k, e] with w k e
    apply late_step w
    rw [e]
    exact k.2.2
  · intro r
    exact (((move r).grow (by price only [h.rough])).add ((h.ok.change r).widen hs)).congr
      (Ev.all (sub_add_sub_cancel ..))
  · evt [k, e]
    rw [e]
    exact k.2.1

variable [Shop] [Ladder]

/-- Correct the entire slow residual at once (via `correction`).
Only the inlet may be masked on the smaller post-zone. After patching,
the correction equation transfers as-is by germ equality; `progress`
uses `update` to turn that equation into a lower error budget. -/
lemma State.step (h : State D T s f a p d w)
    {b b' : ℝ} (cap : W.Cap b f) (hs : w.slope ≤ b)
    (fee : b + slopeFee ≤ b') (hi : b' ≤ σX) (gap : Gap a' a) (hq : q < p) :
    ∃ w', State D T s f a' q (improve d) w' ∧ Link s a' d w w' ∧ w'.slope = b' := by
  obtain ⟨m, early, late⟩ := gap.mid
  have h₀ : 0 ≤ b := h.lo.trans hs
  have le : b ≤ b' := by price only [fee]
  obtain ⟨v, v0, v1, v2⟩ := correction h.g h₀ (le.trans hi) fee h.ok.period late hq
    h.rough (h.band cap hs) h.periodic h.inlet
  obtain ⟨j, j0, j1⟩ := Shop.patch s T m _ v b' _ early.right (pad_cv h.g q) v0 v1
  obtain ⟨w', h', link, sl, e⟩ := h.extend (m := m) (hs.trans le) hi
    (j0.mono fun k => ⟨k.1, k.2.1, k.2.2.1⟩) j1
  have weakened : Link s a' d w w' := by
    refine ⟨link.slope, ?_, link.change⟩
    evt [early.le, link.late] with le k
    exact late_weaken le k
  refine ⟨w', h.progress gap early hq h' link (View.bd_of.mpr fun x hx => ?_), weakened, sl⟩
  apply (v2.of_val x hx).congr
  evt [j0, hx, e]
  have ej : w'.g s - w.g s = j s := congrFun e s
  rw [Pi.add_apply, Pi.add_apply, ej, p_congr (j0.2.2.2 x hx)]

lemma march (n : ℕ) (h : State D T s f a p d w)
    {b b' : ℝ} (cap : W.Cap b f) (hs : w.slope ≤ b)
    (fee : b + (n+1 : ℝ)*slopeFee ≤ b') (hi : b' ≤ σX)
    (gap : Gap a' a) (hq : q < p) :
    ∃ w', State D T s f a' q (max debt (d-(n+1 : ℝ)*0.02)) w' ∧
      Link s a' d w w' ∧ w'.slope = b' := by
  induction n generalizing w a p d b with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul] at fee ⊢
    exact h.step cap hs fee hi gap hq
  | succ n ih =>
    obtain ⟨m, lo, up⟩ := gap.mid
    obtain ⟨r, lo', up'⟩ := exists_between hq
    have total : b+slopeFee + (n+1 : ℝ)*slopeFee ≤ b' := by
      rw [Nat.cast_succ] at fee
      linarith only [fee]
    obtain ⟨w₁, h₁, k₁, s₁⟩ := h.step cap hs le_rfl (by price only [total, hi]) up up'
    obtain ⟨w₂, h₂, k₂, s₂⟩ := ih h₁ (cap.mono (by price only)) s₁.le total lo lo'
    have done : max debt (improve d - (n+1 : ℝ)*0.02) =
        max debt (d - ((n+1 : ℕ)+1 : ℝ)*0.02) := by
      rw [Nat.cast_succ]
      unfold improve
      price only
    rw [done] at h₂
    exact ⟨_, h₂, k₁.step k₂ lo.le h.improved, s₂⟩

/-- The single-side sweep. The cumulative loss of slope is tiny:
the host cap was chosen after all accuracy targets and the per-step
loss even later than that cap. -/
lemma State.sweep (h : State D T s f a p d w)
    {b b' : ℝ} (cap : W.Cap b f) (hs : w.slope ≤ b)
    (fee : b + hostX/10 ≤ b') (hi : b' ≤ σX) (gap : Gap a' a) (hq : q < p) :
    ∃ w', State D T s f a' q debt w' ∧ Link s a' d w w' ∧ w'.slope = b' := by
  have m := march (Epoch.num 26100000) h cap hs (by price only [fee]) hi gap hq
  rwa [max_eq_left (by unfold debt; price only [h.rough])] at m

end

section

/-! ## Nonlinear correction -/

lemma echo_delta : Echo Δ := Ev.all ⟨1, by decide, by simp⟩

lemma initial_ready [Ladder] (g : D.Good) : Ready D Δ D.initial := by
  refine ⟨g, echo_delta, ⟨le_rfl, ?_⟩, g.anchor, ?_, ?_⟩
  · show 0.1*hostX ≤ σX
    price only
  · evt []
    intro x _ _
    exact sub_self _
  · intro s
    simp only [Driver.initial, sub_self]
    exact .zero

lemma State.solved (h : State D T s 0 a p debt w) :
    (floorView D s p).Bd debt (raw D w s) :=
  (h.rescale (zone_tail h.g h.room)).mp
    (h.error.congr (Ev.all (sub_zero _)))

variable [Shop] [Ladder]

lemma transfer (h : State D T s.other 0 a p debt w)
    (hx : Ev (x ∈ D.field s))
    (hc : Ev (x ∈ over ∧ cross s x ∈ tailZone D s.other p)) :
    H.Bd debt (raw D w s x) := by
  have hy := hc.mono fun h => h.2
  exact Shop.transfer (D.emit w) s x debt h.works.band (h.works.overlap s)
    (hc.mono fun h => h.1) ((h.emit_body s).near.of_val _ hx)
    ((h.emit_body _).near.of_val _ (inField h.g h.room hy)) (h.solved.of_val _ hy)

/-- To boot a chart, suffice a small change from the origin
and good inlet accuracy. -/
lemma boot (h : Ready D T w) (rough : d ≤ -0.07) (low : -0.09 ≤ d)
    (k : W.Band 0 w.slope (d - 0.005) (w.g s - D.origin s))
    (clean : (V {x ∈ D.field s | startX s x < a}).Bd debt (raw D w s)) :
    State D T s 0 a 10 d w := by
  refine ⟨h, le_rfl, by unfold debt; price only [low], rough,
    Ev.all ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_, clean⟩
  have base := station_body s (field_in D s) h.lo
  have diff := base.diff (h.host_body le_rfl s)
    (h.host_delta (by price only [low]) k)
  have step := plus (diff.mono (show _ ≤ d by price only [h.charge_small]))
    ((h.works.slow s).bd.mono (by price only [low]))
  apply View.bd_of.mpr
  intro x hy
  apply (step.of_val x hy).congr
  evt [hy, Shop.zero _ (pad_cv h.g 10)] with hy hz
  have zero : F s (station.g s) x = 0 :=
    hz s x ⟨hy.1, le_trans (by norm_num) hy.2.1, hy.2.2⟩
  rw [scaled_eq, sub_zero, Pi.add_apply, Pi.sub_apply, zero, sub_zero]
  rfl

lemma launch (g : D.Good) : State D Δ .inner 0 30 10 (-0.09) D.initial := by
  refine boot (initial_ready g) (by norm_num) le_rfl ?_ ?_
  · simp only [Driver.initial, sub_self]
    exact .zero
  · exact g.collar.weaken
      (View.of_sub (Ev.all fun x => ⟨x.1, x.2.le⟩))
      (by unfold debt; price only)

/-- The inner sweep qualifies us to start on the outer chart.
Its inlet crosses to the solved zone; the solved inner width 8 already
suffices to start on the *full* outer width 10. -/
lemma relay (h : State D Δ .inner 0 26 8 debt w)
    (k : Link .inner 26 (-0.09) D.initial w) :
    State D Δ .outer 0 20 10 (-0.08) w := by
  refine boot h.toReady (by norm_num) (by norm_num)
    ((k.change _).grow (by norm_num)) ?_
  apply View.bd_of.mpr
  intro x hx
  apply transfer (s := .outer) h (hx.mono fun h => h.1)
  evt [hx, covers_outer h.g 8] with hx e
  exact e x hx.1.1 hx.2.le

/-- Result after both sweeps. In particular we have solved to cost
`debt` in both charts. -/
structure Clear (D : Driver) (w : Trial) : Prop extends Ready D Δ w where
  slope : w.slope = hostX
  collar : Ev (Late .inner 26 (w.g - D.origin))
  solved (s : Side) : (floorView D s 8).Bd debt (raw D w s)

lemma nonlinear (g : D.Good) : ∃ w, Clear D w := by
  obtain ⟨w, h, j, s₁⟩ := (launch g).sweep (b := 0.1 * hostX) (b' := hostX/2) (a' := 26)
    .zero le_rfl (by price only) (by price only) (by apply Gap.fixed <;> norm_num)
    (show (8 : ℝ) < 10 by norm_num)
  obtain ⟨w', h', j', s₂⟩ := (relay h j).sweep (b' := hostX) (a' := 18) .zero s₁.le
    (by price only) (by price only) (by apply Gap.fixed <;> norm_num)
    (show (8 : ℝ) < 10 by norm_num)
  refine ⟨w', h'.toReady, s₂, ?_, fun s => ?_⟩
  · evt [entrance_inside, j.late, j'.late] with k l l'
    apply late_step l
    exact fun x hx hy => l' x hx (k x hx hy)
  cases s with
  | outer => exact h'.solved
  | inner =>
    apply View.bd_of.mpr
    intro x hx
    have hy := inField g h.room hx
    by_cases low : Ev (gate .outer x ≤ 10)
    · -- The annular solution remains undisturbed up to this outer gate
      -- (by retardation).
      have gap : Gap 10 18 := by apply Gap.fixed <;> norm_num
      have k := (g.retarded h.ok h'.ok .outer 18 10 gap.weaker gap.size j'.late).1
      exact h.keep h'.toReady (Ev.all fun x => x.1) k (hy.and low) (h.solved.of_val x hx)
    -- Further points are covered by the exterior solution itself.
    apply transfer (s := .inner) h' hy
    evt [hx, Ev.not_iff.mpr low, covers_inner g 8] with hx gt k
    exact k x hx.1 (lt_of_not_ge gt)

lemma Clear.solves (h : Clear D w) (s : Side) :
    (V (zoneX s 0.8 D.pad)).Low lowX (-↑lowX) (raw D w s) := by
  have cap := (h.emit_body s).cap (h.emit s)
  have k := renew h.g (by norm_num) (by norm_num) cap (h.solved s)
  refine (k lowX).weaken (View.of_sub ?_) le_rfl (by simp only [debt, Nat.sub_zero]; price only)
  evt [h.g.room.2.2] with hp
  exact fun _ hx => ⟨hx.1, (by norm_num : (0.5 : ℝ) ≤ 0.8).trans hx.2.1, by price only [hp, hx.2.2]⟩

end

/-! ## Linearizing by finite differences

To solve with right hand side f, normalize it first to a very small cost
`kick`. Correct for that force. The response estimate ensures that its
nonzero set remains clear to high accuracy; thus the factor used for slow
residuals can be removed with high accuracy. Taylor expansion now gives
the linear equation to high accuracy as well.
-/

abbrev kick := -100 * (vacX : ℝ)

def ClearOn (D : Driver) (w : Trial) (s : Side) (f : ℋ TenF) :=
  ∀ x : ℋ (X 4), Ev (x ∈ D.field s) → Ev (f x ≠ 0) →
    H.Negl (D.emit w s x - w.g s x)

abbrev changeEmit [Cur] (D : Driver) (w w' : Trial) (s : Side) :=
  D.emit w' s - D.emit w s

lemma period_ready (h : Clear D w) (e : Echo T) : Ready D T w := by
  refine ⟨h.g, e, h.ok.budget, ?_, h.ok.late, h.ok.change⟩
  evt [h.ok.cocycle, e] with hc e
  obtain ⟨n, _, eq⟩ := e
  rw [eq]
  exact hc.nat_mul n

/-- Output of the forced sweep. The input level for lateness gets
slightly reduced to a final level a, still comfortably above 3. -/
structure Forced (D : Driver) (w : Trial) (s : Side) (T : ℋ ℝ) (f : ℋ TenF)
    (a : ℋ ℝ) (w' : Trial) : Prop where
  base : Clear D w
  band : W.Band 0 (σX/10) kick f
  clear : ClearOn D w s f
  gap : Gap 3 a
  done : State D T s f a 7 debt w'
  link : Link s a kick w w'

variable [Shop] [Ladder]

lemma force (h : Clear D w) (e : Echo T) (gap : Gap 3 a)
    (band : W.Band 0 (σX/10) kick f)
    (start : Ev (Periodic f T ∧ StartsX s a f))
    (clear : ClearOn D w s f) :
    ∃ m w', Forced D w s T f m w' := by
  have low : debt ≤ kick := by unfold kick debt; price only
  have init : State D T s f a 8 kick w :=
    { toReady := period_ready h e
      room := by norm_num
      floor := low
      rough := by unfold kick; price only
      start := start
      error := minus ((h.rescale (zone_tail h.g (by norm_num))).mpr ((h.solved s).mono low))
        (band.bd.restrict View.of_sub_all)
      clean := (h.solved s).restrict (View.of_sub (Ev.all fun x => x.1)) }
  obtain ⟨m, g₁, g₂⟩ := gap.mid
  obtain ⟨w', done, link, _⟩ := init.sweep (b' := σX) band.cap
    (by rw [h.slope]; price only) (by price only) le_rfl g₂ (by norm_num : (7 : ℝ) < 8)
  exact ⟨_, _, h, band, clear, g₁, done, link⟩

namespace Forced
variable (k : Forced D w s T f a w')
include k

omit [Shop] [Ladder] in
lemma ready : Ready D T w := period_ready k.base k.done.ok.period

lemma change_band : (hall D s).Band 0 5 (kick+7) (changeEmit D w w' s) := by
  apply renew k.base.g le_rfl (by norm_num)
  · exact ((k.done.emit s).sub (k.base.emit s)).cap
  · exact (k.base.g.response k.ready.ok k.done.ok _ (by unfold kick; price only)
      k.link.slope k.link.change s).1.mono (by price only)

lemma unscaled : (floorView D s 7).Bd (-180 * vacX) (raw D w' s - f) := by
  apply View.bd_of.mpr
  intro x hx
  have hx' := inField k.base.g k.done.room hx
  have err : H.Bd debt (D.factor w' s x • raw D w' s x - f x) := k.done.error.of_val x hx
  change H.Bd _ (raw D w' s x - f x)
  -- It suffices to pay for changing the force by the ratio.
  suffices r : H.Bd (-180 * vacX) ((D.factor w' s x - 1) • f x) by
    have h : H.Bd (-180 * vacX) (D.factor w' s x • (raw D w' s x - f x)) := by
      refine ((err.mono (by unfold debt; price only)).sub r).congr ?_
      evt []
      rw [sub_smul, one_smul, smul_sub]
      abel
    dominance only [h, k.done.factor hx']
  by_cases z : Ev (f x = 0)
  · dominance only [z]
  have h₁ : H.Bd (kick+7) (D.emit w' s x - D.emit w s x) :=
    k.change_band.bd.of_val x hx'
  have h₂ : H.Bd (kick+0.001) (w'.g s x - w.g s x) := (k.link.change s).bd.all_val x
  have h₃ := k.clear x hx' (Ev.not_iff.mpr z)
  have h₄ : H.Bd (kick+7) (D.emit w' s x - w'.g s x) := by
    refine ((h₁.add (h₃ _)).sub (h₂.mono (by price only))).congr ?_
    evt []
    abel
  have low : 2*kick+7 ≤ -180 * vacX := by unfold kick; price only
  dominance only [h₄, k.done.works.ratio s x hx', k.band.bd.all_val x, low]

lemma lin :
    (floorView D s 7).Bd (-170 * vacX)
      (P s (D.emit w s) (changeEmit D w w' s) - f) := by
  have quad := (k.base.emit_body s).quad (k.done.emit_body s) (k.change_band 2)
  have q := quad.weaken (zone_sub k.base.g (by norm_num : (7 : ℝ) ≤ 10))
    (show _ ≤ -170 * (vacX : ℝ) by unfold charge kick; price only)
  refine (minus (minus (k.unscaled.mono (by price only))
    ((k.base.solved s).weaken (zone_sub k.base.g (by norm_num)) (by unfold debt; price only)))
    q).congr ?_
  evt []
  unfold raw changeEmit
  abel

/-- Globalize the finite difference across the inlet gap:
the change here is negligible by prefix retardation. We again
use `trim`, this time on an actual smooth field. Value bounds on the
cost of trimming renew to jet bounds even through the inlet,
so that the linear equation survives. -/
lemma solution : ∃ u : ℋ TenF,
    Ev (COn ⊤ u univ ∧ PerX T u ∧ StartsX s 3 u) ∧
    W.Band 0 5 (kick+7) u ∧
    (floorView D s 7).Bd (-160 * vacX) (P s (D.emit w s) u - f) := by
  let v : ℋ TenF := changeEmit D w w' s
  obtain ⟨m, early, late⟩ := k.gap.mid
  have ret := (k.base.g.retarded k.ready.ok k.done.ok s a m
    late.weaker late.size k.link.late).2
  have hp : Ev (Periodic v T) := by
    evt [k.ready.works.periodic s, k.done.works.periodic s] with x y
    exact (y.1.sub x.1).time
  have pre : (V {x ∈ D.field s | startX s x < m}).Bd debt v :=
    (ret.bd debt).restrict (View.of_sub (Ev.all fun x => ⟨x.1, x.2.le⟩))
  obtain ⟨u, hu, b, gap⟩ := trim k.base.g k.done.ok.period early
    (by norm_num : (7 : ℝ) < 10) (by norm_num) k.change_band hp pre
  have sm : Ev (COn ⊤ v univ) := by
    evt [k.done.works.smooth s, k.ready.works.smooth s] with y x
    exact fun z hz => (y z hz).sub (x z hz)
  have us : Ev (COn ⊤ u univ ∧ PerX T u ∧ StartsX s 3 u) := by
    evt [hu, sm]
    exact ⟨hu.2.2 sm, hu.1, hu.2.1⟩
  have body := (k.base.emit_body s).restrict (zone_tail k.base.g (by norm_num : (7 : ℝ) ≤ 10))
  have cap : (hall D s).Cap 5 (u-v) :=
    ((b.restrict View.of_sub_all).sub k.change_band).cap
  have band := renew k.base.g (by norm_num) (by norm_num) cap gap
  refine ⟨u, us, b, View.bd_of.mpr fun x hx => ?_⟩
  have r := (body.linear (band 2)).of_val x hx
  have lin : H.Bd (-170 * vacX) (P s (D.emit w s) v x - f x) := k.lin.of_val x hx
  refine ((r.mono (by unfold charge debt; price only)).add (lin.mono (by price only))).congr ?_
  evt [us, sm]
  rw [p_sub ((us.1 x trivial).lower le_top) ((sm x trivial).lower le_top),
    Pi.sub_apply]
  abel

end Forced

/-- Upgrade residual accuracy after rescaling back. -/
lemma full_accuracy (h : Clear D w) {u : ℋ TenF} {c : ℝ}
    (band : W.Band 0 (σX/10) c f)
    (cap : W.Cap 5 u)
    (lin : (floorView D s 7).Bd (c-50*vacX) (P s (D.emit w s) u - f)) :
    (V (zoneX s 2 widthX)).Low vacX (c-vacX) (P s (D.emit w s) u - f) := by
  have full := (h.emit_body s).linear_cap (h.emit s) (cap.restrict View.of_sub_all)
  have cp := full.sub ((band.cap.mono (by price only)).restrict View.of_sub_all)
  have step := renew h.g (by norm_num) (by norm_num) cp lin
  refine (step vacX).weaken (View.of_sub ?_) le_rfl (by simp only [Nat.sub_zero]; price only)
  have small : Ev (widthX ≤ 7 * D.pad) := by
    unfold widthX
    dominance only [h.g.room.2.1, h.g.room.2.2, show 0 < υX by price only]
  evt [small]
  exact fun _ x => ⟨x.1, (by norm_num : (0.5 : ℝ) ≤ 2).trans x.2.1, x.2.2.trans small⟩

lemma winner (h : Clear D w) : D.Winner w := by
  refine ⟨h.ok, h.slope, h.collar, h.solves, ?_⟩
  intro s T period a ha lo f c band start clear
  have e : Echo T := by
    evt [period]
    obtain ⟨n, hn, ht, _⟩ := period
    refine ⟨n, ?_, hn⟩
    exact Nat.pos_of_ne_zero fun hz => by price only [hn, ht, hz]
  obtain ⟨b, gap, le⟩ : ∃ b : ℋ ℝ, Gap 3 b ∧ Ev (b ≤ a) := by
    by_cases l : Ev (a ≤ 30)
    · exact ⟨a, ⟨by evt [ha, l]; exact ⟨by norm_num, ha, l⟩, lo⟩, Ev.all le_rfl⟩
    · exact ⟨30, by apply Gap.fixed <;> norm_num,
        by evt [Ev.not_iff.mpr l] with hl; price only [hl]⟩
  -- Normalize the input cost to `kick`.
  let r : ℋ ℝ := H.val ^ (kick-c)
  let p : ℋ TenF := r • f
  have start' : Ev (Periodic p T ∧ StartsX s b p) := by
    evt [start, le]
    refine ⟨(start.1.const_smul r).time, fun x hx => ?_⟩
    simp [p, start.2 x (hx.trans_le le)]
  have clear' : ClearOn D w s p := by
    intro x hx k
    refine clear x hx ?_
    evt [k]
    exact fun he => k (by simp [p, he])
  have plus : H.Bd (kick-c) r := by unfold r; dominance only
  have inv : H.Bd (c-kick) r⁻¹ := by unfold r; dominance only
  obtain ⟨_, _, k⟩ := force h e gap ((band.const_smul plus).grow (by price only)) start' clear'
  obtain ⟨u, hu, bu, lin⟩ := k.solution
  -- Rescale the linear solution back; `full_accuracy` upgrades
  -- the value error to a jet error.
  have scaled : W.Band 0 5 (c+10) (r⁻¹ • u) := (bu.const_smul inv).grow (by price only)
  refine ⟨_, ?_, scaled, full_accuracy h band scaled.cap (View.bd_of.mpr ?_)⟩
  · evt [hu]
    refine ⟨fun x hx => (hu.1 x hx).const_smul r⁻¹, hu.2.1.const_smul _, fun x hx => ?_⟩
    simp [hu.2.2 x hx]
  intro x hx
  have r0 : Ev (r ≠ 0) := by unfold r; dominance only
  have small : H.Bd (-160 * vacX) (P s (D.emit w s) u x - r • f x) := lin.of_val x hx
  refine ((inv.smul small).mono (by unfold kick; price only)).congr ?_
  evt [r0]
  rw [smul_sub, inv_smul_smul₀ r0, Pi.sub_apply, p_smul]

end Run

-- end internal

public section
open scoped Tactic.Generic

/-- Double sweep to correct a trial host; also obtain a low-frequency
linear solver by finite differences. -/
theorem obtain_winner : Usually (∀ D : Driver, D.Good → ∃ w, D.Winner w) := /-impl-/ by
  generic e =>
    have : Run.Shop := demand% Run.Shop.usually
    have : Ladder := demand% ladder
    exact fun _ g => (Run.nonlinear g).imp fun _ h => Run.winner h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
