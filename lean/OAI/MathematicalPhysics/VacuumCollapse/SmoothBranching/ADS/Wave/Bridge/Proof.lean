module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Bridge.Coarse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Bridge: full truncation, torque and screening

Reflecting proof, ADS station mechanics and synthesis.
The coarse comparison had enough accuracy except in the stress row.
We pass to the fine (dipole-corrected) truncation here and check
that the *squared* tilt weights persist at the cumulative level.
Combined with the flux law this gives high accuracy against model stress.

Then the same price machinery works for screening variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Bridge

set_option autoImplicit false

noncomputable section

section
open ZoomCalc

/-! ## Cumulative sums through sectors -/

variable [Request] [Design] [Block] [Loom] [Script] {i j k : Site}

def Edge (i : Site) : Prop :=
  i ≠ 0 ∧ ((i : K) = Script.lo i ∨ (i : K) = Script.hi i)

/-- Index each ordinary site by the right end of its sector. -/
def mark (i : Site) : Site :=
  Site.pick (Script.hi i)

variable [ScriptOK]

abbrev Band (i j : Site) : Prop :=
  Script.lo i ≤ j ∧ (j : K) ≤ Script.hi i

theorem band_self (h : i ≠ 0) : Band i i :=
  let s := ScriptOK.sector i h; ⟨s.2.1, s.2.2.1⟩

theorem Band.ne (g : Band i j) (h : i ≠ 0) : j ≠ 0 :=
  (Site.coe_lt_coe.mp ((ScriptOK.sector i h).1.trans_le g.1)).ne'

theorem Band.fix (g : Band i j) (h : i ≠ 0) :
    Script.lo j = Script.lo i ∧ Script.hi j = Script.hi i ∧ Script.scale j = Script.scale i :=
  let s := ScriptOK.sector_fixed i j h g.1 g.2
  ⟨s.1, s.2.1, s.2.2.1⟩

theorem lifts_mark : Lifts mark :=
  Site.liftsOn_pick.comp ScriptOK.lifts_hi (fun i _ => ScriptOK.hi_int i)

theorem mark_val (h : i ≠ 0) : (mark i : K) = Script.hi i :=
  let s := ScriptOK.sector i h
  Site.pick_coe_ok (ScriptOK.hi_int i) (i.nonneg.trans s.2.2.1) s.2.2.2

theorem band_mark (h : i ≠ 0) : Band i (mark i) := by
  have b := band_self h
  rw [Band, mark_val h]
  exact ⟨b.1.trans b.2, le_rfl⟩

theorem band_iff (h : i ≠ 0) : Band i j ↔ j ≠ 0 ∧ mark i = mark j := by
  refine ⟨fun b => ⟨b.ne h, congrArg Site.pick (b.fix h).2.1.symm⟩, ?_⟩
  rintro ⟨d,e⟩
  have a := (band_mark h).fix h
  have b := (band_mark d).fix d
  rw [Band, ← a.1, ← a.2.1, e, b.1, b.2.1]
  exact band_self d

/-- Across an edge the cutoff agrees whether indexed by markers or
sites (away from the edge site itself). -/
theorem Edge.through (h : Edge i) (d : j ≠ 0) (g : j ≠ i) :
    mark j ≤ i ↔ j ≤ i := by
  rw [← Site.coe_le_coe, mark_val d, ← Site.coe_le_coe]
  have b := band_self d
  refine ⟨fun a => b.2.trans a, fun a => le_of_not_gt fun v => ?_⟩
  have f := Band.fix (i := j) (j := i) ⟨b.1.trans a, v.le⟩ d
  rcases h.2 with e | e
  · exact g ((Site.coe_le_coe.mp a).antisymm (Site.coe_le_coe.mp (by rw [e, f.1]; exact b.1)))
  · exact v.ne (e.trans f.2.1)

/-- Sectorwise zeros give cumulative zeros at edges, by summing
over markers. -/
theorem Edge.cumulative [SiteTheory] [GenericTheory] (h : Edge i)
    {f : Site → K} (hf : Lifts f) (hz : f i = 0)
    (hs : ∀ a, a ≠ 0 → (∫ᶻ j, (if Band a j then f j else 0) ∂siteZ) = 0) :
    cum f i = 0 := by
  let g (j k) := if (j ≠ 0 ∧ k = mark j) ∧ k ≤ i then f j else 0
  have e (j) : (if j ≠ 0 ∧ j ≤ i then f j else 0) = integralZ siteZ (g j) := by
    rw [siteZ_single (mark j) (fun _ hk => ite_eq_right (fun v => hk v.1.2))]
    by_cases d : j = 0
    · simp [d]
    by_cases n : j = i
    · simp [n, hz]
    simp [d, h.through d n]
  rw [cum, integralZ_congr' (fun j _ => e j), integralZ_swap_finite]
  · refine Eq.trans (integralZ_congr' fun k _ => ?_) (integralZ_zero _)
    by_cases p : ∃ j, (j ≠ 0 ∧ k = mark j) ∧ k ≤ i
    · obtain ⟨a,⟨d,rfl⟩,v⟩ := p
      exact Eq.trans (integralZ_congr' fun j _ => by simp [band_iff d, v]) (hs a d)
    exact Eq.trans (integralZ_congr' fun j _ => ite_eq_right (fun ha => p ⟨j,ha⟩)) (integralZ_zero _)
  · exact .if_then_else (.and (.and (.site_ne (.fst .id) (.const _))
        (.site_eq (.snd .id) ((LiftsOn.fst .id).post lifts_mark))) (.site_le (.snd .id) (.const _)))
      ((LiftsOn.fst .id).post hf) (.const _)

theorem scale_pos (h : i ≠ 0) : 0 < Script.scale i :=
  (mon_pos _).trans_le (ScriptOK.scale_large i h)

theorem Edge.zero (h : Edge i) : Script.t i = 0 := by
  have u : Script.inset i ≤ 0 := by
    unfold Script.inset Script.run
    rcases h.2 with e|e <;> simp [e]
  exact K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
    ((div_nonpos_of_nonpos_of_nonneg u (scale_pos h.1).le).trans zero_le_one))

theorem descent (h : i ≠ 0) (b : Band i j)
    (d : min ((j : K) - Script.lo i) (Script.hi i - j) ≤ Script.inset i) :
    Script.t j ≤ Script.t i := by
  have a : Script.inset j ≤ Script.inset i := by
    unfold Script.inset Script.run; rw [(b.fix h).1, (b.fix h).2.1]; exact d
  unfold Script.t
  rw [(b.fix h).2.2]
  exact K.smoothTransition.monotone
    (sub_le_sub_right (div_le_div_of_nonneg_right a (scale_pos h).le) _)

theorem side_left (h : i ≠ 0) (d : Script.inset i = Script.run i) :
    ∃ k, Edge k ∧ k ≤ i ∧ ∀ j, k ≤ j → j ≤ i → Script.t j ≤ Script.t i := by
  have s := ScriptOK.sector i h
  let k : Site := ⟨_, ScriptOK.lo_int i, s.1.le, s.2.1.trans i.le_N⟩
  have a := band_self h
  have b : Band i k := ⟨le_rfl, a.1.trans a.2⟩
  refine ⟨k, ⟨b.ne h, .inl (b.fix h).1.symm⟩, a.1, fun j l r => ?_⟩
  have r' := Site.coe_le_coe.mpr r
  exact descent h ⟨l, r'.trans a.2⟩ (d.symm ▸ min_le_of_left_le (sub_le_sub_right r' _))

theorem side_right (h : i ≠ 0) (d : Script.inset i = Script.hi i - i) :
    ∃ k, Edge k ∧ i ≤ k ∧ ∀ j, i ≤ j → j ≤ k → Script.t j ≤ Script.t i := by
  have s := ScriptOK.sector i h
  have a := band_self h
  let k : Site := ⟨_, ScriptOK.hi_int i, i.nonneg.trans a.2, s.2.2.2⟩
  have b : Band i k := ⟨a.1.trans a.2, le_rfl⟩
  refine ⟨k, ⟨b.ne h, .inr (b.fix h).2.1.symm⟩, a.2, fun j l r => ?_⟩
  have l' := Site.coe_le_coe.mpr l
  exact descent h ⟨a.1.trans l', r⟩ (d.symm ▸ min_le_of_right_le (sub_le_sub_left l' _))

end

section
open ZoomCalc

section
variable [Zoom] {x s t : K} {p q : ℝ}

theorem tilted (hx : PriceTilt p s x) (hy : PriceTilt q t s) : PriceTilt (q+p) t x := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨_, hb.mul ha, mul_assoc ..⟩

theorem squared (hx : PriceTilt p s x) : PriceTilt (p+p) (s^2) (x^2) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨_, by simpa only [pow_two] using ha.mul ha, mul_pow _ _ _⟩

end

variable [Request] [Design] [Block] [Loom] {i j k : Site}

section
variable [SiteTheory] {f : Site → K} {p : ℝ} {s : K}

theorem tilted_siteZ (hf : Lifts f) (hp : ∀ i, PriceTilt p s (f i)) :
    PriceTilt (p-Jj) s (integralZ siteZ f) := by
  by_cases e : s = 0
  · subst s
    simp only [priceTilt_zero_iff] at hp ⊢
    exact Eq.trans (integralZ_congr' fun i _ => hp i) (integralZ_zero _)
  simp only [priceTilt_iff e, smul_eq_mul] at hp ⊢
  rw [← integralZ_const_mul]
  exact price_siteZ (.mul (.const _) hf) hp

theorem tilted_between (hf : Lifts f) (hik : i ≤ k)
    (hp : ∀ j, i ≤ j → j ≤ k → PriceTilt p s (f j)) :
    PriceTilt (p-Jj) s (cum f k - cum f i) := by
  rw [cum, cum, ← integralZ_sub]
  have g a : Lifts (fun j => if j ≠ 0 ∧ j ≤ a then f j else 0) :=
    .if_then_else (.and (.site_ne .id (.const _)) (.site_le .id (.const _))) hf (.const _)
  refine tilted_siteZ ((g k).sub (g i)) fun j => ?_
  by_cases h : j ≠ 0 ∧ j ≤ i
  · rw [ite_eq_left ⟨h.1, h.2.trans hik⟩, ite_eq_left h, sub_self]
    exact .zero
  rw [ite_eq_right h, sub_zero]
  split
  · rename_i d; exact hp j (le_of_not_gt fun e => h ⟨d.1, e.le⟩) d.2
  exact .zero

end

variable [Loft] [Script] [Vapor] [Through] [PlayedAD]

theorem transfer {p} {y : K} (h : Script.t j ≤ Script.t i)
    (hy : PriceTilt p (Loft.tilt j ^ 2) y) :
    PriceTilt (p - Jj) (Loft.tilt i ^ 2) y :=
  have a := (PlayedAD.taper i).2.of_abs_le (x := Script.t j)
    (by rw [Script.t, abs_of_nonneg (K.smoothTransition.nonneg _)]
        exact h.trans (le_abs_self _))
  (tilted hy (squared (tilted (PlayedAD.taper j).1 a))).mono (by price [])

variable [ScriptOK]

theorem Edge.axis (h : Edge i) : Loft.tilt i = 0 :=
  (PlayedAD.zones i).mpr h.zero

/-- Use exact cancellation at the sector edges, estimating on
whichever side is less tilted. -/
theorem tilted_cum [SiteTheory] {p} {f : Site → K} (hf : Lifts f)
    (hz : ∀ j, Edge j → cum f j = 0) (hp : ∀ j, PriceTilt p (Loft.tilt j ^ 2) (f j))
    (hi : i ≠ 0) :
    PriceTilt (p - Jj - Jj) (Loft.tilt i ^ 2) (cum f i) := by
  rcases min_choice (Script.run i) (Script.hi i - i) with h|h
  · obtain ⟨k,hk,d,u⟩ := side_left hi h
    simpa only [hz k hk, sub_zero] using
      tilted_between hf d (fun j a b => transfer (u j a b) (hp j))
  · obtain ⟨k,hk,d,u⟩ := side_right hi h
    simpa only [neg_sub, hz k hk, sub_zero] using
      (tilted_between hf d (fun j a b => transfer (u j a b) (hp j))).neg

end

section
open ZoomCalc Screen

/-! ## Quadratic control of cumulative torque -/

variable [Request] [Design] [Block] [Loom] {x : Sh} {Y Z : Bank}

theorem subtotal_sub (x : Sh) (Y Z) (i) :
    cum (x.torquePair (Y - Z)) i = cum (x.torquePair Y) i - cum (x.torquePair Z) i := by
  rw [cum, cum, cum, ← integralZ_sub]
  refine integralZ_congr' fun j _ => ?_
  split
  · exact budPair_bilinear.sub_left ..
  exact (sub_zero _).symm

theorem subtotal_smul (x : Sh) (Y) (a : K) (i) :
    cum (x.torquePair (a • Y)) i = a * cum (x.torquePair Y) i := by
  rw [cum, cum, ← integralZ_const_mul]
  refine integralZ_congr' fun j _ => ?_
  split
  · exact budPair_bilinear.smul_left ..
  exact (mul_zero _).symm

def TapFree (x : Sh) (Y : Bank) : Prop :=
  ∀ i w, budPair (x.lam i) (Y i) (Sheaf.rPhase w (x.X i)) = 0

theorem TapFree.whirl (h : TapFree x Y) (i) (w) :
    x.torquePair Y i = budPair (x.lam i) (Y i) (Sheaf.whirl w (x.X i)) := by
  rw [Sheaf.whirl, ← axis, budPair_bilinear.add_right, h, add_zero]; rfl

section
variable [Script]

/-- Two exact cancellations used for quadratic tilt control:
torque against the phase component is zero,
and total torque vanishes on sector edges. -/
structure Brake (x : Sh) (Y : Bank) : Prop where
  free : TapFree x Y
  edge (j) : Edge j → cum (x.torquePair Y) j = 0

theorem Brake.sub (h : Brake x Y) (g : Brake x Z) : Brake x (Y - Z) where
  free i w := by rw [Pi.sub_apply, budPair_bilinear.sub_left, h.free, g.free, sub_self]
  edge j d := by rw [subtotal_sub, h.edge j d, g.edge j d, sub_self]

theorem Brake.smul (h : Brake x Y) (a : K) : Brake x (a • Y) where
  free i w := by rw [Pi.smul_apply, budPair_bilinear.smul_left, h.free, mul_zero]
  edge j d := by rw [subtotal_smul, h.edge j d, mul_zero]

end

variable [Loft] [Vapor]

def factor (x : Sh) (i : Site) := -x.Δ * x.gap i / (2 * x.u i)

theorem load_def (x : Sh) (Y) (i) :
    x.loadMap Y i = if i = 0 then 0 else factor x i * cum (x.torquePair Y) i := rfl

theorem load_sub (x : Sh) (Y Z) :
    x.loadMap (Y - Z) = x.loadMap Y - x.loadMap Z := by
  funext i
  rw [load_def, Pi.sub_apply, load_def, load_def]
  split
  · exact (sub_zero _).symm
  rw [subtotal_sub, mul_sub]

theorem load_smul (x : Sh) (Y) (a : K) :
    x.loadMap (a • Y) = a • x.loadMap Y := by
  funext i
  rw [load_def, Pi.smul_apply, load_def, smul_eq_mul]
  split
  · exact (mul_zero _).symm
  rw [subtotal_smul, mul_left_comm]

variable [Through] [RawAD] {r : ℝ}

theorem price_factor {ext} (hx : x.Near ext r) {i} (hi : i ≠ 0) :
    Price (-Vv - Jj) (factor x i) := by
  have t : Price 0 (2 : K)⁻¹ := Price.one.of_le (by norm_num) (by norm_num)
  have a := hx.ledger
  rw [factor, div_eq_mul_inv, mul_inv]
  exact ((a.Δ.price.neg.mul (a.gap i).price).mul (t.mul (a.ordinary hi))).mono (by price [])

variable [LoftLaws] [HullLaw] [FitTheory] [Degree.PairTheory] [ArcTheory] [IntegrationTheory]
  [GenericTheory] [KPolarAPI] {p : ℝ} (hx : x.Coast r) (hy : Feather p Y)
include hx hy

/-- Write the axial test as the infinitesimal spin.
This buys one tilt factor each from input packet and residual column. -/
theorem torque_price (g : TapFree x Y) (i) :
    PriceTilt (p - Jj) (Loft.tilt i ^ 2) (x.torquePair Y i) := by
  rw [g.whirl i (Loft.wind i), sq]
  exact ((hy.tip i).pair_whirl (hx.self_regular.tip i) (hy.plain.site i)
    (plain hx.near i) (hy.price i) (price_lam hx.near i)
    (LoftLaws.wind_price i) (by price [])).mono (by price [])

variable [SiteTheory] [Script] [ScriptOK] [PlayedAD]

theorem load_price (g : Brake x Y) (i) :
    PriceTilt (p - Vv - 4 * Jj) (Loft.tilt i ^ 2) (x.loadMap Y i) := by
  rw [load_def]
  split
  · exact .zero
  rename_i h
  have a := tilted_cum (lifts_torque hx.near hy.plain) g.edge (torque_price hx hy g.free) h
  exact (a.smul (price_factor hx.near h)).mono (by price [])

end

section
open ZoomCalc Screen SingleTheory

variable [Request] [Design] [Block] [Loom] [Loft] [Vapor] [Through]
  [RawAD] [HullLaw] [LoftLaws] [FitTheory] [OptNorm] [SecNorm] [Tidy] [Portal]
  {x : Sh} {r : ℝ} {p : Option Pilot} (hx : x.Coast r)
include hx

section
variable [SingleTheory] [TruncTheory]

omit [FitTheory] in
theorem tr_free : TapFree x (x.day.Gtr true x.lam) := by
  intro i w
  have c : (x.day.x i).Cased := Flux.cased hx.near i
  have f := (TruncTheory.point (Flux.day_truncated hx.near)).sum_good true i
  change budPair _ _ (Sheaf.rPhase _ (x.day.x i)) = _
  rw [Boat.Gtr, Boat.trGrad, budPair_bilinear.sub_left, budPair_bilinear.add_left,
      budPair_bilinear.smul_left,
      budPair_rPhase_eq_zero (wards.af_tap _ c),
      budPair_rPhase_eq_zero (wards.bend_tap _ f c),
      budPair_rPhase_eq_zero (wards.tune_tap _ _ _ c),
      add_zero, mul_zero, sub_zero]

/-- Torque test on the fine truncation gives exactly the dipole
stroke used in the flux computation. -/
theorem stroke : x.torquePair (x.day.Gtr true x.lam) = x.stroke := by
  funext i
  have c : (x.day.x i).Cased := Flux.cased hx.near i
  have f := (TruncTheory.point (Flux.day_truncated hx.near)).sum_good true i
  have a : cross3 axisZ x.day.speed.Ω = 0 := cross_axis _
  have z : Sheaf.detune 0 0 (x.day.x i) = 0 := by simpa using tunes.smul 0 0 0 c.plain
  rw [Sh.torquePair]
  change budPair _ _ (Sheaf.rTurn _ (x.day.x i)) = _
  rw [Boat.Gtr, Boat.trGrad, budPair_bilinear.sub_left, budPair_bilinear.add_left,
      budPair_bilinear.smul_left, wards.af_turn _ c,
      wards.bend_turn _ f c, wards.tune_turn _ _ _ c, a, z,
      budPair_bilinear.zero_left, neg_zero, zero_div, mul_zero, sub_zero, zero_add]
  rfl

variable [FluxLaw]

theorem tr_brake [Script] [ScriptOK] [PlayedAD] : Brake x (x.day.Gtr true x.lam) where
  free := tr_free hx
  edge i h := by rw [stroke hx]; exact FluxLaw.axial hx i h.1 h.axis

theorem tr_load (i) :
    PriceTilt (0.01*Jj) (Loft.tilt i ^ 2)
      (x.loadMap (x.day.Gtr true x.lam) i - x.model.stress i) := by
  rw [load_def, Sh.model]
  dsimp only
  split
  · rw [sub_zero]; exact .zero
  rename_i h; rw [stroke hx]
  exact FluxLaw.across hx i h

end

variable [Pr.Marking] [Degree.DivisionTheory] (hp : Credible p)
include hp

theorem G_free : TapFree x (x.G p) :=
  fun i => budPair_rPhase_eq_zero
    ((Degree.DivisionTheory.covers (day hx.safe hp) hx.near.occ).phaseTap i)

variable [Script] [SpinLaw]

theorem sector (i) (hi : i ≠ 0) :
    (∫ᶻ j, (if Band i j then x.torquePair (x.G p) j else 0) ∂siteZ) = 0 := by
  refine Eq.trans (integralZ_congr' fun j _ => ?_)
    (SpinLaw.torque hx (feature hp) (bound hp) (closed hp) i hi)
  unfold Band
  rw [(G_free hx hp).whirl j (Loft.wind j), Sheaf.whirl, ← axis]
  rfl

variable [Degree.PairTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [KPolarAPI]
  [SiteTheory] [ScriptOK] [PlayedAD]

theorem brake : Brake x (x.G p) where
  free := G_free hx hp
  edge i h := by
    have f := feather_G hx hp
    have z := torque_price hx f (G_free hx hp) i
    rw [h.axis, pow_two, zero_mul, priceTilt_zero_iff] at z
    exact h.cumulative (lifts_torque hx.near f.plain) z (sector hx hp)

variable [SingleTheory] [TruncTheory] [FluxLaw]

/-- The fine error has both exact cancellations and spin gain.
Hence the torque estimate against the model. -/
theorem stress_error (i) :
    PriceTilt (0.01*Jj) (Loft.tilt i ^ 2)
      (x.loadMap (x.G p) i - x.model.stress i) := by
  have f := load_price hx (feather_fine hx hp) ((brake hx hp).sub (tr_brake hx)) i
  rw [load_sub, Pi.sub_apply] at f
  have g := (f.mono (by price [])).add (tr_load hx i)
  rwa [sub_add_sub_cancel] at g

end

section
open ZoomCalc Screen

variable [Request] [Design] [Block] [Loom] [Loft]

theorem forget [LoftLaws] {i p} {y : K} (h : PriceTilt p (Loft.tilt i ^ 2) y) :
    Price p y := by
  obtain ⟨a,b,rfl⟩ := h
  have r := LoftLaws.tilt_range i
  simpa only [mul_zero, zero_add] using ((Price.one.of_le r.1 r.2).pow 2).smul b

theorem slow_sub {f g : Site → K} (hf : Slow f) (hg : Slow g) : Slow (f-g) :=
  fun i hi => (hf i hi).sub (hg i hi)

variable [Vapor] [Through] {r : ℝ} {x : Sh}

theorem model [LeadingAdvance] [HullLaw] (hr : r ∈ acres)
    (hx : Sh.wallet r hullSize (x-Loft.o)) :
    RResid.Regular r (-c 48) x.model := by
  have a := (LeadingAdvance.ball hr).bound x hx
  have b := a.add ((LeadingAdvance.base hr).mono (by price []))
  rw [sub_add_cancel] at b
  exact (RResid.wallet_iff hr).mp b

/-! ## Screening precision -/

def dress (x : Sh) (Y : Bank) : RResid where
  pack := Y
  time := x.timeMap Y
  stress := x.loadMap Y
  moment := 0
  sensor := 0

omit [Vapor] [Through] in
theorem time_sub (x : Sh) (Y Z) : x.timeMap (Y - Z) = x.timeMap Y - x.timeMap Z := by
  funext i
  rw [Pi.sub_apply, Sh.timeMap, Sh.timeMap, Sh.timeMap]
  split
  · exact (sub_zero _).symm
  unfold Sh.clockPair
  rw [Pi.sub_apply, budPair_bilinear.sub_left, mul_sub]

omit [Vapor] [Through] in
theorem time_smul (x : Sh) (Y) (a : K) : x.timeMap (a • Y) = a • x.timeMap Y := by
  funext i
  rw [Pi.smul_apply, Sh.timeMap, Sh.timeMap, smul_eq_mul]
  split
  · exact (mul_zero _).symm
  unfold Sh.clockPair
  rw [Pi.smul_apply, budPair_bilinear.smul_left, mul_left_comm]

omit [Through] in
theorem dress_split (x : Sh) (Y Z) (a : K) :
    dress x (Y - a • Z) = dress x Y - a • dress x Z :=
  RResid.ext rfl
    (by simp only [RResid.sub_time, RResid.smul_time, dress, time_sub, time_smul])
    (by simp only [RResid.sub_stress, RResid.smul_stress, dress, load_sub, load_smul])
    (by simp [dress]) (by simp [dress])

theorem act_sub [OptNorm] [SecNorm] [Tidy] [Portal] [Turn] [Wish] (x : Sh) (p) :
    Sh.act p x - Sh.act none x = dress x (x.G p - x.G none) := by
  apply RResid.ext
  · simp [Sh.act, Sh.split, dress]
  · simp [Sh.act, ← time_sub, Sh.split, dress]
  · simp [Sh.act, ← load_sub, dress]
  · exact sub_self _
  · exact sub_self _

variable [RawAD] [LoftLaws] [HullLaw] [FitTheory] [Degree.PairTheory] [ArcTheory]
  [GenericTheory] [IntegrationTheory] [KPolarAPI] [SiteTheory]
  [Script] [ScriptOK] [PlayedAD] [PlayLaw]

theorem dress_wallet (hx : x.Coast r) {Y : Bank} {p}
    (hy : Feather p Y) (g : Brake x Y) (f : Bank.Fits Loft.tray false r Y) :
    RResid.wallet r (p - 2*Vv) (dress x Y) := by
  have b (i) : PriceTilt (p - 2*Vv) (Loft.tilt i ^ 2) (x.loadMap Y i) :=
    (load_price hx hy g i).mono (by price [])
  exact (RResid.wallet_iff hx.tier).mpr {
    price := RResid.price_iff.mpr
      ⟨hy.price.mono (by price []), price_time hx.near hy.plain hy.price,
        fun i => forget (b i), Price.zero, Price.zero⟩
    pack := f
    tip i := (hy.tip i).mono (by price [])
    spin := hy.slow
    time_lifts := lifts_time hx.near hy.plain
    stress_lifts := lifts_load hx.near hy.plain
    time := slow_time hx hy.plain hy.price hy.slow
    stress := slow_load hx hy.plain hy.price hy.slow
    tilt := b
    primary := ⟨ite_eq_left rfl, ite_eq_left rfl⟩
    moment := MomentVec.OK.zero
    axial_moment := MomentVec.Axial.zero
    sensor := EvenZ.zero
    axial_sensor := KS2.Axial.zero }

variable [OptNorm] [SecNorm] [Tidy] [Portal] [Turn] [Wish]
  [Pr.Marking] [Degree.DivisionTheory] [SpinLaw] {p : Option Pilot}

theorem screen (hx : x.Coast r) (hp : Credible p) :
    RResid.wallet r (life - c 132 * lumen) (Sh.act p x - Sh.act none x) := by
  rw [act_sub]
  exact (dress_wallet hx (feather_screen hx hp) ((brake hx hp).sub (brake hx .none))
    ((fits_G hx.safe hp).sub (fits_G hx.safe .none))).mono (by price [])

theorem screen_sub (hx : x.Coast r) {q q' : Pilot} (hq : q.Worthy) (hq' : q'.Worthy) :
    RResid.wallet r (2*life - c 132 * lumen)
      (Sh.act (some q) x - Sh.act none x -
        (q.mass / q'.mass) • (Sh.act (some q') x - Sh.act none x)) := by
  rw [act_sub, act_sub, ← dress_split]
  have b {p} (h : Credible p) := (brake hx h).sub (brake hx .none)
  have f {p} (h : Credible p) := (fits_G hx.safe h).sub (fits_G hx.safe .none)
  exact (dress_wallet hx (feather_two hx hq hq')
    ((b (.some hq)).sub ((b (.some hq')).smul _))
    ((f (.some hq)).sub ((f (.some hq')).smul _))).mono (by price [])

/-! ## Full wallet comparison -/

variable [MomentLaw] [TurnLaw] [TruncTheory] [SingleTheory] [WGeo.MicroTheory]
  [LensTheory] [Degree.SensorTheory] [ElemTheory] [FluxLaw] [LeadingAdvance]

theorem error (hr : r ∈ acres) (hp : Credible p) (wx : Sh.wallet r hullSize (x-Loft.o)) :
    RResid.wallet r (0.002 * Jj) (Sh.act p x - x.model) := by
  have h := Sh.Coast.wallet hr wx
  have m := model hr wx
  have a := h.near
  have v := packet_spin h hp
  have d := plain_split h.safe hp
  have g := feather_G h hp
  have b i : PriceTilt (0.002 * Jj) (Loft.tilt i ^ 2) ((Sh.act p x - x.model).stress i) :=
    (stress_error h hp i).mono (by price [])
  have t := MomentLaw.targets (acres_tier hr) a.input
  have ta := MomentLaw.targets_axial (acres_tier hr) a.input a.fits.axial x.axial_g x.axial_h
  have mp : Price (0.002 * Jj) (x.moment - Wish.target x.W x.g x.h - x.calm.moment) := by
    rw [sub_right_comm]
    exact (a.ledger.moment_calm.mono (by price [])).sub (t.2.mono (by price []))
  have s : EvenZ r x.sensor := a.day_deck.divSensor_width a.occ a.stays
  have u : EvenZ r (x.U x.g 0) :=
    U_zero a ▸ (voyage a).fields.1.evenZ 0
  have sa : KS2.Axial x.sensor := SpinLaw.axial h readout bound_readout
  exact (RResid.wallet_iff hr).mpr {
    price := RResid.price_iff.mpr
      ⟨(packet_error h.safe hp).mono (by price []), (time_error h hp).mono (by price []),
        fun i => forget (b i), mp, (sensor_price a).mono (by price [])⟩
    pack := ((fits_split h.safe hp).add a.ledger.columns).sub m.pack
    tip i := (v.2 i).mono (by price [])
    spin := v.1
    time_lifts := (lifts_time a d).sub m.time_lifts
    stress_lifts := (lifts_load a g.plain).sub m.stress_lifts
    time := slow_sub (slow_time h d (price_split h.safe hp) (slow_split h hp)) m.time
    stress := slow_sub (slow_load h g.plain g.price g.slow) m.stress
    tilt := b
    primary := by simp [m.primary, Sh.act, Sh.timeMap, Sh.loadMap]
    moment := (a.ledger.moments.sub t.1).sub m.moment
    axial_moment := (h.waft.moment.sub ta).sub m.axial_moment
    sensor := (s.add u).sub m.sensor
    axial_sensor := (sa.add (h.waft.angular x.axial_g 0).1).sub m.axial_sensor }

public theorem bridge : HullBridge where
  divide := divide
  raw hx hp h := raw hx hp h
  fits_addCol hx a b := Voyage.fits ⟨hx.near, a, b⟩
  price_addCol hx a b := Voyage.cost ⟨hx.near, a, b⟩
  arc_addCol hx a b := arc_addCol (fun t h => ⟨(hx t h).near, a t h, b t h⟩)
  addCol_zero := addCol_zero
  hol := hol
  error := error
  screen hr hp h := screen (Sh.Coast.wallet hr h) hp
  screen_sub hr a b h := screen_sub (Sh.Coast.wallet hr h) a b

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Bridge.bridge

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Bridge
