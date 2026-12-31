module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Station estimates on the slow diagonal; taper construction (EFill.2)

Internal implementation for `Third.Fill.Raw` (template and premetric).
Fixed station properties, tracked in the intermediate scale. We will
need some high jets of the metric itself globally, and still higher
jets of the remainder in a full patch at the axis.
The scale ζ matches inverse rim thickness (`delta_eq`). It grows
faster than any power of the rim width, itself large compared with
fixed-station costs (`station_le`). Consequently ordinary smooth
estimates on fixed stations (`site_sym`, compact periods) give ζ
symbol bounds. Background station is regular through `low` globally
(on the inner tube). Its remainder is even more regular on a patch,
large on all taper scales (`core_sym`). And the two agree where
needed in the upper cavity (`clear`).

The taper `silk` prepared here meets three somewhat
competing specifications:

* `silk_low`: error much smaller than the rim thickness on the whole tube (through `root/4`).
* `silk_core`: much finer accuracy (wrt the remainder) on a patch.
* `silk_high`: only a small power of ζ cost even at high orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price VDom

open Wedge Cyl Set Filter Topology Gauge
open scoped Accelerate

section
open scoped Epoch

-- Typical-epoch kit for Site and its clients. Have `[Site]` in scope;
-- pass `[Ladder]` separately where `price` needs lexicographic gaps.

epoch_bundle Site where
  regular := ready
  good := station_good
  period := station_period
  rates := station_rates

attribute [local instance] Site.regular

variable [Epoch]

section Scales

theorem delta_eq [Cur] : rimDelta = ζ.val⁻¹ := by
  rw [ζ, rimDeltaJump.scale_eq, inv_inv]

theorem delta_pow [Cur] (u : ℝ) : rimDelta ^ u = ζ.val ^ (-u) := by
  rw [delta_eq, Real.rpow_neg ζ.pos.le, Real.inv_rpow ζ.pos.le]

theorem station_le (f : Station cfg → ℝ) : Ev (f station ≤ rimWidth) := by
  evt [le_slow 1 (fun v => ⌈f (stationAt (v 0))⌉₊), rimWidth_slow 1] with h far
  exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr h).trans far)

theorem width_mag : ζ.Mag 0 rimWidth := by
  unfold ζ
  dominance only [rimDeltaJump.prev, rimPatchJump.small 1, rimPatchJump.pos, rimWidth_large 1]

theorem zetaK : K.Mag 0 ζ.val := by
  dominance only [Ev.all delta_eq, rimDeltaJump.mag]

theorem zeta_powK (u : ℝ) : K.Mag 0 (ζ.val ^ u) := by
  dominance only [zetaK]

theorem domK {E : Type} [Norm E] {x : ℋ E} {y : ℋ ℝ} (h : ζ.g.Dom x y) :
    K.g.Dom x y := by
  intro ε hε
  evt [h 1 zero_lt_one, zetaK.1 _ hε] with h small
  rw [Real.norm_of_nonneg ζ.pos.le] at small
  rw [Real.rpow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right small (abs_nonneg _))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {x : ℋ (X 4)} {k : ℕ∞} {s : ℋ ℝ} {c : ℋ (Fin 4 → ℝ)}

theorem symK (h : ζ.g.Sym k f x c s) : K.g.Sym k f x c s :=
  ⟨h.uc, fun w hw hm => domK (h.bound w hw hm)⟩

theorem symζ {b : ℝ} (h : K.g.Sym k f x 1 (K.val ^ b)) (hb : b < 0) (u : ℝ) :
    ζ.g.Sym k f x 1 (ζ.val ^ u) := by
  refine .of_one_cost h.uc fun w hw hm => .of_le ?_
  vdom [h.bound_one w hw hm, hb, zeta_powK u]

end Scales

section Geometry
open scoped VPrice
omit [Epoch]

def gapX (x : X 4) : ℝ := ‖X.tail x - focus‖
def foot (x : X 4) : X 4 := X.cons (x 0) focus

theorem gapX_cts : Continuous gapX :=
  (X.continuous_tail.sub continuous_const).norm

theorem foot_mem (x : X 4) : foot x ∈ shaft := rfl

theorem foot_dist (x : X 4) : dist x (foot x) = gapX x := by
  rw [dist_eq_norm]
  have e : x - foot x = X.cons 0 (X.tail x - focus) := X.ext_tail (sub_self _) rfl
  simp [e, X.norm_cons, gapX]

theorem gapX_tri (x y : X 4) : gapX x ≤ dist x y + gapX y := by
  have d : dist x.tail y.tail ≤ dist x y := X.norm_tail_le (x-y)
  unfold gapX
  vprice only [d]

theorem rad_tri (x y : X 4) : rad x ≤ 2 * dist x y + rad y := by
  have b : len (x.tail-y.tail) ≤ 2 * dist x y :=
    (len_le _).trans (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num) (X.norm_tail_le (x-y))
      (norm_nonneg _) (by norm_num))
  have t := len_add_le (x.tail-y.tail) y.tail
  rw [sub_add_cancel] at t
  exact t.trans (add_le_add b le_rfl)

variable {r s : ℝ} {x y : ℋ (X 4)}

theorem grow (hx : Ev (x ∈ tube r)) (hrs : r ≤ s) : Ev (x ∈ tube s) :=
  hx.mono fun h => le_trans h hrs

end Geometry

/-- In a power-small aligned patch. -/
def Thin (x : ℋ (X 4)) : Prop := ¬ ζ.Lo 0 (gapX x)

section
variable {x y : ℋ (X 4)}

theorem thin {b : ℝ} (h : ζ.Bd b (gapX x)) (hb : b < 0) : Thin x := by
  unfold Thin; vdom [h, hb]

theorem Thin.lt (h : Thin x) {r : ℋ ℝ} (hp : Ev (0 < r)) (hr : ζ.Lo 0 r) :
    Ev (gapX x < r) := by
  unfold Thin at h; vdom [h, hp, hr]

theorem Thin.move (h : Thin x) (d : ¬ ζ.Lo 0 (dist y x)) : Thin y := by
  have t : Ev (0 ≤ gapX y ∧ gapX y ≤ dist y x + gapX x) :=
    Ev.all ⟨norm_nonneg _, gapX_tri y x⟩
  unfold Thin at *
  vdom [h, d, t]

theorem Thin.small (h : Thin x) : Ev (x ∈ tube 0.33) :=
  (h.lt (r := 0.04) (Ev.all (by norm_num)) (by vdom)).mono fun hx =>
    le_of_not_ge (hx.not_ge <| Aug.Play.Charts.far ·)

theorem buffer {r s : ℝ} (hx : Ev (x ∈ tube r)) (d : ¬ ζ.Lo 0 (dist y x)) (hrs : r < s) :
    Ev (y ∈ tube s) := by
  change Ev (rad x ≤ r) at hx
  change Ev (rad y ≤ s)
  have tiny : Ev (2 * dist y x < s - r) := by
    vdom [d, show 0 < s - r from sub_pos.mpr hrs]
  vdom [hx, tiny, Ev.all (rad_tri y x)]

end

section Fixed
omit [Epoch]

variable {c : Source.Config} {p : Aug.Play c} (h : p.Solves)
include h

theorem G_period : Periodic p.G p.L := by
  intro x; simp only [Aug.Play.G, Function.comp_apply, h.charts.phi_shift_one]
  exact h.periodic.g _

theorem tail_period : Periodic p.tail p.L := by
  refine (G_period h).sub ?_
  intro x
  simp only [Aug.Play.cusp, Pi.add_apply, X.cons_zero, X.tail_add, X.tail_cons,
    add_zero, h.periodic.slots (x 0), h.charts.ray_shift_one, h.periodic.g (p.ray (x 0))]
  exact Source.cusp_period _

end Fixed

section Compact
open StableAttractors.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞}

/-- Every cost chosen as a function of the station alone fits within
even a constant fraction of the rim width. -/
theorem diagonal [Site] (P : Station cfg → ℝ → Prop)
    (h : ∀ S : Station cfg, S.Good → ∃ R, ∀ u ≥ R, P S u) :
    Ev (P station rimWidth) := by
  let cost (S : Station cfg) := Classical.epsilon fun R => ∀ u ≥ R, P S u
  evt [Site.good, station_le cost] with good due
  exact Classical.epsilon_spec (h _ good) _ due

theorem site_sym [Site] (f : Station cfg → X 4 → E) (T : Station cfg → Set (X 3))
    (h : ∀ S : Station cfg, S.Good →
      Periodic (f S) S.L ∧ IsCompact (T S) ∧ COn k (f S) {x | X.tail x ∈ T S})
    {x : ℋ (X 4)} (hx : Ev (x.tail ∈ T station)) :
    ζ.g.Sym k (f station) x 1 1 := by
  apply Sym.of_one_cost
  · exact UCAt.of_ev ((Site.good.and hx).mono fun hi => (h _ hi.1).2.2 _ hi.2)
  intro w hw _
  have bound := diagonal (fun S C => ∀ x : X 4, x.tail ∈ T S → ‖pds w (f S) x‖ ≤ C) (by
    intro S good
    obtain ⟨hp, hc, hf⟩ := h _ good
    have compact := (PeriodCompact.patch good.pos hc).image
      (Function.Periodic.pds hp w) (hf.pds (l := 0) w (by simpa)).continuousOn
    obtain ⟨C, bound⟩ := compact.exists_bound_of_continuousOn continuousOn_id
    exact ⟨C, fun _ hu _ hx => (bound _ ⟨_, hx, rfl⟩).trans hu⟩)
  have ev := (bound.and hx).mono fun h => h.1 _ h.2
  vdom [ev, width_mag]

end Compact

/-! ### Station estimates -/

/-- Low order available globally before smoothing. -/
@[price_unfold] abbrev low : ℕ := root - 50

variable [Site] {x : ℋ (X 4)}

theorem home_sym (hx : Ev (x ∈ tube 0.7)) : ζ.g.Sym low home x 1 1 := by
  refine site_sym (fun S => S.g .inner) (fun _ => ball 0.7) (fun _ good =>
    ⟨good.solves.periodic.g, ball_compact _, ?_⟩) hx
  exact fun z (hz : rad z ≤ 0.7) => good.sheen _ (lt_of_le_of_lt hz (by norm_num))

theorem φ_tube {r : ℝ} (hx : Ev (x ∈ tube r)) (hr : 0.33 ≤ r) :
    Ev (φ x ∈ tube r) :=
  (Site.good.and hx).mono fun h => (h.1.solves.charts.phi_tube hr).mpr h.2

theorem ψ_tube {r : ℝ} (hx : Ev (x ∈ tube r)) (hr : 0.33 ≤ r) :
    Ev (ψ x ∈ tube r) :=
  (Site.good.and hx).mono fun h => (h.1.solves.charts.psi_tube hr).mpr h.2

theorem site_map (f : Station cfg → X 4 → X 4)
    (hf : ∀ S : Station cfg, S.Good → COn ⊤ (f S) univ ∧
      ∀ x, f S (x + X.cons S.L 0) = f S x + X.cons S.L 0)
    (hx : Ev (x ∈ tube 0.7)) :
    ζ.g.Drift ⊤ (f station) x 1 1 := by
  have sym : ζ.g.Sym ⊤ (f station - id) x 1 1 := by
    refine site_sym (fun S => f S - id) (fun _ => ball 0.7) (fun S hs =>
      ⟨?_, ball_compact _, fun _ _ => ((hf S hs).1 _ trivial).sub contDiffAt_id⟩) hx
    intro y; simp [(hf S hs).2]
  have drift : ζ.g.Drift ⊤ id x 1 1 := Drift.id
  simpa using sym.drift.add drift

theorem φ_drift (hx : Ev (x ∈ tube 0.7)) : ζ.g.Drift ⊤ φ x 1 1 := by
  refine site_map (fun S => S.orbit.phi) (fun _ hs => ?_) hx
  obtain ⟨_, d, _⟩ := hs.exists_deck
  exact ⟨d.phi, hs.solves.charts.phi_shift_one⟩

theorem ψ_drift (hx : Ev (x ∈ tube 0.7)) : ζ.g.Drift ⊤ ψ x 1 1 := by
  refine site_map (fun S => S.orbit.psi) (fun _ hs => ?_) hx
  obtain ⟨_, d, _⟩ := hs.exists_deck
  exact ⟨d.psi, hs.solves.charts.psi_shift_one⟩

theorem full_sym (hx : Ev (x ∈ tube 0.7)) : ζ.g.Sym low full x 1 1 :=
  (home_sym (φ_tube hx (by norm_num))).comp ((φ_drift hx).lower le_top).fits_one

theorem per_full : Ev (Periodic full Δ) :=
  (Site.good.and Site.period).mono fun h => h.2 ▸ G_period h.1.solves

theorem per_core : Ev (Periodic core Δ) :=
  (Site.good.and Site.period).mono fun h => h.2 ▸ tail_period h.1.solves

omit [Site] in
theorem Thin.fits (hx : Thin x) : Ev (gapX x ≤ rimWidth⁻¹) := by
  have hm : ζ.Lo 0 rimWidth⁻¹ := by dominance only [width_mag]
  exact (hx.lt (.all (inv_pos.mpr rimWidth_pos)) hm).mono fun h => h.le

theorem core_sym (hx : Thin x) : ζ.g.Sym (root+2000 : ℕ) core x 1 1 := by
  let T (r : ℝ) := Metric.closedBall focus r
  let OK (S : Station cfg) (r : ℝ) :=
    0 < r ∧ COn (root+2000 : ℕ) S.orbit.tail {y | X.tail y ∈ T r}
  let rad (S : Station cfg) := Classical.epsilon (OK S)
  have ok (S : Station cfg) (hs : S.Good) : OK S (rad S) := by
    obtain ⟨δ, hd, reg⟩ := hs.tail_high
    refine Classical.epsilon_spec ⟨δ/2, by positivity, fun y hy => ?_⟩
    push_cast
    exact reg y (lt_of_le_of_lt hy (half_lt_self hd))
  refine site_sym (fun S => S.orbit.tail) (T ∘ rad)
    (fun S hs => ⟨tail_period hs.solves, isCompact_closedBall .., (ok S hs).2⟩) ?_
  evt [station_le (fun S => (rad S)⁻¹), hx.fits, Site.good] with h fit good
  exact fit.trans ((inv_le_comm₀ rimWidth_pos (ok _ good).1).mpr h)

/-- Inside this patch, above any play graph, the remainder equals
the aligned stationary components germ-wise (also at graph on punctured axis-sector). -/
def ClearSector [Cur] (D : Drum) : Prop :=
  ∀ x ∈ D.punct, gapX x ≤ rimWidth⁻¹ → D.hi (D.θ x) ≤ D.v x →
    core =ᶠ[𝓝 x] full

theorem clear : Ev (∀ r ∈ levels, ∀ f, ClearSector (play f r)) := by
  have d := diagonal (fun S w =>
    ∀ D : Drum, D.o = focus → D.b = S.v → 0.001 * w ≤ D.upper →
    ∀ y ∈ D.punct, ‖D.rel y‖ ≤ w⁻¹ → D.hi (D.θ y) ≤ D.v y → S.orbit.cusp =ᶠ[𝓝 y] 0) (by
      intro S hs
      obtain ⟨w, δ, hd, h⟩ := hs.clear_high
      refine ⟨max (1000*w) δ⁻¹, fun _ hw D ho hb u y hy hr =>
        h D ho hb (by linarith only [u, (max_le_iff.mp hw).1]) y hy ?_⟩
      exact hr.trans (by price only [hw, hd]))
  evt [d, Site.rates] with h rates_eq
  intro r hr f y hy yr yu
  have w : 0.001 * rimWidth ≤ (play f r).upper := by
    change _ ≤ 0.01 * r * rimWidth
    price only [rimWidth_pos, hr.1]
  refine (h _ rfl rates_eq.symm w y hy yr yu).mono fun z hz => ?_
  exact sub_eq_self.mpr hz

end

/-! ### Taper

Use the slow scale ζ and a small exponent `haze` such that
`haze * low > 5` while `haze * 600` is still small enough for
thin propagation. Smooth the stationary aligned components
at length ζ^(-haze) with ζ-smoke. Around the shaft at the same length
splice in a much finer smoothing of the remainder.
-/

open BlurWindow
variable [Epoch]

section
omit [Epoch]

theorem ppos (s : Scale) (b : ℝ) : Ev (0 < s.val ^ b) :=
  Ev.all (Real.rpow_pos_of_pos s.pos b)

/-- Spend derivative costs to leave cost one. -/
theorem cash {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Scale} {d : ℝ} {b t : ℋ ℝ} {k : ℕ∞} {n : ℕ}
    {x : ℋ (X 4)} {f : ℋ (X 4 → E)}
    (h : s.g.Sym k f x (fun _ => s.val ^ d) b) (hn : n ≤ k) (hd : 0 ≤ d)
    (ht : s.g.Dom (b * s.val ^ (d*n)) t) :
    s.g.Sym n f x 1 t := by
  refine ((h.lower hn).cash_out (by dominance only [hd])).mono (ht.congr ?_)
  exact .all (by intro; rw [Real.rpow_mul_natCast s.pos.le])

theorem reach_le {x y : ℋ (X 4)} {s : Scale} {b : ℝ}
    (hy : Ev (y ∈ omni.reach (s.val ^ b) x)) :
    Ev (dist y x ≤ s.val ^ b) := by
  evt [hy]
  rwa [omni_reach (Real.rpow_nonneg s.pos.le _), Metric.mem_closedBall] at hy

/-- Simple cost bound, from even zero-order local bounds. -/
theorem blur_cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : ℋ (X 4)} {s : Scale} {f : ℋ (X 4 → E)} {r : ℋ ℝ} {k : ℕ∞}
    (hr : Ev (0 < r))
    (hf : ∀ y : ℋ (X 4), Ev (y ∈ omni.reach r x) → s.g.Sym k f y 1 1) :
    s.g.Sym ⊤ (s.blur omni r f) x (fun _ => r⁻¹) 1 := by
  refine s.blurry_omni.blur_sym hr ?_ (fun _ hy => (hf _ (hy.mono fun h => reads_reach h)).val)
  refine Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun hy =>
    ((hf _ (hy.mono fun h => reads_reach h)).uc 0 (by simp)).mono fun h =>
      h.continuousAt.continuousWithinAt

theorem fog_far {r : ℝ} (rpos : 0 < r) {x : X 4} (h : 2*r ≤ gapX x) :
    fog shaft r =ᶠ[𝓝 x] 0 :=
  fog_eventually_zero rpos fun y (hy : X.tail y = focus) =>
    h.trans (by simpa [gapX, hy] using gapX_tri x y)

theorem fog_near {r : ℝ} (rpos : 0 < r) {x : X 4} (h : gapX x ≤ r) :
    fog shaft r =ᶠ[𝓝 x] 1 :=
  fog_eventually_one rpos (foot_mem x) ((foot_dist x).trans_le h)

theorem per_fog {r : ℝ} (rpos : 0 < r) (t : ℝ) : Periodic (fog shaft r) t :=
  fog_periodic rpos (by simp [shaft])

end

variable {x : ℋ (X 4)}

theorem off_silk (hn : ¬ ζ.Bd (-haze) (gapX x)) :
    Ev (silk =ᶠ[𝓝 x] coarse) := by
  have away : Ev (2 * ζ.val ^ (-haze) ≤ gapX x) := by
    have : Ev (0 ≤ gapX x) := Ev.all (norm_nonneg _)
    vdom [hn, this]
  evt [ppos ζ (-haze), away] with pos far
  exact (fog_far pos far).mono fun y hy => by simp [silk, hy]

theorem faster {E : Type} [NormedAddCommGroup E] {z : ℋ E} {b : ℝ} (h : K.Bd b z) (hb : b < 0) :
    ¬ ζ.Lo 0 z := by
  intro lo
  vdom [lo (-1) (by norm_num), h, hb, zeta_powK (-1)]

theorem fine_read (hx : Thin x) {y : ℋ (X 4)}
    (hy : Ev (y ∈ omni.reach (K.val ^ (-a)) x)) : Thin y :=
  hx.move (faster (b := -a) (by vdom [reach_le hy]) (neg_neg_of_pos a_pos))

section
variable [Site]

theorem per_silk : Ev (Periodic silk Δ) := by
  evt [per_full, per_core, ppos ζ (-haze)] with hf hr pos
  have c : Periodic coarse Δ := ζ.blur_periodic _ _ hf
  have r : Periodic fine Δ := ζ.blur_periodic _ _ hr
  intro y
  rw [silk, silk, c, r, per_fog pos]

/-- Target order for the taper. -/
@[price_unfold] abbrev coat : ℕ := root + 500

theorem fine_cost (hx : Thin x) : K.g.Sym ⊤ fine x (fun _ => K.val ^ a) 1 :=
  (symK (blur_cost (ppos _ _) fun _ hy => core_sym (fine_read hx hy))).cost
    (fun _ => by dominance only)

theorem fine_error (hx : Thin x) :
    K.g.Sym coat (fine - core) x 1 (K.val ^ (-a)) := by
  have h := symK (ζ.blurry_omni.blur_error (ppos _ _)
    fun _ hy => core_sym (fine_read hx hy))
  exact cash (d := a) (h.cost fun _ => by dominance only)
    (by norm_cast; price only) a_pos.le (by dominance only [a_pos])

end

variable [Ladder]

theorem haze_pos : 0 < haze := by price only

theorem thin_haze (hx : ζ.Bd (-haze) (gapX x)) : Thin x :=
  thin hx (neg_neg_of_pos haze_pos)

theorem in_haze (hx : Ev (gapX x ≤ ζ.val ^ (-haze))) : Thin x :=
  thin_haze (.of_le (hx.mono fun h => by simpa [gapX]))

theorem coarse_read (hx : Ev (x ∈ tube 0.6)) {y : ℋ (X 4)}
    (hy : Ev (y ∈ omni.reach (ζ.val ^ (-haze)) x)) :
    Ev (y ∈ tube 0.7) :=
  buffer hx (by vdom [reach_le hy, haze_pos]) (by norm_num)

variable [Site]

theorem coarse_cost (hx : Ev (x ∈ tube 0.6)) :
    K.g.Sym ⊤ coarse x 1 1 :=
  (symK (blur_cost (ppos _ _) fun _ hy => full_sym (coarse_read hx hy))).cost
    (fun _ => by change K.g.Dom _ 1; dominance only [zeta_powK (-haze)])

theorem coarse_band (hx : Ev (x ∈ tube 0.6)) (n : ℕ) :
    ζ.g.Sym n coarse x 1 (ζ.val ^ (((n-low : ℕ) : ℝ) * haze)) := by
  have hf : (View.of ζ (tube 0.7)).Low low 0 full := by
    intro _ hx; simpa only [View.of, Real.rpow_zero, mul_one] using! full_sym hx
  have band : (View.of ζ (tube 0.6)).Band low haze 0 coarse :=
    hf.blur_band ζ.blurry_omni (ppos _ _) (ζ.pow_mag _).lo
      (View.Access.of_reach fun _ hx _ hy => ⟨coarse_read hx hy, .refl⟩)
  simpa only [View.of, zero_add, one_mul, max_eq_left haze_pos.le] using!
    band n x hx

theorem coarse_error (hx : Ev (x ∈ tube 0.6)) :
    ζ.g.Sym low (coarse - full) x (fun _ => ζ.val ^ haze)
      (ζ.val ^ (-haze * low)) := by
  have h := ζ.blurry_omni.blur_error (ppos _ _) (fun _ hy => full_sym (coarse_read hx hy))
  exact (h.cost fun _ => by dominance only).mono (by dominance only)

/-- Pick up clearance one taper step from shaft in an axial direction. -/
theorem pickup (hn : ζ.Bd (-haze) (gapX x)) :
    ∃ y : ℋ (X 4), Thin y ∧ ζ.Bd (-haze) (dist x y) ∧ Ev (core =ᶠ[𝓝 y] full) := by
  let y : ℋ (X 4) := (play id 1).pt (x 0) (ζ.val ^ (-haze)) 0
  have pos := ppos ζ (-haze)
  have gap : Ev (gapX y = ζ.val ^ (-haze)) := pos.mono fun p => by
    change ‖(play id 1).rel y‖ = _
    simpa [y, X.norm_cons, abs_of_pos p] using p.le
  have hy := in_haze (gap.mono fun h => h.le)
  refine ⟨y, hy, ?_, ?_⟩
  · vdom [hn, gap, Ev.all (foot_dist x), Ev.all (foot_dist y),
      show Ev (foot y = foot x) from .all rfl]
  · evt [clear, pos, gap, hy.fits] with c pos gap fits
    refine c 1 ⟨by norm_num, by norm_num⟩ id y ?_ fits (by simpa [y] using pos.le)
    intro on
    exact pos.ne' (by rw [← gap]; simp [gapX, show y.tail = focus from on])

/-- Where the taper modification is active, the coarse/core gap
has essentially the same bounds as the smoothing error. -/
theorem local_gap (hn : ζ.Bd (-haze) (gapX x)) :
    ζ.g.Sym coat (coarse - core) x (fun _ => ζ.val ^ haze)
      (ζ.val ^ (-haze * low)) := by
  obtain ⟨y, hy, d, agrees⟩ := pickup hn
  have start : ζ.g.Sym low (coarse - core) y (fun _ => ζ.val ^ haze)
      (ζ.val ^ (-haze * low)) :=
    (coarse_error (grow hy.small (by norm_num))).congr
      (agrees.mono fun h => h.mono fun _ e => congrArg (_ - ·) e)
  -- Through order low use clearance at y; higher already available on patch.
  have high (z : ℋ (X 4)) (hz : Thin z) (n : ℕ) (lo : low ≤ n) (hi : n ≤ coat) :
      ζ.g.TopBound n (coarse - core) z (fun _ => ζ.val ^ haze)
        (ζ.val ^ (-haze * low)) := by
    have h := (coarse_band (grow hz.small (by norm_num)) n).sub
      (((core_sym hz).lower (by norm_cast; price only [hi])).mono (by dominance only))
    refine ⟨h.uc.ev_nat, fun w hw => (h.bound_one w (by rw [hw])).trans ?_⟩
    simp only [List.map_const', List.prod_replicate, hw, Nat.cast_sub lo]
    dominance only
  have top z hz := high z hz coat (by price only) le_rfl
  rw [show (fun [Cur] => x) = (fun [Cur] => y + (x-y)) by simp]
  refine Sym.move ?_ ((Box.iso ((ppos _ _).mono fun h => h.ne')).mpr (by vdom [d])) ?_
  · refine ⟨.of_ev (top y hy).reg, fun w hw _ => ?_⟩
    norm_cast at hw
    rcases le_total w.length low with h | h
    · exact start.bound w (by exact_mod_cast h)
    · exact (high y hy _ h hw).bound w rfl
  · intro t ht
    refine top _ (hy.move ?_)
    simp only [dist_eq_norm, add_sub_cancel_left, norm_smul]
    vdom [d, ht.mono (fun h => And.intro h.1 h.2), haze_pos]

theorem taper :
    ζ.g.Sym coat (silk - coarse) x (fun _ => ζ.val ^ haze)
      (ζ.val ^ (-haze * low)) := by
  by_cases hn : ζ.Bd (-haze) (gapX x)
  · have diff : ζ.g.Sym coat (fine - coarse) x (fun _ => ζ.val ^ haze)
        (ζ.val ^ (-haze * low)) := by
      have approx := symζ (fine_error (thin_haze hn)) (neg_neg_of_pos a_pos) (-haze * low)
      have t := (approx.cost (c' := fun _ => ζ.val ^ haze) (fun _ => by
        change ζ.g.Dom 1 _
        dominance only)).sub (local_gap hn)
      simpa using! t
    have fg := (fog_sym ζ.g (ppos ζ (-haze)) shaft x).lower (le_top (a := (coat : ℕ∞)))
    have h := (fg.cost (fun _ => by dominance only)).smul diff
    exact (h.mono (by dominance only)).congr
      (Ev.all (Eventually.of_forall fun y => by simp [silk]))
  · exact Sym.zero.congr ((off_silk hn).mono fun h => h.mono fun _ e => sub_eq_zero.mpr e)

theorem silk_high (hx : Ev (x ∈ tube 0.6)) :
    ζ.g.Sym coat silk x 1 (ζ.val ^ (0.02*α)) := by
  rw [show (fun [Cur] => silk) = (fun [Cur] => silk - coarse + coarse) by simp]
  refine Sym.add (cash (taper (x := x)) le_rfl haze_pos.le ?_) ((coarse_band hx coat).mono ?_)
  · dominance only
  · rw [show coat-low = 550 by price only]
    dominance only

@[price_unfold] abbrev quart : ℕ := root/4

theorem silk_low (hx : Ev (x ∈ tube 0.6)) :
    ζ.g.Sym quart (silk - full) x 1 (ζ.val ^ (-5 : ℝ)) := by
  have h := ((taper (x := x)).lower (l := low) (by norm_cast; price only)).add (coarse_error hx)
  simpa using! cash (n := quart) h (by norm_cast; price only) haze_pos.le (t := ζ.val ^ (-5 : ℝ))
    (by dominance only)

theorem silk_cost (hx : Ev (x ∈ tube 0.6)) :
    K.g.Sym ⊤ silk x (fun _ => K.val ^ a) 1 := by
  have c : K.g.Sym ⊤ coarse x (fun _ => K.val ^ a) 1 :=
    (coarse_cost hx).cost (fun _ => by change K.g.Dom 1 _; dominance only [a_pos])
  by_cases hn : ζ.Bd (-haze) (gapX x)
  · have fogged : K.g.Sym ⊤ (fog shaft (ζ.val ^ (-haze))) x (fun _ => K.val ^ a) 1 :=
      (fog_sym _ (ppos _ _) _ _).cost (fun _ => by dominance only [zeta_powK (-haze), a_pos])
    exact c.add (by simpa using! fogged.smul ((fine_cost (thin_haze hn)).sub c))
  · exact c.congr (off_silk hn)

/-- Near the shaft to within the taper length, silk approximates
the remainder to K-precision, through high orders. -/
theorem silk_core (hx : Ev (gapX x ≤ ζ.val ^ (-haze))) :
    K.g.Sym coat (silk - core) x 1 (K.val ^ (-a)) := by
  refine (fine_error (in_haze hx)).congr ?_
  evt [hx, ppos ζ (-haze)] with h pos
  exact (fog_near pos h).mono fun _ e => by simp [silk, e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint
