module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillXVac
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorCross
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorChamber
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmoothStep

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cushion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

/-!
# Kit for vacuum recovery and closing

We now have an approximate continuation (`gX`); collect available
estimates on the installed fields, and tools for working on our zones.
Internal utilities for `Vacuum`, `Shuttle` and `Continue`.

* `Kit` collects the main typical-epoch results we use.
* `Stock`: input estimates for both the host and the actual field.
* `start_gate`, `post_gate`, `globalize` for cutoff extension.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Epoch Price

open ER Cyl
open Filter Set ER.Inp Gauge
open scoped Topology

/-- Budget for a fixed loss in `H` powers (typically jet Taylor degrees). -/
@[expose] def fee [Epoch] := Epoch.big 19010000

section

variable (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] {ι : Type} [Axes D ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Formal Taylor calculus in domain `D` (e.g., space-time), within budget. -/
structure Cheap [Epoch] (f : Inp ℝ → E) : Prop where
  reg : VReg f
  cost : ∃ n, TaylorCost D f n ∧ (n : ℝ) * 10 + 10 ≤ fee

theorem cheap [Fintype ι] [FiniteDimensional ℝ E] {f : Inp ℝ → E} (hf : VReg f) :
    Usually (Cheap D f) := by
  obtain ⟨n, hn⟩ := hf.taylor D
  exact (Early.const 19010000 ((n : ℝ)*10+10)).lt_big.mono fun h => ⟨hf, n, hn, h.le⟩

end

epoch_bundle Kit where
  atlas := reference
  weather := Fill.climate
  markers := markersX
  residue := gX_residual
  agreement := gX_agree
  cPrice := cheap (X 4) vreg_localC

open EX.Kit

variable [Epoch]

/-! ## Field and jet estimates -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coarse input bounds on the full space, with good metric values. -/
structure Stock (p : ℋ Frozen) (g : ℋ TenF) : Prop where
  field : (View.all H _).Band 0 5 0 g
  data : (View.all H _).Band 0 5 10 p.data
  health (x : ℋ (X 4)) : Health (g x)

variable {g : ℋ TenF} {p : ℋ Frozen}

theorem Stock.input (h : Stock p g) :
    (View.all H _).Band 0 5 10 (p.input g) :=
  ((h.field.trade 2).grow (by norm_num)).input h.data

theorem Stock.well (h : Stock p g) (x : ℋ (X 4)) : Health (p.input g x).g := by
  simpa only [input_g] using h.health x

omit [Epoch] in
theorem localC_eq (p : Frozen) (g : TenF) (x : X 4) :
    localC (p.input g x) = p.C g x := rfl

theorem healthy (h : Fill.Smooth g) (x : ℋ (X 4)) : Health (g x) := by
  obtain ⟨b, hb⟩ := h.size
  have hm : Ev (g x ∈ Fill.temporalShelf b) := by
    evt [h.temporal, hb] with ht hb
    exact ⟨ht x, hb x⟩
  obtain ⟨a, ha, c⟩ := exists_cv_mem (Fill.shelf_compact b) hm
  exact ⟨_, c, ha.1⟩

theorem level {f : ℋ (X 4 → E)} (h : ∀ x : ℋ (X 4), ordinary.Sym ⊤ f x 1 1) :
    (View.all H _).Band 0 0 0 f := by
  apply (View.band_zero_all le_rfl).mpr
  intro x
  simp only [Real.rpow_zero]
  exact ⟨(h x).uc, fun w hw _ => ((h x).bound w hw).of_ordinary⟩

variable [Kit]

theorem actual_smooth (s : Side) : Fill.Smooth (gX s) := by
  simpa only [actual_eq] using (weather.temper s.region).actual

theorem level_data (s : Side) :
    (View.all H _).Band 0 5 10 s.region.frozen.data :=
  View.Band.data
    ((((level (weather.temper s.region).aux.low).trade 1).widen (by norm_num)).grow (by norm_num))
    .zero .zero

theorem actual_stock (s : Side) :
    Stock s.region.frozen (gX s) :=
  ⟨weather.actual_x s, level_data s, healthy (actual_smooth s)⟩

/-- Perturb the metric and settings. -/
theorem c_gap (s : Side) {q : ℋ Frozen} {g : ℋ TenF} {D : ℋ (Set (X 4))}
    {a : ℝ} (ha : a < 0)
    (hg : (View.of H D).Low 2 a (g - gX s))
    (hd : (View.of H D).Low 0 a (q.data - s.region.frozen.data))
    {x : ℋ (X 4)} (hx : Ev (x ∈ D)) :
    H.Bd (a + fee) (q.C g x - s.region.frozen.C (gX s) x) := by
  have h := actual_stock s
  have gap := (input_gap (fun y _ => h.field.uc y trivial 2 le_top) hg hd).bd.of_val x hx
  obtain ⟨n, cost, hn⟩ := cPrice.cost
  simpa only [localC_eq] using (jet_diff_bd cost (by norm_num) ha
    (h.input.bd.all_val x) (h.well x) gap).mono (show _ ≤ a+fee by price only [hn])

end

omit [Epoch] in
theorem C_congr {p q : Frozen} {x : X 4} (h : p.a x = q.a x) (g : TenF) :
    p.C g x = q.C g x := by
  rw [Frozen.C, Frozen.C, h]

variable {s : Side}

/-! ## Cutoffs -/

open SmoothStep

section
variable {a b : ℝ}

private theorem gate_band {f : ℋ ScalF} {c d e : ℝ}
    (hf : (View.all H _).Band 0 c d f) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : c+d ≤ e) :
    (View.all H _).Band 0 e 0 (step a b ∘ f) := by
  apply (View.band_zero_all (by price only [hc, hd, he])).mpr
  intro x
  have u := hf.all_sym hc x
  simp only [Real.rpow_zero]
  have p : H.g.Drift ⊤ f x (fun _ => H.val ^ e) 1 := by
    refine ⟨u.uc, fun w hw hw' _ => ?_⟩
    have j := u.bound w hw'
    simp only [one_mul, List.map_const', List.prod_replicate] at j ⊢
    have le : 1 ≤ (w.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hw
    dominance only [j, hd, he, le]
  exact ((p.sub (.const a)).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight ((b-a)⁻¹))).smoothTransition

end

/-- Slow cutoff on the start marker, transitioning between `a` and `b`. -/
theorem start_gate [Kit] (s : Side) {a b : ℝ} (h : a < b) :
    (View.all H _).Band 0 0 0 (step a b ∘ startX s) ∧
    Ev (PerX Δ (step a b ∘ startX s) ∧ COn ⊤ (step a b ∘ startX s) univ ∧
      StartsX s a (step a b ∘ startX s) ∧
      ∀ x, b ≤ startX s x → step a b (startX s x) = 1) := by
  refine ⟨gate_band (markers.start s) le_rfl le_rfl (by norm_num), ?_⟩
  obtain ⟨_, _, mk⟩ := markers.point
  evt [mk]
  exact ⟨(mk.start s).map _, fun x hx =>
    (step_contDiff a b).contDiffAt.comp _ (mk.start_reg s x hx),
    fun _ hx => step_zero h hx.le, fun _ => step_one h⟩

/-- Cutoff at scale `δ` on the post marker, cutting between `a*δ` and `b*δ`. -/
theorem post_gate [Kit] (s : Side)
    {δ : ℋ ℝ} {a b d e : ℝ} (hp : Ev (0 < δ)) (hb : H.Bd d δ⁻¹)
    (hd : 0 ≤ d) (he : 11*υX+d ≤ e) (hab : a < b) :
    ∃ χ : ℋ ScalF,
      (View.all H _).Band 0 e 0 χ ∧
      Ev (PerX Δ χ ∧ COn ⊤ χ univ ∧
        (∀ x, postX s x ≤ a*δ → χ x = 1) ∧
        (∀ x, b*δ ≤ postX s x → χ x = 0)) := by
  have h : -b < -a := neg_lt_neg hab
  have ht := (((markers.post s).lower (Nat.zero_le _)).const_mul hb).neg
  refine ⟨_, gate_band (a := -b) (b := -a) ht (by price only [υ_pos])
    (by price only [hd]) (by price only [he]), ?_⟩
  obtain ⟨_, _, mk⟩ := markers.point
  evt [hp, mk]
  refine ⟨(mk.post s).map (fun t => step (-b) (-a) (-(δ⁻¹*t))), ?_,
    fun x hx => step_one h (by price only [hx, hp]),
    fun x hx => step_zero h (by price only [hx, hp])⟩
  intro x hx
  exact (step_contDiff _ _).contDiffAt.comp _ (contDiffAt_const.mul (mk.post_reg s _ hx)).neg

/-! ## Zones -/

theorem quiet_start [Cur] {a C : ℝ} {E : Type} [Zero E] {u : X 4 → E}
    (mk : MarkerPointX C) (hs : StartsX s a u) {x} (hx : startX s x < a) :
    u =ᶠ[𝓝 x] 0 :=
  ((mk.start_reg s x trivial).continuousAt.eventually (gt_mem_nhds hx)).mono hs

variable [Kit]

/-- Transfer of the early outer zone into the inner chart. -/
theorem outer_transfer :
    Ev (∀ x ∈ tube 1, startX .outer x ≤ 10 →
      x ∈ over ∧ cross .outer x ∈ zoneX .inner 60 (-0.3)) := by
  obtain ⟨_, _, h⟩ := markers.point
  evt [h, markers.delta_cv.eventually (gt_mem_nhds (show (0 : ℝ) < 0.001 by norm_num))]
    with h δ
  intro x hx he
  have hx' : x ∈ over := by
    refine ⟨?_, hx⟩
    by_contra! hlt
    price only [(h.short x hlt.le).2, he]
  have ha : 0.95 ≤ rad x := by
    rw [h.start_overlap x hx'] at he
    price only [he]
  have hy := cross_over (s := .outer) hx'
  have hr := rad_cross (s := .outer) (over_rad hx')
  have hp := (h.post_overlap _ hy).1
  refine ⟨hx', hy.2, ?_, by price only [hr, hp, ha]⟩
  rw [h.start_annulus]
  rw [h.post_annulus] at hp
  apply (le_div_iff₀ h.delta_pos).mpr
  price only [hp, hy.1, δ]

/-- Recover global bounds on a masked field from its bounds on a zone. -/
theorem globalize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {T b : ℋ ℝ} {n : ℕ} {a c : ℝ}
    (ha : 0.15 ≤ a) (hb : Ev (b ≤ 0.01))
    (p : Ev (PerX T f ∧ StartsX s a f ∧ ∀ x, b ≤ postX s x → f x = 0))
    (low : (View.of H (zoneX s a b)).Low n c f) :
    (View.all H _).Low n c f := by
  refine View.low_all.mpr fun x => ?_
  by_cases h : Ev (foldX x ∈ zoneX s a b)
  · have hz := View.low_of.mp low (x + (foldX x - x)) (by simpa)
    refine hz.translate.congr ?_
    evt [p]
    exact EventuallyEq.of_eq (funext fun y => by
      obtain ⟨k, e⟩ := foldX_repr x
      rw [e, add_sub_cancel_left]; exact (p.1.space y k).symm)
  obtain ⟨_, _, mk⟩ := markers.point
  apply Sym.zero.congr
  evt [Ev.not_iff.mpr h, p, hb, mk] with h p hb mk
  rcases lt_or_ge (startX s x) a with u|u
  · exact quiet_start mk p.2.1 u
  rcases lt_or_ge b (postX s x) with v|v
  · exact ((mk.post_reg s x trivial).continuousAt.eventually (le_mem_nhds v)).mono p.2.2
  exfalso
  rw [← (mk.start s).fold] at u
  rw [← (mk.post s).fold] at v
  have r := mk.fits s _ (foldX_norm x) (ha.trans u) (v.trans hb)
  exact h ⟨r.trans (by norm_num), u, v⟩

theorem safe {a : ℝ} {b : ℋ ℝ} (ha : 0.8 ≤ a) (hb : Ev (b ≤ widthX)) :
    (View.of H (zoneX s a b)).Sub (View.of H (zoneX s 0.8 macroX)) := by
  have w : Ev (widthX ≤ macroX) := by
    dominance only [width_mag, weather.aperture.2.1, weather.aperture.2.2, υ_pos]
  exact View.of_sub (by
    evt [w, hb]
    exact fun x hx => ⟨hx.1, ha.trans hx.2.1, hx.2.2.trans (hb.trans w)⟩)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX
