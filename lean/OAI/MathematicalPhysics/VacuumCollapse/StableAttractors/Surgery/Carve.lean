module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Contrast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Promote
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodTape
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorRem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Carving: propagate the soft Hessian design to an assembled station

Return phase for Carve. `Patch.game`: if supplied a solution on enlarged
exterior, with certain Hessian controls, we return a stable full station.
It is not just geometrically good but close in `Station.soft`, involving
Hessian estimates with an integral-in-time budget (envelope `w`, with
a more generous `W` to absorb constants). These estimates include
one near the marked ray (`error`) with a power gain in distance,
after Taylor subtraction.

Thus when supplying the solution, one
doesn't need the power gain in the input (`SoftHess`); we already have
the estimates required for it (including `Companion.micro_duo`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open scoped Dominance Price Source.Config

open Set Filter
open scoped Topology

open Cyl ER Focus Aug

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {a p : ℋ (Play c)} {x : ℋ (X 4)}
variable {η : ℝ} {r : Rim} {f e : ℋ TenF}
local notation "gm" => (r.metric j.root.toCoreModel)
local notation "allg" => (r.glue f e)
local notation "gi" => (allg Side.inner)
local notation "g0" => (j.root.g)
local notation "gi0" => (g0 Side.inner)

/-! ## Budget preparation -/

/-- Also keep an infinitesimal-budget envelope W above every standard multiple of w. -/
structure Amplitude (j : Job c) (K : Scale) (p : ℋ (Play c)) (r : Rim)
    (e : ℋ TenF) (w W : ℋ (ℝ → ℝ)) : Prop where
  signal : Ev (SoftSignal j p r e w)
  floor : Ev (∀ t, K.val ^ (-0.03:ℝ) ≤ w t)
  cost (n : ℕ) : Ev (Continuous W ∧ (∀ t, (n:ℝ)*w t ≤ W t) ∧
    ∀ t, (∫ u in t..t+1, W u) ≤ 1/(n+1 : ℝ))

omit [c.Ready] in
lemma SoftHess.amplitude (s : SoftHess j p r e) :
    ∃ w W, Amplitude j K p r e w W := by
  let P (n : ℕ) [Cur] (u : (ℝ → ℝ) × (ℝ → ℝ)) :=
    SoftSignal j p r e u.1 ∧ (∀ t, K.val ^ (-0.03:ℝ) ≤ u.1 t) ∧
    Continuous u.2 ∧ (∀ t, (n:ℝ)*u.1 t ≤ u.2 t) ∧
    ∀ t, (∫ z in t..t+1, u.2 z) ≤ 1/(n+1 : ℝ)
  suffices ∃ u : ℋ ((ℝ → ℝ) × (ℝ → ℝ)), ∀ n, Ev (P n u) by
    obtain ⟨u, hu⟩ := this
    refine ⟨u.1, u.2, ?_, ?_, fun n => ?_⟩
    · evt [hu 0] with h; exact h.1
    · evt [hu 0] with h; exact h.2.1
    · evt [hu n] with h; exact h.2.2
  apply Sat.compact_ev_nat
  intro n
  let δ := 1 / (2 * (n+1:ℝ)^2)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp (s _ hd)
  refine ⟨(fun t => w t + δ, fun t => (n+1:ℝ) * (w t + δ)), ?_⟩
  intro i hi
  evt [hw, K.large_rpow (show (0:ℝ) < 0.03 by norm_num) δ⁻¹] with hw hK
  obtain ⟨hc, hp, hb, hw, hx, hy⟩ := hw
  refine ⟨⟨fun x h => (hw x h).trans (le_add_of_nonneg_right hd.le),
    ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact fun x h => (hx x h).trans (le_add_of_nonneg_right hd.le)
  · exact fun x h k => (hy x h k).trans (le_add_of_nonneg_right hd.le)
  · intro t
    rw [Real.rpow_neg K.pos.le]
    apply le_add_of_nonneg_of_le (hp t)
    simpa using one_div_le_one_div_of_le (inv_pos.mpr hd) hK
  · exact continuous_const.mul (hc.add continuous_const)
  · intro t
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right zero_le_one))
      (add_nonneg (hp t) hd.le)
  · intro t
    dsimp only
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hc.intervalIntegrable ..) intervalIntegrable_const, intervalIntegral.integral_const,
      add_sub_cancel_left, one_smul]
    calc
      _ ≤ (n+1:ℝ) * (δ + δ) := by gcongr; exact hb _
      _ = 1 / (n+1:ℝ) := by unfold δ; field_simp; ring
      _ ≤ _ := by gcongr

variable {w W : ℋ (ℝ → ℝ)} {t : ℋ ℝ}
namespace Amplitude

variable (d : Amplitude j K p r e w W) {E : Type} [Norm E] {u : ℋ E}
include d
omit [c.Ready]

lemma pay {ε : ℝ} (hε : 0 < ε) :
    Ev (Continuous W ∧ (∀ t, 0 ≤ W t) ∧ ∀ t, (∫ z in t..t+1, W z) ≤ ε) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  evt [d.cost n, d.cost 0] with a b
  exact ⟨a.1, by simpa using b.2.1, fun t => (a.2.2 t).trans hn.le⟩

lemma dominate {b : ℝ} (hb : b < -0.03) (hu : K.Bd b u) : ordinary.Dom u (w t) := by
  apply Gauge.Dom.of_le
  evt [d.floor, hu _ hb] with h hu
  exact (hu.trans (h _)).trans (le_abs_self _)

lemma bonus_prod {z : ℋ ℝ} (hu : ordinary.Dom u (w t * z)) (hz : Ev (0 ≤ z)) :
    Ev (‖u‖ ≤ W t * z) := by
  obtain ⟨c, hc⟩ := hu
  obtain ⟨n, hn⟩ := exists_nat_gt c
  evt [d.cost n, d.floor, hz, hc] with h hf hz hc
  have hp : 0 ≤ w t := (Real.rpow_nonneg K.pos.le _).trans (hf _)
  rw [abs_of_nonneg (mul_nonneg hp hz), ← mul_assoc] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hn.le hp).trans (h.2.1 _)) hz)

lemma bonus (hu : ordinary.Dom u (w t)) : Ev (‖u‖ ≤ W t) := by
  simpa using d.bonus_prod (z := 1) (u := u) (t := t) (by simpa) (by evt []; norm_num)

end Amplitude

/-! ## First-order smallness, Hessian budget -/

structure Carving (j : Job c) (v : j.Venue) (K : Scale) (a p : ℋ (Play c))
    (η : ℝ) (r : Rim) (f e : ℋ TenF) (w W : ℋ (ℝ → ℝ)) : Prop
    extends Quilt j v K a p η r f e, Amplitude j K p r e w W where
  ord : 8 ≤ j.order

namespace Carving

variable (h : Carving j v K a p η r f e w W)
include h

/-- Inside rim, combine cavity gain with whatever estimates we have
from `Companion` on the wedge (in lab, sampled via `phi` from fixed wedge). -/
lemma slow (hx : Ev (x ∈ r.enclosed)) {y : ℋ (X 4)} (hy : Ev (p.phi y = x))
    {n : ℕ} {b : ℝ} (hn : n ≤ mid c - 1) (hb : -2.25 ≤ b)
    (wedge : Ev (y ∈ j.D.wedge) → K.g.Sym n (p.g - j.base.g) (p.phi y) 1 (K.val^b)) :
    Slow K b n (gi-gi0) x := by
  by_cases hd : Ev (x ∈ p.domain)
  · have hw : Ev (y ∈ j.D.wedge) := by
      evt [h.psi_domain hd, h.audit, hy] with hx a hy
      rwa [← hy, a.psi_phi] at hx
    have hc : Ev (x ∈ r.core) := by evt [hx]; exact h.good.enclosed_core hx
    have hj : Ev (JEq x n (p.g-gi0) (gi-gi0)) := by
      evt [hx, h.seam, h.fits hc hd] with hx s hf
      apply JEq.lower _ (show (n:ℕ∞) ≤ mid c by norm_cast; omega)
      exact (hf.symm.trans (JEq.of_eq hf.left (s.enclosed hx).symm)).sub
        (.refl (h.deck.good.mid _ _ hx.1))
    exact (Slow.of_sym ((wedge hw).along_move hy)).jeq hj
  · refine ((h.cavity (Ev.and hx (Ev.not_iff.mpr hd))).lower hn).mono ?_
    rwa [reserve, ite_eq_right (by have := h.ord; omega)]

lemma first (i : Side) (hx : Ev (x ∈ tube 1)) :
    Slow K (-0.1) 1 (allg i - g0 i) x := by
  cases i with
  | outer => exact h.outer hx
  | inner =>
    rcases Quilt.split (r := r) hx with hen|hf
    · have hy : Ev (p.phi (p.psi x) = x) := by evt [h.audit] with a; exact a.phi_psi x
      apply h.slow hen hy (by budget c []) (by norm_num)
      exact fun hw => (h.companion.carve_duo hw h.ord (by budget c [])).2.mono
        (by dominance only [h.ord])
    · exact h.fore hf

omit [c.Ready] in
lemma second_of {f g : ℋ TenF}
    (hd : Slow K (-0.1) 1 (f-g) x)
    (hs : Ev (CAt 2 f x ∧ CAt 2 g x ∧ dist (hes4 f x) (hes4 g x) ≤ w t)) :
    ordinary.Sym 2 (f-g) x 1 (w t) := by
  refine .along_mk (.of_ev ?_) (fun l hl => ?_)
  · evt [hs]; exact hs.1.sub hs.2.1
  by_cases low : l.length ≤ 1
  · exact h.dominate (by norm_num : (-0.1:ℝ) < _) (hd.bd l low)
  obtain ⟨i, j, rfl⟩ : ∃ i j, l = [i, j] := List.length_eq_two.mp (by norm_cast at hl; omega)
  apply Gauge.Dom.of_le
  evt [hs]
  rw [show pds [i, j] (f-g) x = _ from pds_sub [i, j] hs.1 hs.2.1]
  have b := norm_le_pi_norm (hes4 f x - hes4 g x) i
  have a := norm_le_pi_norm ((hes4 f x - hes4 g x) i) j
  rw [dist_eq_norm] at hs
  exact ((a.trans b).trans hs.2.2).trans (le_abs_self _)

lemma ext_two (hx : Ev (x ∈ tube r.R))
    (hd : Ev (dist (hes4 e x) (hes4 gm x) ≤ w t)) :
    ordinary.Sym 2 (e - gm) x 1 (w t) := by
  apply h.second_of (h.add_small hx)
  evt [hx, hd, h.annex] with hx hd a
  exact ⟨(a.reg _ hx).lower (by budget c []),
    (h.atlas.g_reg _ (le_trans hx h.good.buffer.le)).lower (by budget c []), hd⟩

lemma fore_two (hx : Ev (x ∈ r.fore)) : ordinary.Sym 2 (gi-gi0) x 1 (w (x 0)) := by
  refine h.sym_fore (by budget c []) hx fun hy => h.ext_two hy ?_
  evt [h.signal, hx, hy] with s hx hy
  have b := s.skirt _ hy (h.good.out_skirt hx).1
  have he : r.back (r.out x) = x := (h.good.back_out _ (h.good.fore_near hx)).eq_of_nhds
  rwa [he] at b

lemma inner_two (hx : Ev (x ∈ tube 1)) : ordinary.Sym 2 (gi-gi0) x 1 (w (x 0)) := by
  rcases Quilt.split (r := r) hx with hen | hfr
  · by_cases hd : Ev (x ∈ p.domain)
    · apply h.second_of (h.first _ hx)
      evt [hd, h.jeq_domain (show 2 ≤ _ from by budget c []), h.signal,
        h.reg0 (i := .inner) hx (show 2 ≤ _ from by budget c [])] with hd hj s rg
      refine ⟨(hj _ hd).left, rg, ?_⟩
      have he : hes4 gi x = hes4 p.g x := by
        funext i j; exact (hj _ hd).jets [i, j] (by norm_num)
      rw [he]
      exact s.wedge _ hd
    · have hc := h.cavity (Ev.and hen (Ev.not_iff.mpr hd))
      have b := hc.lower (show 2 ≤ _ from by budget c [])
      exact .along_mk (.of_ev b.reg) fun l hl =>
        h.dominate (by unfold reserve; split <;> norm_num) (b.bd l (by exact_mod_cast hl))
  · exact h.fore_two hfr

lemma second (i : Side) (hx : Ev (x ∈ tube 1)) : ordinary.Sym 2 (allg i-g0 i) x 1 (w (x 0)) := by
  cases i with
  | inner => exact h.inner_two hx
  | outer =>
    refine h.sym_outer (by budget c []) hx fun hy => h.ext_two hy ?_
    evt [hy, h.signal] with hy s
    exact s.ext _ hy

lemma budget_all (i : Side) :
    Ev (∀ x ∈ tube 1, dist (tape 2 (tensor (allg i)) x) (tape 2 (tensor (g0 i)) x) ≤ W (x 0)) := by
  simp only [dist_eq_norm, Ev.forall_imp]
  intro x hx
  apply h.bonus ((sym_tensor (h.second i hx)).tape_difference ?_)
  evt [h.reg0 (i := i) (k := 2) hx (by budget c [])] with hc
  exact hc.tensor

lemma glimpse (i : Side) (hx : Ev (x ∈ tube 1)) {y} (hc : Cv x y) :
    CvJet 1 (allg i) x (g0 i) y := by
  have hy := hc.mem_closed (tube_closed 1) hx
  exact (h.first i hx).cv (by norm_num) hc ((h.deck.good.mid i y hy).lower (by budget c []))

lemma mild : Stock.Mild j.root.toBackground allg := by
  constructor
  · exact fun _ hx _ => h.glimpse _ hx
  · intro i ε hε
    evt [h.pay hε, h.budget_all i] with p b
    exact ⟨W, p.1, p.2.1, p.2.2, b⟩

end Carving

/-! ## Sharper estimates after alignment

Through two derivatives: budget uniformly (`broad`), and half-power
(`frost`) on infinitesimal scales (`fine`). On the even smaller `micro`
scale we have many more derivatives at this same cost. -/

/-- Half-power scale used on a small patch at the ray. -/
def frost (K : Scale) [Cur] := K.val ^ (-0.5:ℝ)

lemma frost_bd : K.Bd (-0.5) (frost K) := by
  apply Scale.Bd.of_le
  evt []; simp [frost, abs_of_pos (Real.rpow_pos_of_pos K.pos (-0.5:ℝ))]

lemma into_frost {E : Type} [Norm E] {u : ℋ E} {b : ℝ} (h : K.Bd b u) (hb : b < -0.5) :
    ordinary.Dom u (frost K) := by
  apply Gauge.Dom.of_le
  evt [h _ hb] with b
  exact b.trans (le_abs_self _)

namespace Carving
variable (h : Carving j v K a p η r f e w W)
include h

local notation "w₀" => (watch c : ℕ∞)

lemma frost_chart (x : ℋ (X 4)) : ordinary.Sym w₀ (p.phi - j.base.phi) x 1 (frost K) := by
  have s := h.companion.sym_phi x
  refine .along_mk s.uc fun l hl => into_frost (drift_pds s l hl) ?_
  unfold gain
  price only [h.ord]

lemma base_metric (hx : Ev (x ∈ tube 1)) : ordinary.Sym w₀ gi0 x 1 1 :=
  (PeriodCompact.tube h.atlas.pos 1).sym (h.deck.good.bg.geometry.periodic _)
    ((h.deck.good.mid _).lower (by budget c [])) hx

omit [c.Ready] in
lemma inside (hx : Ev (x ∈ tube 1)) : Ev (p.phi x ∈ tube 1) := by
  evt [h.audit, hx] with a hx; exact (a.phi_tube (by norm_num)).mpr hx

/-- Align and compare: the difference of the charts is small (`frost`).
Thus in composing the metrics with charts, the main cost is that of
the difference of the metrics (`hd`, at the common lab point). -/
lemma aligned {s : ℋ ℝ} {k : ℕ∞} (hk : k+1 ≤ w₀)
    (hx : Ev (x ∈ tube 1)) (hs : ordinary.Dom (frost K) s)
    (hd : ordinary.Sym k (gi-gi0) (p.phi x) 1 s) :
    ordinary.Sym k (pullTen p.phi gi - pullTen j.base.phi gi0) x 1 s := by
  have hk' : k ≤ w₀ := le_trans le_self_add hk
  have dif := h.frost_chart x
  have a : ordinary.Drift w₀ j.base.phi x 1 1 := (h.toPresented.base_ordinary x).lower le_top
  have b : ordinary.Drift w₀ p.phi x 1 1 := by
    have s := (frost_bd (K := K)).cv_of_neg (by norm_num)
    simpa only [Pi.sub_apply, sub_add_cancel] using (dif.drift.mono s.dom).add a
  have hy := h.inside hx
  have hz : Ev (j.base.phi x ∈ tube 1) := by
    evt [hx]; exact (h.chart.phi_tube (by norm_num)).mpr hx
  have older := ((h.base_metric hz).comp a.fits_one).lower hk'
  refine Gauge.Sym.along_pull_sub ?_ older b a dif.drift hk (by simpa)
  have sh : ordinary.Sym k (fun z => gi0 (p.phi z) - gi0 (j.base.phi z)) x 1 (frost K) := by
    refine Gauge.Sym.comp_sub_one (dif.lower hk') (b.lower hk') (a.lower hk') ?_
    intro t ht
    apply Gauge.Sym.drift
    apply Gauge.Sym.lower (k := w₀) _ hk
    apply h.base_metric
    evt [hy, hz, ht]; exact (tube_convex 1).segment_subset hz hy ht
  exact Gauge.Sym.along_trans (f' := gi0 ∘ p.phi)
    (hd.comp (b.lower hk').fits_one) (sh.mono hs)

end Carving

variable {m : ℋ Mark} {H : ℋ (Side → Horizon)} {z : ℋ (X 3)}
local notation "S" => (r.station j.root p f e H m)
local notation "new" => (Station.softG S)
local notation "old" => (Station.softG j.root)

/-- Glass centered on axis: offset → aligned position. -/
def glass (t : ℝ) (y : X 3) := X.cons t (focus + y)

lemma glass_drift {k : ℕ∞} : ordinary.Drift k (glass t) z 1 1 := by
  exact ((Gauge.Drift.const t).prodMk ((Gauge.Drift.const focus).add .id)).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

lemma glass_tube (hz : Ev (‖z‖ ≤ 0.01)) : Ev (glass t z ∈ tube 1) := by
  evt [hz]
  refine (near_axis ?_).le
  simpa [glass] using hz.trans_lt (by norm_num : (0.01:ℝ) < 0.04)

omit [c.Ready] in
lemma glass_soft (s : Station c) (t : ℝ) :
    s.softG t = tensor (pullTen s.orbit.phi s.orbit.g) ∘ glass t := by
  funext z
  exact (tensor_pullTen _ _ (glass t z)).symm

namespace Carving
variable (h : Carving j v K a p η r f e w W)
include h

lemma magnify {s : ℋ ℝ} {k : ℕ∞} (hk : k+1 ≤ watch c)
    (hz : Ev (‖z‖ ≤ 0.01)) (hs : ordinary.Dom (frost K) s)
    (hd : ordinary.Sym k (gi-gi0) (p.phi (glass t z)) 1 s) :
    ordinary.Sym k (new t - old t) z 1 s := by
  simp only [glass_soft]
  exact (sym_tensor (h.aligned hk (glass_tube hz) hs hd)).comp glass_drift.fits_one

lemma broad (hz : Ev (‖z‖ ≤ 0.01)) :
    ordinary.Sym 2 (new t - old t) z 1 (w t) := by
  apply h.magnify (by budget c []) hz (h.dominate (by norm_num) frost_bd)
  simpa [Play.phi, Source.chart, glass] using h.inner_two (h.inside (glass_tube (t := t) hz))

omit h [c.Ready] in
lemma bitz (hz : Cv z 0) : Ev (‖z‖ ≤ 0.01) :=
  hz.ev (continuous_norm.continuousAt (ge_mem_nhds (by norm_num)))

/-- Close to axis so don't meet rim (by separation from base mark). -/
lemma quiet (hz : Cv z 0) : Ev (p.phi (glass t z) ∈ r.enclosed) := by
  rcases Quilt.split (r := r) (h.inside (glass_tube (t := t) (bitz hz))) with he|hf
  · exact he
  have hn : Ev (p.phi (glass t z) ∈ r.near) := by evt [hf]; exact h.good.fore_near hf
  obtain ⟨d, hd, ha⟩ := h.separated h.atlas hn
  evt [ha, h.audit, hz.ev (Metric.ball_mem_nhds _ hd)] with ha a hz
  exfalso
  rw [a.psi_phi] at ha
  have b := ha _ (h.deck.good.gap_ray t).le
  change d ≤ dist ((X.consEquiv 3) (t, focus+z)) ((X.consEquiv 3) (t, focus)) at b
  rw [(X.consEquiv 3).isometry.dist_eq, Prod.dist_eq] at b
  simp only [dist_self, dist_eq_norm, add_sub_cancel_left, max_eq_right (norm_nonneg _)] at b
  exact b.not_gt (by simpa [Metric.mem_ball] using hz)

def micro (K : Scale) (c : Source.Config) [Cur] : ℝ := K.val ^ (-1/(20*c.N:ℝ))

lemma fine (hz : Cv z 0) {n : ℕ}
    (hn : n ≤ 2 ∨ (n ≤ 4*c.N+10 ∧ Ev (‖z‖ ≤ micro K c))) :
    ordinary.Sym n (new t - old t) z 1 (frost K) := by
  let y : ℋ (X 4) := glass t z
  let x : ℋ (X 4) := p.phi y
  have hn' : n ≤ 4*c.N+10 := hn.elim (fun _ => by omega) And.left
  apply h.magnify (by budget c [hn']) (bitz hz) (by dominance)
  suffices hs : Slow K (-1) n (gi-gi0) x by
    exact .along_mk (.of_ev hs.reg) fun l hl =>
      into_frost (hs.bd l (by exact_mod_cast hl)) (by norm_num)
  apply h.slow (y := y) (h.quiet hz) (by evt []; rfl) (by budget c [hn']) (by norm_num)
  intro hw
  have rel [Cur] : j.D.rel y = z := by simp [Wedge.Drum.rel, y, glass, h.sound.center]
  rcases hn with hn | ⟨hn, hb⟩
  · have away := h.toPresented.source_away (x := y) (by simp only [rel]; exact hz)
    exact (h.companion.away_duo hw away (by budget c [hn])).2.mono
      (by unfold Presented.charge; dominance only [h.ord, hn])
  · exact (h.companion.micro_duo hw (by simp only [rel]; exact .of_le hb) hn).2.mono
      (by dominance only [h.ord])

/-! ## Weighted Hessian estimate

After Taylor subtraction, get the desired power gain on micro scale.
Beyond, but still infinitesimal, the stronger estimate with frost
(even before subtraction) already pays the power gain.
On fixed scales we don't need any gain.
-/

local notation "degree" => (4*c.N+2)

lemma old_degree (hz : Ev (‖z‖ ≤ 0.01)) : Ev (CAt (degree:ℕ) (old t) z) := by
  evt [glass_tube (t := t) hz] with hx
  have hy := (h.chart.phi_tube (by norm_num)).mpr hx
  rw [glass_soft]
  refine ContDiffAt.comp _ ?_ (by unfold glass; fun_prop)
  exact (cAt_pullTen ((h.chart.phi_reg _).lower (by budget c []))
    ((h.deck.good.mid _ _ hy).lower (by budget c []))).tensor

lemma minute (hz : Ev (‖z‖ ≤ micro K c)) :
    ordinary.Sym (degree:ℕ) (new t - old t) z 1 (frost K) := by
  have hN : 0 < (c.N:ℝ) := by budget c []
  have hc := (Scale.Bd.of_le hz).cv_of_neg (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  exact h.fine hc (.inr ⟨by omega, hz⟩)

lemma jet_frost : ordinary.Dom ((S).softJet t - j.root.softJet t) (frost K) :=
  (h.minute (by evt []; rw [norm_zero]; exact Real.rpow_nonneg K.pos.le _)).tape_difference
    (h.old_degree (bitz cv_const))

lemma beyond (hz : Ev (micro K c < ‖z‖)) :
    ordinary.Dom (frost K) (w t * ‖z‖ ^ (3*c.N)) := by
  have hN : 0 < (c.N:ℝ) := by budget c []
  apply Gauge.Dom.of_le
  evt [hz, h.floor] with hz hf
  have hp : 0 ≤ micro K c := Real.rpow_nonneg K.pos.le _
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ frost K from Real.rpow_nonneg K.pos.le _)]
  calc
    _ ≤ K.val ^ (-0.03:ℝ) * micro K c ^ (3*c.N) := by
      unfold frost micro
      rw [← Real.rpow_mul_natCast K.pos.le, ← Real.rpow_add K.pos]
      apply Real.rpow_le_rpow_of_exponent_le K.one_lt.le
      push_cast
      field_simp
      price
    _ ≤ _ := le_trans (mul_le_mul
      (hf t) (pow_le_pow_left₀ hp hz.le _) (pow_nonneg hp _)
      ((Real.rpow_nonneg K.pos.le _).trans (hf _))) (le_abs_self _)

lemma error (hz : Ev (‖z‖ ≤ 0.01)) :
    ordinary.Sym 2 ((S).softRem t - j.root.softRem t) z 1 (w t * ‖z‖ ^ (3*c.N)) := by
  have b := h.dominate (t := t) (by norm_num) frost_bd
  by_cases hc : Cv z 0
  · by_cases hm : Ev (‖z‖ ≤ micro K c)
    · apply rem_gain hz (h.old_degree (bitz cv_const))
      intro y hy
      exact (h.minute (by evt [hy, hm]; exact hy.trans hm)).mono b
    · have stronger := h.beyond (z := z) (t := t)
        (by evt [Ev.not_iff.mpr hm] with h; exact not_le.mp h)
      exact (rem_pointwise hz h.jet_frost (h.fine (n := 2) hc (.inl le_rfl))).mono stronger
  · apply (rem_pointwise hz (h.jet_frost.trans b) (h.broad hz)).mono
    rw [cv_zero_iff, not_not] at hc
    simpa using (Gauge.Dom.refl (a := w t)).mul (hc.pow (3*c.N))

lemma HessNear : Ev (Station.HessNear W j.root S) := by
  have b : Ev (∀ t z, ‖z‖ ≤ 0.01 →
      dist (tape 2 (j.root.softRem t) z) (tape 2 ((S).softRem t) z) ≤ W t * ‖z‖^(3*c.N)) := by
    simp only [Ev.forall_iff, Ev.imp_iff, dist_eq_norm']
    intro t z hz
    apply h.bonus_prod ((h.error hz).tape_difference ?_) (by evt []; positivity)
    evt [h.old_degree (t := t) hz] with hc
    exact (hc.lower (by norm_cast; omega)).sub (Tape.cAt_eval _ _)
  evt [b, h.budget_all .inner, h.budget_all .outer] with b i o
  refine ⟨?_, b⟩
  intro s x hx
  rw [dist_comm]
  cases s
  · exact i _ hx
  · exact o _ hx

lemma jet {ε : ℝ} (he : 0 < ε) :
    Ev (∀ t, dist (j.root.softJet t) ((S).softJet t) ≤ ε) := by
  apply Ev.forall_iff.mpr
  intro t
  have c := (h.jet_frost (m := m) (H := H) (t := t)).cv_zero
    (Scale.Bd.cv_of_neg frost_bd (by norm_num))
  simp only [dist_eq_norm']
  exact c.norm (ge_mem_nhds (by simpa))

end Carving

/-! ## Remaining soft comparisons and assembly -/

variable {ε : ℝ}

namespace Restored

variable (s : Restored j v K a p η r f e m H)
include s

omit [c.Ready] in
lemma soft_horizon (he : 0 < ε) (i : Side) :
    Ev (∀ x, rad x ∈ Icc 0.1 1 → dist (tape 1 (j.root.H i) x) (tape 1 (H i) x) ≤ ε) := by
  apply (Rim.ann_periodCompact 0.1 1 s.atlas.pos).uniform_tape he
  · exact s.deck.good.bg.geometry.geo.horPeriodic i
  · evt [s.bg] with b; exact b.geometry.geo.horPeriodic i
  · exact fun x _ y hy hc => s.cv _ x y hc (lt_of_lt_of_le (by norm_num) hy.1)

end Restored

lemma per_tensor {g : TenF} {L : ℝ} (hp : Periodic g L) : Periodic (tensor g) L :=
  fun x => congrArg (unpackLM ℝ) (hp x)

lemma CvJet_tensor {n : ℕ∞} {g : TenF} {y} (h : CvJet n f x g y) :
    CvJet n (tensor f) x (tensor g) y :=
  h.clm (unpackLM ℝ).toContinuousLinearMap

namespace Carving
open StableAttractors.Extensions
variable (h : Carving j v K a p η r f e w W)
include h

lemma metric (he : 0 < ε) (i : Side) :
    Ev (∀ x ∈ tube 1, dist (tape 1 (tensor (g0 i)) x) (tape 1 (tensor (allg i)) x) ≤ ε) := by
  apply (PeriodCompact.tube h.atlas.pos 1).uniform_tape he
    (per_tensor (h.deck.good.bg.geometry.periodic i))
  · evt [h.seam] with s; exact per_tensor (s.gluePeriodic _)
  · exact fun _ hx _ _ hc => CvJet_tensor (h.glimpse i hx hc)

lemma ray_close (he : 0 < ε) :
    Ev (∀ t, dist (tape 15 (tensor gi0) (j.base.ray t)) (tape 15 (tensor gi) (p.ray t)) ≤ ε) := by
  apply Ev.forall_iff.mpr
  intro t
  obtain ⟨m, u, hc⟩ := slip_time_cv h.atlas.pos t
  have q := CvJet_tensor (h.ray_jet hc)
  have r : Cv (j.base.ray (t + m*j.root.L)) (j.base.ray u) :=
    Cv.post (hc.xcons tendsto_const_nhds) (h.chart.phi_reg _).continuousAt
  have hp := per_tensor (h.deck.good.bg.geometry.periodic .inner)
  have a := (CvJet.periodic_iff (Ev.all (hp.int_mul m))
    (.all (h.chart.ray_shift m t).symm)).mpr (CvJet.fixed q.reg r)
  refine a.tape_dist_le ((CvJet.periodic_iff (d := X.cons (m*j.root.L) 0) ?_ ?_).mpr q) he
  · exact h.seam.mono fun s => (per_tensor (s.gluePeriodic _)).int_mul m
  · evt [h.audit] with ha
    exact ha.period ▸ (ha.ray_shift _ _).symm

lemma frame_close (he : 0 < ε) :
    Ev (∀ t, dist (tape 5 j.root.frame t) (tape 5 p.frame t) ≤ ε) := by
  apply Ev.forall_iff.mpr
  intro t
  have hs := (h.companion.sym_slots t).clm (ContinuousLinearMap.fst ℝ _ _)
  have hh : K.g.Sym (5:ℕ) (p.frame-j.root.frame) t 1 (j.drift K.val) :=
    hs.lower (by budget c [])
  have rg : Ev (CAt (5:ℕ) j.root.frame t) := by
    evt []
    exact ((h.deck.good.solves.reg.slots t trivial).lower (by budget c [])).fst
  have ht : K.Bd (-gain j) (tape 5 p.frame t - tape 5 j.root.frame t) := by
    have := hh.tape_difference rg
    simp only [Job.drift, Focus.a] at this
    unfold gain
    dominance
  have c := ht.cv_of_neg (by unfold gain; price)
  simp only [dist_eq_norm']
  exact c.norm (ge_mem_nhds (by simpa))

lemma soft (s : Restored j v K a p η r f e m H) (he : 0 < ε) :
    Ev (j.root.soft ε S) := by
  evt [s.mark, h.frame_close he, h.metric he .inner, h.metric he .outer,
    s.soft_horizon he .inner, s.soft_horizon he .outer, h.jet (m := m) (H := H) he,
    h.ray_close he, h.pay he, h.HessNear (m := m) (H := H)] with ma fr i o hi ho je ry pay hs
  refine ⟨he.le, ma.2.symm, fr, ?_, ?_, je, ry, W, pay.1, pay.2.1, pay.2.2, hs⟩
  · rintro (_|_); exact i; exact o
  · rintro (_|_); exact hi; exact ho

end Carving

/-- Complete the Carve reduction on a filled collar. -/
public lemma Patch.game (r0 : r.Rigged j.root)
    (h : Patch j v K a p η r f) (ord : 8 ≤ j.order) : Game j K p := by
  refine ⟨η, r, f, ?_, ?_⟩
  · have : reserve j = 2.25 := ite_eq_right (by omega)
    rw [← this]; exact h.prepare r0
  intro e ad soft
  obtain ⟨w, W, sig⟩ := soft.amplitude (K := K)
  have ca : Carving j v K a p η r f e w W := ⟨⟨h, ad⟩, sig, ord⟩
  obtain ⟨m, H, s⟩ := ca.restore (.inl ca.mild)
  exact ⟨_, s.result, fun _ => ca.soft s⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
