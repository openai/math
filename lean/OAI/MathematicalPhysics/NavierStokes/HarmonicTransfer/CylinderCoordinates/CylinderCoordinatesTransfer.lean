module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderCoordinates.Recipe
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Probe
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Recorder

/-!
# Probe transformation

At the seam, a test of a Long coefficient, made with house costs
in the Pre frame, satisfies the Long memory probe rules after
translation by U and a small regular displacement. The branch
shift and its jets are smaller even than the finest carrier scale,
so we may demodulate in either frame.
The displacement may itself be specified on the probe.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.CylinderCoordinates
open Analysis.AsymptoticField ThroughLayer Set Filter Topology Packet
open scoped FastPack CylinderEvolution.FastFlight FastHandoff

variable [Scale]

open FocusingFixedPoint Memory

section

abbrev small := scalePowerNorm (-0.00002)

/-- The region for estimating differences (may be larger than the
region needed for exact matching). -/
structure Quay (x : TZYQ) : Prop extends Patch x.1.1 where
  dom : x ∈ slab.qSlab.dom

variable {x : TZYQ}

abbrev Probe [Layout] [LayoutBounds] (b i) (x)
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] :=
  @Chart.Probe _ E E₀ _ _ _ chart (Itin.cyl b i) x

abbrev site (b : Block) (i : Strip) (x : TZYQ) (d : 𝓡) : CylinderEvolution.Site :=
  ⟨b, i, (via x d).1.1, x.1.2, x.2⟩

namespace Quay
variable (h : Quay x)
include h

theorem eventually : ∀ᶠ y in 𝓝 x, Quay y := by
  have hc : ContinuousAt (fun y => lab y.1.1) x :=
    regular_lab.atPoint.diff.continuousAt.comp continuous_fst.fst.continuousAt
  filter_upwards [slab.qSlab.isOpen.mem_nhds h.dom,
    continuous_fst.fst.fst.continuousAt.eventually h.seam.eventually,
    hc (Metric.ball_mem_nhds _ (by tfast : 0 < limit))] with y hy sy hd
  exact ⟨⟨sy, um_pass ((dist_eq_norm ..).symm.trans_le hd.le) h.near⟩, hy⟩

theorem q : x.2 ∈ qBand.dom := h.dom.2
theorem norm : ‖x.1.1.1‖ = ‖Dawn‖ := h.seam.norm h.dom.1.1.1

variable [Params] [FarApart]

theorem mem (d) : via x d ∈ CylinderEvolution.win.slab.qSlab.dom :=
  via_mem h.dom h.seam _

theorem valid (b i d) : (site b i x d).Valid :=
  ⟨(h.mem d).1.1, h.mem d⟩

variable [Layout] [LayoutBounds]
variable (b : Block) (i : Strip)
local notation "a" => Itin.cyl b i
local notation "l" => Itin.lab b i

omit h [Params] [FarApart] in
theorem A (x d) : (l).A (via x d) = (a).A x + d := by
  simp only [Atlas.A, via, lab, Itin.lab_v, Itin.cyl_v]
  ring

variable [EmissionCurve] [EmissionCurve.Props]

-- First compare geometry under the shift (Cool width, Hot labels).
section Point
variable {d : 𝓡} (hd : ‖d‖ ≤ small)
include hd

theorem residue : CylinderEvolution.chart.bar ((l).A (via x d)) = (l).A (via x d) := by
  have e₁ : ‖(l).A (via x d)‖ ≤ limit :=
    um_sub (um_add h.near (hd.trans (by tfast))) (by
      change ‖x.1.1.1 * (l).v x.2‖ ≤ _
      rw [norm_mul, h.norm]
      exact (mul_le_mul_of_nonneg_left ((l).speed _ h.q) (norm_nonneg _)).trans (by tfast))
  have e₂ : limit < ‖EmissionCurve.per / 2‖ := by rw [norm_div, EmissionCurve.norm_per]; tfast
  have e₃ := col_abs_lt (half_pos EmissionCurve.per_pos).le (e₁.trans_lt e₂)
  exact cbar_of_mem ⟨(abs_lt.mp e₃).1.le, (abs_lt.mp e₃).2⟩

theorem branch (y e) :
    CylinderEvolution.chart.branch l (via x d) (via y e) = chart.branch a x y + e * y.2⁻¹ := by
  rw [chart_branch, Chart.branch, h.residue b i hd, sub_self, add_zero, A,
    add_div, div_eq_mul_inv e]
  rfl

theorem phase :
    ‖CylinderEvolution.chart.b l (via x d) - chart.b a x‖ ≤ small := by
  rw [← Chart.branch_self, h.branch b i hd, Chart.branch_self, add_sub_cancel_left,
    norm_mul, norm_inv, norm_of_mem_qBand h.q, inv_one, mul_one]
  exact hd

theorem hot : CylinderEvolution.chart.Hot l (via x d) ↔ chart.Hot a x :=
  and_congr Iff.rfl (Itin.heat_iff (by simp [via]) ((h.phase b i hd).trans_lt (by tfast)))

theorem weight :
    (CylinderEvolution.chart.key l (via x d)).weight = (chart.key a x).weight := by
  by_cases k : chart.Hot a x
  · rw [chart.weight_hot _ k, CylinderEvolution.chart.weight_hot _ ((h.hot b i hd).mpr k)]
    exact Itin.weight_eq (by simpa [via] using inv_nonneg.mpr (norm_nonneg K))
      ((h.phase b i hd).trans_lt (by rw [Time.norm_rise]; tfast))
  · rw [chart.weight_cool _ k, CylinderEvolution.chart.weight_cool _ (mt (h.hot b i hd).mp k)]

theorem width :
    chart.width a x ≤ CylinderEvolution.chart.width l (via x d) := by
  refine max_le (CylinderEvolution.chart.length_le_width l _) ?_
  rw [chart_bar, ← sub_eq_iff_eq_add.mpr (A b i x d), ← h.residue b i hd]
  exact um_sub (le_max_right ..)
    (hd.trans
      ((by tfast : small ≤ ‖emissionTimescale‖).trans (CylinderEvolution.chart.emissionTimescale_le_width _ _)))

end Point

-- Now test an arbitrary probe. In hot regions the branch offset
-- is small in joint jets, so `transfer` can include the
-- demodulation at unit cost.
variable {b i}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {R : Set E} {g : E → TZYQ} {u : E} (hg : Probe b i x R g u)
include hg

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
theorem sqr : PositiveOrderJetBound R (fun y => (g y).1.1) u dir := by
  rw [← pre_dir h.norm]
  exact hg.map.fst.fst

omit [FarApart] in
theorem probe_err : JetBound R (fun y => err (g y).1.1) u tiny :=
  (smooth_err.jet _).comp (h.sqr hg)

variable {d : E → 𝓡} (hd : JetBound R d u small)
include hd

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
theorem quotient : JetBound R (fun y => d y * (g y).2⁻¹) u small :=
  hd.mul_one_right (hg.inv_q h.q)

theorem probe :
    CylinderEvolution.chart.Probe l (via x (d u)) R (fun y => via (g y) (d y)) u where
  hit := by rw [hg.hit]
  map := by
    rw [Chart.dirQ, Chart.dirY, long_dir (x := (via x (d u)).1.1) h.norm]
    have hxy := h.sqr hg
    have hlab := (lab_jet _ step_pos.le).comp hxy
    exact ((hxy.fst.prod (((hlab.add hd.toOffset).mono
      (max_le le_rfl (by tfast))).toMap)).prod hg.map.fst.snd).prod hg.map.snd
  cool hs hc := by
    have off := hg.cool hs (mt (h.hot b i hd.norm).mpr hc)
    refine ((off.add hd.toOffset).mono (max_le ?_ ?_)).congr
      (Eventually.of_forall fun _ => A b i _ _)
    · exact div_le_div_of_nonneg_right (h.width b i hd.norm) chart.B_pos.le
    · exact (by tfast : small ≤ ‖emissionTimescale‖ / ‖B‖).trans
        (div_le_div_of_nonneg_right
          (CylinderEvolution.chart.emissionTimescale_le_width _ _) (norm_nonneg _))
  hot hl :=
    (((hg.hot ((h.hot b i hd.norm).mp hl)).add (h.quotient hg hd).toOffset).mono
      (max_le le_rfl (by tfast))).congr (Eventually.of_forall fun _ => h.branch b i hd.norm _ _)

theorem phase_diff :
    CJetOffset R (fun y =>
      (CylinderEvolution.chart.key l (via x (d u))).phase (via (g y) (d y))
        - (chart.key a x).phase (g y)) u small := by
  by_cases k : chart.Hot a x
  · rw [chart.phase_hot _ k, CylinderEvolution.chart.phase_hot _ ((h.hot b i hd.norm).mpr k)]
    refine (h.quotient hg hd).toOffset.congr (Eventually.of_forall fun _ => ?_)
    beta_reduce
    rw [h.branch b i hd.norm, add_sub_cancel_left]
  · rw [chart.phase_cool _ k, CylinderEvolution.chart.phase_cool _ (mt (h.hot b i hd.norm).mp k)]
    exact (CJetOffset.const _).mono (by tfast)

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

theorem transfer (hR : 0 ∈ R) {f : CylinderEvolution.win.slab.Qpkt} {m}
    (hf : Pays (CylinderEvolution.chart.key l (via x (d u))) f m) (j) :
    JetBound R (fun y =>
      wave (-(Label.ω j * (memBox b i x).phase (g y))) * f j (via (g y) (d y)))
      u (m * (memBox b i x).weight.w j) := by
  rw [memBox, ← h.weight b i hd.norm]
  have hj := ((h.phase_diff hg hd).const_mul (Label.ω j)).wave
    ((mul_le_mul_of_nonneg_right (Label.norm_ω_le j) (by tfast)).trans (by tfast))
  refine ((hj.mul ((hf.sees j).probe hR (h.probe hg hd))).mono (one_mul _).le).congr
    (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [Key.dem, ← mul_assoc, ← wave_add, mul_sub, sub_add_eq_add_sub, add_neg_cancel, zero_sub]

end Quay

variable [Layout] [LayoutBounds]

abbrev waveAt (b i) (x) (j : Label) (y) :=
  wave (-(Label.ω j * (memBox b i x).phase y))

theorem pays_probe {b i} {f : Lanelet} {m}
    (hx : x ∈ slab.qSlab.dom)
    (h : ∀ j, ∀ {E : Type} {E₀ : ℕ → Type}
      [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
      [FiniteDimensional 𝓡 E] {R : Set E} {g : E → TZYQ} {u : E},
      0 ∈ R → Probe b i x R g u →
        JetBound R (fun y => waveAt b i x j (g y) * f j (g y)) u (m * (memBox b i x).weight.w j)) :
    Pays (memBox b i x) f m :=
  ⟨hx, fun j => .of_probe (((memBox b i x).reg_demFactor j).mul
    ((f j).reg.regAt (slab.qSlab.isOpen.mem_nhds hx))) (h j)⟩

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

/-- Typical usage: the shift is the rail/cylinder error itself.
Transfers a fee from Long to Pre, by the germ comparison
from `Ferries`. -/
theorem Quay.ferry_fee {f g b i w} (h : Quay x)
    (hf : Ferries f (g b i)) (hg : CylinderEvolution.Aboard CylinderEvolution.whole g w) :
    Pays (memBox b i x) f (w (site b i x (err x.1.1))) := by
  refine pays_probe h.dom ?_
  intro j _ _ _ _ _ _ _ R p u hR hp
  have hd := (h.probe_err hp).mono (by tfast : tiny ≤ small)
  rw [show err x.1.1 = err (p u).1.1 by rw [hp.hit]]
  refine (h.transfer hp hd hR (hg.pays (h.valid b i _)) j).congr ?_
  filter_upwards [hp.tendsto.eventually (hf.germ j h.dom h.seam)] with y hy
  rw [hy, overQ_eq]

theorem Quay.fee {g w} (h : Quay x)
    (hg : UpQ g) (hw : CylinderEvolution.Aboard CylinderEvolution.whole g w) (b i) :
    Pays (memBox b i x) (takeLane (takeQ g b i)) (w (site b i x (err x.1.1))) :=
  h.ferry_fee (hg.ferries b i) hw

end

/-! ## Surface and kinematic fees -/

theorem pays_zero {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {a : Tile X} {f : Packet a} {k : Key X} {m}
    (hx : k.x ∈ a.dom) (hm : 0 ≤ m) (h : ∀ᶠ y in 𝓝 k.x, ev y f = 0) :
    Pays k f m :=
  ((Pays.zero hx).mono hm).congr fun i => h.mono fun _ hy => DFunLike.congr_fun hy i

section Surface

theorem mask_plain {f : Sea} {m} (hr : IsSelfAdjoint f) (hm : 0 ≤ m)
    (hp : ∀ x ∈ slab.dom, Patch x → Pays (chart.box x) f m) :
    Notch.Plain (base mask * f) m := by
  refine ⟨(IsSelfAdjoint.mul smooth_mask.rep.real hr).star_eq, ?_⟩
  intro x hx
  by_cases h : Patch x
  · exact ((smooth_mask.pays_base hx h.seam).mul (hp _ hx h)).mono (one_mul _).le
  · refine pays_zero hx hm ?_
    filter_upwards [mask_zero h, slab.isOpen.mem_nhds hx] with y hy hdy
    rw [map_mul, smooth_mask.ev_base hdy, hy]
    simp

variable [Layout] [LayoutBounds] [Differential]

theorem mask_fee {f : Lanelet} {x b i m} (hx : x ∈ slab.qSlab.dom) (hm : 0 ≤ m)
    (hp : Quay x → Pays (memBox b i x) f m) :
    Pays (memBox b i x) (lane mask * f) m := by
  by_cases h : Patch x.1.1
  · exact ((smooth_mask.pays_lane hx h.seam _ _).mul (hp ⟨h, hx⟩)).mono (one_mul _).le
  · refine pays_zero hx hm ?_
    filter_upwards [continuous_fst.fst.continuousAt.eventually (mask_zero h),
      slab.qSlab.isOpen.mem_nhds hx] with y hy hdy
    rw [map_mul, ev_lane _ hdy, smooth_mask.ev_base hdy.1.1, hy]
    simp

variable [Capacity] [EmissionCurve] [Params] [EmissionCurve.Props]
  [FarApart] [CylinderEvolution.Route] [CylinderEvolution.Route.Law]

variable {n : Note}

omit [Differential] in
theorem pays_height (hn : n ∈ noteSet) {x} (hx : x ∈ slab.dom) (hs : Seam x.1) :
    Pays (chart.box x) (height n) (cost (-0.80)) := by
  have h := plain_take ((CylinderEvolution.orbit_good _ hn).film.height .outer) hx hs
  exact ((smooth_dr.pays_base hx hs).add h).mono (by
    rw [CylinderEvolution.decay, over, hs.norm hx.1]
    tfast)

variable [Nominal] (boost : Note → Bulk)

theorem splice_yD [FiberEquations.PagesTheory] [NomExtra] (hn : n ∈ noteSet) (g : nominal.Good) :
    Notch.Plain ((splice boost).yD n) (cost (-0.3)) := by
  refine mask_plain ((valid_diffY g).real hn) (by tfast) ?_
  intro x hx hp
  have h := pays_height hn hx hp.seam
  exact (((Smooth.const (2 : 𝓡)⁻¹).pays_base hx hp.seam).mul
    (((h.mul h).add (h.add h)).sub (NomExtra.oY_seam hx (hp.seam.norm hx.1)))).mono (by tfast)

omit [Differential] in
theorem splice_H (hn : n ∈ noteSet) (s) :
    Notch.Plain ((splice boost).H n s) (cost (-1.8)) := by
  refine mask_plain (pull_real _ (cargoSky hn s).φ.real) (by tfast) ?_
  intro x hx hp
  exact (high_take ((CylinderEvolution.orbit_good _ hn).air.size s).φ hx hp.seam).mono (by
    rw [CylinderEvolution.potential, CylinderEvolution.decay, over, hp.seam.norm hx.1]
    tfast)

omit [Differential] in
theorem splice_W (hn : n ∈ noteSet) (s) :
    Notch.Plain ((splice boost).W n s) (cost (-1.8)) := by
  refine mask_plain (pull_real _ (cargoSky hn s).r.real) (by tfast) ?_
  intro x hx hp
  exact (high_take ((CylinderEvolution.orbit_good _ hn).air.size s).r hx hp.seam).mono (by
    rw [CylinderEvolution.decay, over, hp.seam.norm hx.1]
    tfast)

end Surface

variable {x : TZYQ}

variable [Layout]

section
variable [Challenge] [WideOnly] [Vacuum] [KPop] [DPop] [PadPop]
  [Nominal] [NominalLaw]

theorem v0_apply (b i) (hx : x ∈ slab.qSlab.dom) :
    nominal.v0 b i 0 x = design b i x.2 := by
  rw [NominalLaw.spec.v0_apply b i hx, AxisymmetricTransport.rest, ite_eq_left WideOnly.eq]

theorem ferries_v0 [LayoutBounds] [Params] [FarApart] [EmissionCurve] (b i) :
    Ferries (nominal.v0 b i - lane drift) (CylinderEvolution.cruise b i) := by
  intro x hx hs
  rw [map_sub, (NominalLaw.law.single_v0 b i).sole.single, ev_single, v0_apply b i hx,
    ev_lane _ hx, (Smooth.const U).ev_base hx.1.1, overQ_eq, CylinderEvolution.cruise,
    Atlas.proto, ev_single, Atlas.protoFld_apply _ (via_mem hx hs _), Itin.lab_v,
    map_sub, Pack.single_sub]
  rfl

end

variable [LayoutBounds] [Params] [FarApart] [EmissionCurve]

namespace Quay

variable (h : Quay x)
include h

omit [Layout] [LayoutBounds] [Params] [FarApart] [EmissionCurve] in
theorem decay (b i d p) :
    CylinderEvolution.decay p (site b i x d).pos = ‖Dawn‖ ^ (-p) :=
  congrArg (· ^ (-p)) h.norm

omit [Params] [FarApart] [EmissionCurve] in
theorem pays_one (b i) : Pays (memBox b i x) (1 : Lanelet) 1 :=
  .one h.dom

variable [Capacity] [EmissionCurve.Props] [CylinderEvolution.Route]
  [Differential] [FiberEquations.PagesTheory] [CylinderEvolution.Route.Law]

variable {n : Note} (hn : n ∈ noteSet) (b : Block) (i : Strip)
include hn
local notation "box" => memBox b i x

theorem pays_radius : Pays box (radius n b i) 1 := by
  have turn := h.fee (cargo hn).h (CylinderEvolution.orbit_good _ hn).film.h b i
  exact (((h.pays_one b i).add (smooth_dr.pays_lane h.dom h.seam b i)).add turn).mono (by
    rw [h.decay]; tfast)

theorem pays_diffL : Pays box (diffL n b i) (scalePowerNorm (-0.0014)) := by
  have turn := h.fee (cargo hn).v (CylinderEvolution.orbit_good _ hn).film.v b i
  have rad := h.pays_radius hn b i
  refine ((rad.mul rad).mul turn).mono ?_
  rw [mul_one, one_mul, h.decay]
  exact (div_le_self (by tfast) (one_le_pow₀ (EmissionCurve.one_le_r _))).trans (by tfast)

theorem pays_diffX : Pays box (diffX n b i) (scalePowerNorm (-0.0003)) := by
  have turn := h.fee (cargo hn).wx (CylinderEvolution.orbit_good _ hn).film.wx b i
  exact (((h.pays_one b i).add (smooth_dzeta.pays_lane h.dom h.seam b i)).mul turn).mono (by
    rw [h.decay]; tfast)

theorem pays_diffA : Pays box (diffA n b i) (scalePowerNorm (-0.0003)) :=
  (h.ferry_fee (((cargo hn).wa.ferries b i).sub .one)
    (CylinderEvolution.orbit_good _ hn).film.wa).mono (by
    rw [h.decay]; tfast)

variable [Challenge] [WideOnly] [Vacuum] [KPop] [DPop] [PadPop]
  [Nominal] [NominalLaw] [NomExtra]

theorem pays_diffU : Pays box (diffU n b i) (scalePowerNorm (-0.0014)) := by
  have g := CylinderEvolution.orbit_good _ hn
  have hu := (cargo hn).u
  have light := CylinderEvolution.Balance.light (CylinderEvolution.launch_good _ hn) g
  have ride := h.fee hu (light.u.earn 0 (by simp)) b i
  have angle := (smooth_dzeta.pays_lane h.dom h.seam b i).mul ride
  have speed := h.ferry_fee ((hu.ferries b i).sub (ferries_v0 _ _)) g.film.u
  have defect := (NomExtra.u_seam b i h.dom h.norm).to_mem (Itin.cyl b i)
  -- Cylinder discrepancy = geometric correction + Rail speed discrepancy
  -- (from design speed) − nominal speed discrepancy (likewise).
  have p := (angle.add speed).sub defect
  rw [sub_sub_eq_add_sub _ (nominal.v0 b i), ← add_sub_assoc, sub_sub_sub_cancel_right, ← add_assoc,
    ← add_one_mul, add_comm (lane dzeta)] at p
  exact p.mono (by rw [h.decay]; tfast)

end Quay

end HarmonicTransfer.CylinderCoordinates

end

end OAI.MathematicalPhysics.NavierStokes
