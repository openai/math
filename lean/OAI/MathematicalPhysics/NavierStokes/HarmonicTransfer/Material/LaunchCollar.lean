module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Basics
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Report
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.ParticleEquationsAndPersistence
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Annals
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Witness
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Action
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Restore.PhysicalLayerRestore
import OAI.Analysis.AsymptoticField.KSet
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Hours
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousThroughLayerCoordinate
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Material.Launch

open Set Analysis.AsymptoticField ChamberSolution ThroughLayer

@[expose] public section

variable [Scale]

def edge : Set 𝓡 := Icc (wide.hi - 0.09 * eta) wide.hi

variable [Capacity] [Params] [Launch] [Report] [Annals]

/-- Final-era trial in slot units (the location of the slot origin
is not moving). -/
abbrev film (p : Prompt) := (Report.right p).promote

/-- Vacuum collar assertions. -/
class Collar [MovingLoop] [MovingLoop.Wind] : Prop where
  hi : palette.hi = wide.hi - 0.02 * eta
  level {a : 𝓡} : a ∈ Icc 1 8 →
    ∃ z ∈ edge ∩ Ioo palette.lo palette.hi, wide.hi - 0.08 * eta ≤ z ∧ palette.ρ z = a
  origin (p : Prompt) : chart p = fun x => (film p).Y ((seam, 0), x)
  azimuth {p : Prompt} : p.OK → ∀ x ∈ palette.slab,
    (((Annals.layer p).base seam).W (chart p x)) = ![-chart p x 1, chart p x 0, 0]
  path {p : Prompt} : p.OK → ∀ s ∈ second, ∀ x : AsymptoticVector3, x 2 ∈ edge →
    ∃ y, CTraj ((Annals.layer p).current (input p)) y (uIcc seam s) ∧
      y seam = (film p).Y ((seam, 0), x) ∧
      ∃ q : AsymptoticVector3, q 2 ∈ edge ∧ y s = (film p).Y ((s, 0), q)
  vacuum {p : Prompt} : p.OK → ∀ s ∈ second, ∀ x : AsymptoticVector3, x 2 ∈ edge →
    ((Annals.layer p).base s).ω ((film p).Y ((s, 0), x)) = 0

end

open Filter Topology PhysicalLayer
open scoped FastCol

/-! ## Through the slab -/

section Stencil
variable [Scale]

def left (z : 𝓡) := z / eta
def right (z : 𝓡) := (wide.hi - z) / eta

/-- Closed sub-interval with an equal margin on both shores,
in repeat units. -/
def run (d : 𝓡) := Icc (d * eta) (wide.hi - d * eta)

theorem thin : eta ≤ wide.hi := StripGridPoint.eta_le_width.trans StripGridPoint.width_end

theorem run_zero : run 0 = Icc 0 wide.hi := by simp [run]

theorem run_antitone : Antitone run :=
  fun _ _ h =>
    have := mul_le_mul_of_nonneg_right h StripGridPoint.eta_pos.le
    Icc_subset_Icc this (sub_le_sub_left this _)

theorem run_inside {d : 𝓡} (hd : 0 ≤ d) : run d ⊆ Icc 0 wide.hi :=
  run_zero ▸ run_antitone hd

theorem run_mem {d z : 𝓡} : z ∈ run d ↔ d ≤ left z ∧ d ≤ right z := by
  rw [left, right, le_div_iff₀ StripGridPoint.eta_pos, le_div_iff₀ StripGridPoint.eta_pos, le_sub_comm]
  rfl

theorem room {d : 𝓡} (h : d + d ≤ 1) : d * eta ≤ wide.hi - d * eta := by
  rw [le_sub_iff_add_le, ← add_mul]
  exact (mul_le_of_le_one_left StripGridPoint.eta_pos.le h).trans thin

theorem deep_level : 0.10 * eta ∈ run 0.10 := ⟨le_rfl, room (by norm_num)⟩

theorem shore_pin (p : StripGridPoint) (hs : shore p.block p.strip) :
    p = StripGridPoint.first ∨ p = StripGridPoint.last := by
  simp [shore] at hs
  have hy (e : p.block.len = eta) : p.y = 0 :=
    le_antisymm (by simpa using p.le.trans_eq e) p.nonneg
  rcases hs with ⟨i, l⟩ | ⟨o, r⟩
  · left
    exact StripGridPoint.ext i (hy (by rw [i]; rfl)) l
  · right
    exact StripGridPoint.ext o (hy (by rw [o]; rfl)) r

theorem left_q (z : 𝓡) :
    StripGridPoint.first.localQ z = 1 / 2 + left z := by
  rw [StripGridPoint.localQ, StripGridPoint.first_offset, sub_zero]
  change 1 / 2 + 1 * left z = _
  rw [one_mul]

theorem right_q (z : 𝓡) :
    StripGridPoint.last.localQ z = 1 / 2 + right z := by
  rw [StripGridPoint.localQ_stop, StripGridPoint.last_offset, right, ← neg_sub wide.hi z, neg_div]
  change 1 / 2 + -1 * -right z = 1 / 2 + right z
  rw [neg_one_mul, neg_neg]

theorem deep_pin {z d : 𝓡} (hz : z ∈ run d)
    (p : StripGridPoint) (hs : shore p.block p.strip) :
    1 / 2 + d ≤ p.localQ z := by
  obtain ⟨hL, hR⟩ := run_mem.mp hz
  rcases shore_pin p hs with rfl | rfl
  · rwa [left_q, add_le_add_iff_left]
  · rwa [right_q, add_le_add_iff_left]

theorem root_one [Skyline] [ShoreCut] {z : 𝓡} (hz : z ∈ run 0.06) : root z = 1 := by
  unfold root unroll
  generalize readPin z = p
  by_cases hs : shore p.block p.strip
  · exact ShoreCut.thread_one (le_trans (by norm_num) (deep_pin hz _ hs))
  · exact ShoreCut.off_thread hs

theorem cut_one [Skyline] [ShoreCut] {z : 𝓡} (hz : z ∈ run 0.02) : cut z = 1 := by
  unfold cut unroll
  generalize readPin z = p
  by_cases hs : shore p.block p.strip
  · exact ShoreCut.hem_one (le_trans (by norm_num) (deep_pin hz _ hs))
  · exact ShoreCut.off_hem hs

/-- Which strip will be read near shore (even beyond the edge). -/
theorem near {z d : 𝓡} (hd : d ≤ 1) (hz : z ∉ run d) :
    shore (readPin z).block (readPin z).strip ∧
    (readPin z).localQ z < 1 / 2 + d := by
  have c := readPin_covers z
  have h := (mul_le_of_le_one_left StripGridPoint.eta_pos.le hd).trans StripGridPoint.eta_le_width
  rw [run_mem, not_and_or] at hz
  rcases hz with L | R
  · replace L := lt_of_not_ge L
    have := c.eq_first (((div_lt_iff₀ StripGridPoint.eta_pos).mp L).trans_le h)
    rw [this, left_q]
    exact ⟨rfl, add_lt_add_right L _⟩
  · replace R := lt_of_not_ge R
    have := c.eq_last (((div_lt_iff₀ StripGridPoint.eta_pos).mp R).trans_le h)
    rw [this, right_q]
    exact ⟨rfl, add_lt_add_right R _⟩

public theorem edge_inside : edge ⊆ Icc 0 wide.hi :=
  Icc_subset_Icc (sub_nonneg.mpr
    ((mul_le_of_le_one_left StripGridPoint.eta_pos.le (by norm_num)).trans thin)) le_rfl

theorem edge_near {z : 𝓡} (hz : z ∈ edge) : z ∉ run 0.10 := fun h =>
  (hz.1.trans h.2).not_gt
    (sub_lt_sub_left (mul_lt_mul_of_pos_right (by norm_num) StripGridPoint.eta_pos) _)

/-! ## Layers of the stencil -/

/-- Two-step ramp; note the plateau between $.04$ (stress variations
can be active) and $.06$ (weight must be full). -/
def ramp (x : 𝓡) :=
  9 - (4 * cramp 0.03 0.01 x + 5 * cramp 0.06 0.01 x)

theorem anti : Antitone ramp :=
  fun _ _ h => sub_le_sub_left (add_le_add
    (mul_le_mul_of_nonneg_left (cramp.monotone (by norm_num) h) (by norm_num))
    (mul_le_mul_of_nonneg_left (cramp.monotone (by norm_num) h) (by norm_num))) _

theorem high {x : 𝓡} (hx : x ≤ 0.03) : ramp x = 9 := by
  rw [ramp, cramp.left (by norm_num) hx,
    cramp.left (by norm_num) (hx.trans (by norm_num))]
  norm_num

theorem low {x : 𝓡} (hx : 0.08 ≤ x) : ramp x = 0 := by
  rw [ramp, cramp.right (by norm_num) (le_trans (by norm_num) hx),
    cramp.right (by norm_num) (le_trans (by norm_num) hx)]
  norm_num

theorem mid {x : 𝓡} (hx : 0.04 ≤ x) (hy : x ≤ 0.06) : ramp x = 5 := by
  rw [ramp, cramp.right (by norm_num) (le_trans (by norm_num) hx),
    cramp.left (by norm_num) hy]
  norm_num

theorem bounds (x : 𝓡) : ramp x ∈ Icc 0 9 :=
  ⟨(low (le_max_left _ x)).symm.trans_le (anti (le_max_right _ _)),
    (anti (min_le_right _ x)).trans_eq (high (min_le_left _ _))⟩

theorem ramp_jet (x : 𝓡) :
    JetBound {v | ‖v‖ ≤ 1} ramp x 1 := by
  have h : 1 ≤ ‖(0.01 : 𝓡)‖ := by norm_num [norm_div, norm_ofNat_col]
  exact ((JetBound.const 9).sub (((JetBound.const 4).mul (cramp.jetNorm h)).add
    ((JetBound.const 5).mul (cramp.jetNorm h)))).mono (by
    simp only [norm_ofNat_col, one_mul, max_self, le_refl])

variable [EmissionCurve]

def print : Thread where
  lo := 0.02 * eta
  hi := wide.hi - 0.02 * eta
  period := EmissionCurve.per
  ρ z := ramp (left z) + ramp (right z)

theorem ρ_eq (z : 𝓡) : print.ρ z = ramp (min (left z) (right z)) := by
  have shore : 0.08 ≤ left z ∨ 0.08 ≤ right z := by
    rw [left, right, le_div_iff₀ StripGridPoint.eta_pos, le_div_iff₀ StripGridPoint.eta_pos, le_sub_comm]
    exact or_iff_not_imp_left.mpr fun h => (le_of_not_ge h).trans (room (by norm_num))
  change ramp _ + ramp _ = _
  rcases le_total (left z) (right z) with h | h
  · rw [min_eq_left h, low (shore.elim (·.trans h) id), add_zero]
  · rw [min_eq_right h, low (shore.elim id (·.trans h)), zero_add]

theorem run_ρ {d z : 𝓡} (hz : z ∈ run d) :
    print.ρ z ≤ ramp d :=
  (ρ_eq z).trans_le (anti (le_min_iff.mpr (run_mem.mp hz)))

theorem ρ_run {d z : 𝓡} (hz : print.ρ z < ramp d) :
    z ∈ run d := by
  rw [run_mem, ← le_min_iff]
  exact le_of_not_ge fun h => ((anti h).trans_eq (ρ_eq z).symm).not_gt hz

theorem slab_run {x : AsymptoticVector3} (hx : x ∈ print.slab) :
    x 2 ∈ run 0.02 := Ioo_subset_Icc_self hx

theorem opened : run 0.03 ⊆ Ioo print.lo print.hi :=
  have h := mul_lt_mul_of_pos_right (by norm_num : (0.02 : 𝓡) < 0.03) StripGridPoint.eta_pos
  Icc_subset_Ioo h (sub_lt_sub_left h _)

theorem core_run {x : AsymptoticVector3} (hx : x ∈ print.below 4) :
    x 2 ∈ run 0.06 :=
  ρ_run (hx.2.trans (by rw [mid (by norm_num) le_rfl]; norm_num))

theorem below_six {x : AsymptoticVector3} (hx : x 2 ∈ run 0.04) :
    x ∈ print.below 6 :=
  ⟨opened (run_antitone (by norm_num) hx),
    (run_ρ hx).trans_lt (by rw [mid le_rfl (by norm_num)]; norm_num)⟩

theorem below_one {x : AsymptoticVector3} (hx : x 2 ∈ run 0.10) :
    x ∈ print.below 1 :=
  ⟨opened (run_antitone (by norm_num) hx),
    (run_ρ hx).trans_lt (by rw [low (by norm_num)]; exact zero_lt_one)⟩

theorem ord_conn (s : 𝓡) :
    {z | print.ρ z < s}.OrdConnected := by
  constructor
  intro x hx y hy z hz
  rw [mem_ofPred, ρ_eq]
  rcases le_total (left z) (right z) with l | r
  · rw [min_eq_left l]
    refine lt_of_le_of_lt (?_ : _ ≤ print.ρ x) hx
    rw [ρ_eq]
    exact anti ((min_le_left _ _).trans
      (div_le_div_of_nonneg_right hz.1 StripGridPoint.eta_pos.le))
  · rw [min_eq_right r]
    refine lt_of_le_of_lt (?_ : _ ≤ print.ρ y) hy
    rw [ρ_eq]
    exact anti ((min_le_right _ _).trans
      (div_le_div_of_nonneg_right (sub_le_sub_left hz.2 _) StripGridPoint.eta_pos.le))

omit [EmissionCurve] in
theorem regular_ramp : Regular ramp :=
  (RegularOn.const _).sub (((RegularOn.const _).mul (cramp.reg _ _)).add
    ((RegularOn.const _).mul (cramp.reg _ _)))

theorem regular_ρ : Regular print.ρ :=
  (regular_ramp.after (RegularOn.id.div (RegularOn.const _) (fun _ _ => StripGridPoint.eta_pos.ne'))).add
    (regular_ramp.after (((RegularOn.const _).sub RegularOn.id).div (RegularOn.const _)
      (fun _ _ => StripGridPoint.eta_pos.ne')))

theorem level {a : 𝓡} (ha : a ∈ Icc 1 8) :
    ∃ z ∈ edge ∩ Ioo print.lo print.hi,
      wide.hi - 0.08 * eta ≤ z ∧ print.ρ z = a := by
  obtain ⟨d, hd, e⟩ := (regular_ramp.ni.mono (subset_univ (uIcc 0.03 0.08))).ivt
    (by
      rw [high le_rfl, low le_rfl, uIcc_of_ge (by norm_num)]
      exact Icc_subset_Icc (by norm_num) (by norm_num) ha)
  rw [uIcc_of_le (by norm_num)] at hd
  let z := wide.hi - d * eta
  have hz : min (left z) (right z) = d := by
    rw [right, show wide.hi - z = d * eta from sub_sub_cancel _ _,
      mul_div_cancel_right₀ _ StripGridPoint.eta_pos.ne']
    apply min_eq_right
    apply (le_div_iff₀ StripGridPoint.eta_pos).mpr
    exact room ((add_le_add hd.2 hd.2).trans (by norm_num))
  have hu : wide.hi - 0.08 * eta ≤ z :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hd.2 StripGridPoint.eta_pos.le) _
  have hr := run_mem.mpr (le_min_iff.mp (hd.1.trans_eq hz.symm))
  refine ⟨z, ⟨⟨?_, (run_inside (by norm_num) hr).2⟩, opened hr⟩, hu, by rw [ρ_eq, hz, e]⟩
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (by norm_num) StripGridPoint.eta_pos.le) _).trans hu

variable [p : Params]
open Metric

abbrev chargeCost := Real.exp (p.B 264)
variable [FarApart]

theorem jet (z : 𝓡) :
    JetBound (closedBall 0 chargeCost⁻¹) print.ρ z chargeCost := by
  let K : Set 𝓡 := closedBall 0 chargeCost⁻¹
  have small (x : 𝓡) (hx : x ∈ K) : ‖eta⁻¹ * x‖ ≤ 1 := by
    rw [norm_mul]
    rw [show x ∈ K ↔ ‖x‖ ≤ chargeCost⁻¹ from mem_closedBall_zero_iff] at hx
    trop [hx]
  have l : JetBound K (fun x => ramp (left x)) z 1 := by
    rw [show left = fun x => 0 + eta⁻¹ * x by funext; rw [left, zero_add, inv_mul_eq_div]]
    exact (ramp_jet _).comp_affine_one _ _ small
  have r : JetBound K (fun x => ramp (right x)) z 1 := by
    rw [show right = fun x => wide.hi / eta + (-eta⁻¹) * x by
      funext; rw [right, neg_mul, inv_mul_eq_div, sub_div]; rfl]
    apply (ramp_jet _).comp_affine_one
    intro x hx
    simpa using small x hx
  exact (l.add r).mono (by rw [max_self]; trop [])

theorem graded [EmissionCurve.Props] : Graded chargeCost print := by
  have ends : print.lo ≤ print.hi := room (by norm_num)
  have he : 1 ≤ chargeCost := by trop []
  have bound {z : 𝓡} (hz : z ∈ run 0.02) : ‖z‖ ≤ chargeCost := by
    have h := run_inside (by norm_num) hz
    exact (norm_mono h.1 h.2).trans (wide.norm_hi.trans he)
  refine {
    large := he
    puncture := ⟨fun _ => _, below_one deep_level⟩
    positive := EmissionCurve.per_pos
    lo := bound ⟨le_rfl, ends⟩
    hi := bound ⟨ends, le_rfl⟩
    period := EmissionCurve.norm_per.trans_le (by trop [])
    reg := regular_ρ
    jet := jet
    range := fun z => by rw [ρ_eq]; exact bounds _
    connected := ord_conn
    buffer := ?_ }
  have h : 0.03 * eta ≤ wide.hi - 0.03 * eta := room (by norm_num)
  exact ⟨_, opened ⟨le_rfl, h⟩, _, opened ⟨h, le_rfl⟩,
    fun z hz => ρ_run (hz.trans_eq (high le_rfl).symm)⟩

end Stencil

/-! ## Ignition properties -/

/-- A calculus lemma, for quiet travel. -/
theorem trapped [Scale] {a b : 𝓡} {f : 𝓡 → 𝓡} {U : Set 𝓡}
    (hi : NearlyInternalOn f (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, f t ∈ U → HasRegularDerivAlongAt t 1 f 0)
    (ha : U ∈ 𝓝 (f a)) :
    f b = f a := by
  by_contra h
  obtain ⟨r, hr, c⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ha
  let d := min r ‖f b - f a‖
  have dp : 0 < d := lt_min hr (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  obtain ⟨t, ht, e, m⟩ := (hi.sub (NearlyInternalOn.const (f a))).norm_hit (R := d)
    (by simpa using dp.le) (min_le_right _ _)
  have sub := uIcc_subset_uIcc_left ht
  have eq : f t = f a := by
    apply (hi.mono sub).eq_of_deriv_zero
    intro s hs
    refine (hd s (sub hs) (c ?_)).hasDerivAt.hasDerivWithinAt
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (m s hs).trans (min_le_left _ _)
  exact dp.ne (by simpa [eq] using e)

section
variable [Scale] [Params]

wvariable Capacity Annals Report Prelude Finale EmissionCurve Skyline MovingLoop MovingLoop.Wind
variable {p : Prompt} (n : News p)
include n

theorem top : (film p).top = wide.hi := n.secondEra.top

public theorem film_base {s : 𝓡} (hs : s ∈ second) :
    (s, 0) ∈ (film p).base := by
  rw [n.rightHead.base]
  exact ⟨hs, zero_mem_disk⟩

public theorem in_film {s : 𝓡} {x : AsymptoticVector3} (hs : s ∈ second)
    (hx : x 2 ∈ Icc 0 wide.hi) :
    ((s, 0), x) ∈ (film p).film :=
  ⟨film_base n hs, (top n).symm ▸ hx⟩

theorem at_seam {x : AsymptoticVector3} (hx : x ∈ print.slab) :
    ((seam, 0), x) ∈ (film p).film :=
  in_film n seam_second (run_inside (by norm_num) (slab_run hx))

theorem a_eq {s : PhysicalLayer.Spot} (hs : s ∈ (film p).film) :
    (Annals.layer p s.1).a ((film p).Y s) = root (s.2 2) := by
  rw [n.rightHead.a _ hs, show (film p).a = _ from n.secondEra.a]

theorem promoted : Dynamic (film p) seam :=
  Slot.slot_term seam ▸ Restore.dynamic n.dynamic

omit n in
/-- To be used as the ignition chart. -/
def slice (T : Trial) (x : AsymptoticVector3) := T.Y ((seam, 0), x)

/-- Embeddedness, costs by promotion. -/
theorem wrap [EmissionCurve.Props] [FarApart] :
    Wrap chargeCost print (slice (film p)) := by
  have g := n.secondEra.tag (Trial.earlier (seam, 0)) (film_base n seam_second)
  obtain ⟨D, tag⟩ : ∃ D, SceneTag chargeCost D (film p) (seam, 0) :=
    ⟨_, Restore.tag (by trop []) (by trop []) (by trop [])
      (by trop []) g⟩
  have a := n.rightHead.toAtlas
  have full {x : AsymptoticVector3} (hx : x ∈ print.slab) : ((seam, 0), x) ∈ (film p).full :=
    a.filmFull (at_seam n hx)
  have e : (film p).period = print.period := n.secondEra.period
  refine {
    toGraded := graded
    regular := a.regular.comp ((RegularOn.const _).prod RegularOn.id) (fun _ hx => full hx)
    price := ?_
    det := fun _ hx => tag.jac _ (at_seam n hx)
    embedded := ?_ }
  · intro x hx
    have j := tag.y _ (at_seam n hx)
    have := tag.pos
    have : 0 < chargeCost := Real.exp_pos _
    apply JetBound.comp (f := fun x => ((seam, 0), x)) j
    apply PositiveOrderJetBound.prod
    · apply PositiveOrderJetBound.const
      exact ⟨Metric.mem_closedBall_self (by positivity),
        Metric.mem_closedBall_self (by positivity)⟩
    · exact PositiveOrderJetBound.id (Metric.mem_closedBall_self (by positivity)) subset_rfl
  · intro x hx y hy
    constructor
    · intro h
      obtain ⟨m, r, v⟩ := a.embedded (full hx) (full hy) h
      exact ⟨e ▸ m, r, v⟩
    · rintro ⟨m, r, v⟩
      exact a.deck_eq a.regular.ni a.periodic (full hy) ⟨e.symm ▸ m, r, v⟩

variable [ShoreCut]

theorem tangent {x : AsymptoticVector3} (hx : x ∈ print.slab) :
    ((Annals.layer p).base seam).W (slice (film p) x) =
      dirDerivWithin univ (asymptoticUnitVec 1) (slice (film p)) x := by
  have a := n.rightHead.toAtlas
  have h := at_seam n hx
  refine (n.rightHead.w _ h).trans ?_
  have e : (film p).cut (x 2) = 1 :=
    (congrFun n.secondEra.cut _).trans (cut_one (slab_run hx))
  rw [e, one_smul, Trial.strand, (promoted n).angular _ h rfl]
  exact ((a.reg (a.filmFull h)).dirDerivWithin_right _).symm

variable [FarApart]

omit [ShoreCut] in
/-- Transfer to the earlier chart. -/
theorem transfer {σ : 𝓡} {x : AsymptoticVector3} (hx : ((seam, σ), x) ∈ (film p).film) :
    ∃ y : AsymptoticVector3, ((seam, σ), y) ∈ (Report.left p).film ∧ y 2 = x 2 ∧
      (film p).Y ((seam, σ), x) = (Report.left p).Y ((seam, σ), y) := by
  have h : σ ∈ disk := (show (seam, σ) ∈ base second from n.rightHead.base ▸ hx.1).2
  have hz : x 2 ∈ Icc 0 wide.hi := top n ▸ hx.2
  obtain ⟨y, -, hy, e⟩ := n.together x ⟨seam_first, seam_second⟩ h (wide.Icc_dom hz)
  refine ⟨y, ⟨?_, ?_⟩, hy, e⟩
  · rw [n.leftHead.base]; exact ⟨seam_first, h⟩
  · change y 2 ∈ Icc _ _
    rwa [hy, n.firstEra.top]

theorem azimuth {x : AsymptoticVector3} (hx : x ∈ print.slab) :
    ((Annals.layer p).base seam).W (slice (film p) x) = swivel (slice (film p) x) := by
  obtain ⟨y, h, hy, e⟩ := transfer n (at_seam n hx)
  rw [slice, e]
  refine (n.leftHead.w _ h).trans ?_
  change (Report.left p).cut (y 2) • _ = _
  rw [n.firstEra.cut, hy, cut_one (slab_run hx), one_smul, Trial.strand, n.direct.angular _ h]
  exact (n.morning _ (n.direct.toAtlas.filmFull h)).spin

omit [ShoreCut] in
theorem night {σ : 𝓡} {x : AsymptoticVector3} (hx : ((seam, σ), x) ∈ (film p).film)
    (hn : Night (readPin (x 2)).block (readPin (x 2)).strip
      ((readPin (x 2)).localQ (x 2)) σ) :
    (Annals.layer p (seam, σ)).ω ((film p).Y ((seam, σ), x)) = 0 := by
  obtain ⟨y, h, hy, e⟩ := transfer n hx
  rw [e]
  rw [← hy] at hn
  exact (n.leftHead.closed _ h).mp
    ((n.morning _ (n.direct.toAtlas.filmFull h)).closed (readPin_covers _) hn)

/-- Vacuum on a generous collar at stress zero. -/
theorem vacuum0 {x : AsymptoticVector3} (hx : ((seam, 0), x) ∈ (film p).film)
    (hz : x 2 ∉ run 0.10) :
    ((Annals.layer p).base seam).ω (slice (film p) x) = 0 := by
  obtain ⟨s, h⟩ := near (by norm_num) hz
  have lt := h.trans_le (by norm_num : (1 : 𝓡) / 2 + 0.10 ≤ 0.60)
  exact night n hx (.inr ⟨rfl, (ShoreCut.dark s lt.le).1.trans_ne one_ne_zero,
    (gt_mem_nhds lt).mono (fun _ hy => (ShoreCut.dark s hy.le).2)⟩)

/-- Even at nonzero stress, there is a vacuum collar, albeit narrower.
Outside the (closed) candidate spark band there can be neither string
weight nor vorticity. -/
theorem dead {s : PhysicalLayer.Spot} (hs : s ∈ (film p).full)
    (hz : s.2 2 ∉ run 0.04) (ht : s.1.1 = seam) :
    (Annals.layer p s.1).a ((film p).Y s) = 0 ∧ (Annals.layer p s.1).ω ((film p).Y s) = 0 := by
  by_cases hi : s ∈ (film p).inside
  · obtain ⟨d, h⟩ := near (by norm_num) hz
    have cut := ShoreCut.thread_zero d (h.le.trans (by norm_num))
    have hf := Slab.interiorFilm hi
    refine ⟨(a_eq n hf).trans cut, ?_⟩
    obtain ⟨⟨t, σ⟩, x⟩ := s
    change t = _ at ht; subst t
    exact night n hf (.inl cut)
  · have e := n.rightHead.zero _ ((n.rightHead.toAtlas.vac_iff hs).mpr hi)
    exact ⟨congrArg (fun x => x.2.2) e, congrArg Prod.fst e⟩

/-- Even the spark locus (closure) must fall within that closed band:
use the chart around an alleged counterexample to get a neighborhood
avoiding the band. -/
theorem spark {x} (hx : (Annals.layer p).Spark seam x) :
    x ∈ slice (film p) '' print.below 6 := by
  obtain ⟨y, hy, rfl⟩ := Slab.mem_shell.mp
    (n.rightHead.toPhysical.seed (film_base n seam_second) hx.seed)
  refine ⟨y, below_six ?_, rfl⟩
  by_contra h
  let s : PhysicalLayer.Spot := ((seam, 0), y)
  have a := n.rightHead.toAtlas
  have hs : s ∈ (film p).full := a.filmFull hy
  have hz : ∀ᶠ z in 𝓝 s, z.2 2 ∉ run 0.04 :=
    ((show IsOpen (run 0.04)ᶜ from isClosed_Icc.isOpen_compl).preimage
      (show Continuous (fun z : PhysicalLayer.Spot => z.2 2) by fun_prop)).mem_nhds (x := s) h
  have he : ∀ᶠ z in 𝓝 ((film p).place s), z.1.1 = seam →
      (Annals.layer p z.1).a z.2 = 0 ∧ (Annals.layer p z.1).ω z.2 = 0 := by
    rw [← a.map_place hs, eventually_map]
    filter_upwards [a.fullOpen.mem_nhds hs, hz] with z hz h using dead n hz h
  have t : Tendsto (fun z : 𝓡 × AsymptoticVector3 => ((seam, z.1), z.2)) (𝓝 (0, (film p).Y s))
      (𝓝 ((film p).place s)) :=
    (tendsto_const_nhds.prodMk_nhds continuousAt_fst).prodMk_nhds continuousAt_snd
  apply hx
  filter_upwards [t.eventually he] with z hz
  exact not_or_intro (not_ne_iff.mpr (hz rfl).1) (not_ne_iff.mpr (hz rfl).2)

section
wvariable SkylineLaw
variable [EmissionCurve.Props]

theorem flash :
    Flash chargeCost print (slice (film p)) (Annals.layer p) seam where
  toWrap := wrap n
  tangent _ := tangent n
  core _ hx := (a_eq n (at_seam n hx.1)).trans (root_one (core_run hx))
  stripes _ hx _ hy e :=
    (a_eq n (at_seam n hx)).trans ((congrArg root e).trans (a_eq n (at_seam n hy)).symm)
  spark _ := spark n
  a_range x := by
    by_cases h : ((Annals.layer p).base seam).a x = 0
    · rw [h]
      exact ⟨le_rfl, zero_le_one⟩
    obtain ⟨y, hy, rfl⟩ := spark n (Vortex.spark_of_a h)
    change (Annals.layer p (seam, 0)).a ((film p).Y _) ∈ _
    rw [a_eq n (at_seam n hy.1)]
    exact ⟨(SkylineLaw.thread_mask _ _).nonneg _, (SkylineLaw.thread_mask _ _).le_one _⟩
  vorticity x h := by
    obtain ⟨y, hy, rfl⟩ := spark n (Vortex.spark_of_vort h)
    refine ⟨y, below_one ?_, rfl⟩
    exact not_not.mp (fun g => h (vacuum0 n (at_seam n hy.1) g))
end

/-! ## The quiet collar -/

variable (phase : (Finale.reel p).Phase late lateFare)
include phase

theorem quiet {s : 𝓡} {x : AsymptoticVector3} (hx : ((s, 0), x) ∈ (film p).film)
    (hz : x 2 ∉ run 0.10) :
    (film p).v ((s, 0), x) 2 = 0 := by
  let y := Trial.label ((s, 0), x)
  have full : y ∈ (Report.right p).full := n.rightHead.toAtlas.filmFull hx
  have t : Slot.term s ∈ late :=
    (show y.1 ∈ base late from n.secondEra.base ▸ full.1).1
  let q := readPin (x 2)
  have cov : q.Covers (y.2 2) := readPin_covers _
  obtain ⟨g, d⟩ := near (by norm_num) hz
  obtain ⟨g₁, g₂⟩ := ShoreCut.dark g (d.le.trans (by norm_num))
  have site : probe q y ∈ sites late :=
    ⟨t, q.y_mem, cov.mem (n.secondEra.levels ▸ full.2)⟩
  have zero := (phase.stamp _ (disk_loose zero_mem_disk)).marker _ _ site g₁ g₂
  change Slot.hStar⁻¹ * (Report.right p).v y 2 = 0
  rw [(n.secondEra.pin full cov).self_of_nhds.v]
  exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ zero)

/-- Travel between any two times of the second era, starting anywhere
in the quiet collar. We get preservation of through-layer level, but
retain just membership in the quiet collar. -/
theorem path {x₀ : AsymptoticVector3} (hx : x₀ 2 ∈ edge)
    {a b : 𝓡} (ha : a ∈ second) (hb : b ∈ second) :
    ∃ y, CTraj ((Annals.layer p).current (input p)) y (uIcc a b) ∧
      y a = (film p).Y ((a, 0), x₀) ∧
      ∃ q : AsymptoticVector3, q 2 ∈ edge ∧ y b = (film p).Y ((b, 0), q) := by
  obtain ⟨F, hfwd⟩ := (promoted n).forward
  have h : Flight (film p) seam F := ⟨promoted n, hfwd⟩
  obtain ⟨x, hmem, e⟩ := hfwd.covers _ (in_film n ha (edge_inside hx))
  change F ((a, 0), x) = x₀ at e; subst x₀
  let q : PhysicalLayer.Spot := ((a, 0), x)
  have hf : MapsTo (look q) (uIcc a b) (film p).film :=
    fun _ ht => in_film n (ord_second.uIcc_subset ha hb ht) (top n ▸ hmem.2)
  have hi : NearlyInternalOn (look q) (uIcc a b) :=
    (NearlyInternalOn.id.prod (.const _)).prod (.const _)
  have stays : F ((b, 0), x) 2 = F ((a, 0), x) 2 := by
    apply trapped (f := fun t => F (look q t) 2) (U := (run 0.10)ᶜ)
    · exact (h.path.regular.ni.comp hi (fun _ ht => h.filmFull (hf ht))).apply 2
    · intro t ht hz
      have g := h.filmFull (hf ht)
      refine (((lookAt q t).after F (h.FAt g)).apply 2).of_eq ?_
      rw [h.path.speed _ g]
      exact quiet n phase (h.path.maps _ (hf ht)) hz
    · exact isClosed_Icc.isOpen_compl.mem_nhds (edge_near hx)
  refine ⟨_, ⟨h.ZReg.ni.comp hi hf, ?_⟩, rfl, F ((b, 0), x), by rwa [stays], rfl⟩
  intro t ht
  have m := h.maps (hf ht)
  refine ((h.Z_rate (hf ht)).comp (lookAt q t)).hasDerivAt.hasDerivWithinAt.congr_deriv ?_
  have v := n.rightHead.vel _ m
  rw [n.rightHead.H] at v
  · rw [Vortex.current, Raw.vel, one_smul]
    exact v.symm
  · exact ⟨m.1, trivial⟩

theorem vacuum (g : (Annals.layer p).Passage (input p) second)
    {x : AsymptoticVector3} (hx : x 2 ∈ edge) {s : 𝓡} (hs : s ∈ second) :
    ((Annals.layer p).base s).ω ((film p).Y ((s, 0), x)) = 0 := by
  obtain ⟨y, tr, e, q, hq, e'⟩ := path n phase hx hs seam_second
  rw [← e]
  by_contra ne
  apply g.persists hs seam_second tr ne
  rw [e']
  exact vacuum0 n (in_film n seam_second (edge_inside hq)) (edge_near hq)

end

public theorem ignite
    [NearlyInternal.ColKernelTheory] :
    WStep (FarApart ReportLaw AnnalsLaw ParcelLaw FinaleLaw
      EmissionCurve.Props SkylineLaw ShoreCut)
    (Launch Ready : Collar) := by
  filter_upwards
  intros
  let seed : Launch := ⟨print, fun p => slice (film p)⟩
  refine ⟨seed, ⟨fun ok => flash (ReportLaw.news ok)⟩, {
    hi := rfl
    level := level
    origin := fun _ => rfl
    azimuth := fun ok _ => azimuth (ReportLaw.news ok)
    path := ?_
    vacuum := ?_ }⟩
  · intro p ok s hs x hx
    have n := ReportLaw.news ok
    exact path n (FinaleLaw.phase ok) hx seam_second hs
  · intro p ok s hs x hx
    have n := ReportLaw.news ok
    refine vacuum n (FinaleLaw.phase ok) ?_ hx hs
    exact Vortex.Evolving.passage (AnnalsLaw.historic ok).toEvolving ord_second
      open_second.isOpen
      ⟨disk, open_disk.isOpen.mem_nhds zero_mem_disk, fun _ h => ⟨second_hours h.1, h.2⟩⟩
      (fun _ _ => rfl) (ParcelLaw.parcel ok).carries_second

end HarmonicTransfer.Material.Launch

end

end OAI.MathematicalPhysics.NavierStokes
