module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamStock
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamWeave
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamEnamel
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

/-!
# Exterior transport: phase and wave players

## Exterior phase transport

Hl and [V] K. We solve the eikonal increments on the exterior,
matching to given edge increments.

First solve on individual sleeves in the fundamental zone. This
is a ray primitive with a choice of constant on each lane (except
there is no choice on the pinned incoming side). On a size-12
sleeve we can multiply by a label cutoff and thus keep support
below size 11, while solving exactly up through size 10.

These pieces give exterior solutions by echo. We match a given
edge solution exactly if we match on the seam. Conversely our
solutions are themselves admissible edge messages. This gives
the solver in the free case, and the exterior player in the
pinned case.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped Topology Real ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genInjectivity false
set_option genSizeOf false
attribute [local irreducible] AllJetAt

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
variable {θ : Turf}

section

variable {B : Board θ} {i : Fin B.count} {s : Half} {β : Budget}
  {z : Hy ℂ} {pin : Bool} {T : ℝ}

lemma Allowed.freq_nonzero (hz : B.Allowed pin z) : Ev (z ≠ 0) :=
  hz.lower.mono fun h => norm_pos_iff.mp ((Real.exp_pos _).trans_le h)

/-! ## Restriction to edges -/

lemma Stamp.restrict {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : Set X} {w f}
    (h : Stamp β U w (F := F) f) (hV : V ⊆ U) :
    Stamp β V w f :=
  ⟨fun x hx => h.hi x (hx.mono fun h => hV h), h.lo.mono fun h x hx => h x (hx.mono fun h => hV h)⟩

namespace Globe

lemma range_scale (hT : B.key.Range T) : 0 < T ∧ T < 16 * B.fleet.L := by
  change 8 * B.fleet.L ≤ T ∧ T < 15 * B.fleet.L at hT
  constructor <;> linarith

lemma range_lt (hT : B.key.Range T) : T < B.fleet.maxT := by
  unfold Fleet.maxT
  linarith [range_scale hT]

variable (G : B.Globe)
include G

lemma edge_inside (hT : B.key.Range T) : B.key.overlap i T ⊆ B.E :=
  fun _ hx => ⟨G.core.overlap_zone hT hx, hx.2⟩

lemma edge_off (hT : B.key.Range T) : B.key.overlap i T ⊆ B.chipᶜ :=
  fun _ hx h => (G.chip_clear i).le_bot ⟨h, subset_closure
    (B.fleet.diamond_mono i (range_scale hT).2.le hx.1)⟩

lemma edge_flat (hT : B.key.Range T) : B.key.overlap i T ⊆ B.flat :=
  fun _ hx => ⟨G.edge_inside hT hx, fun hb => zero_ne_one
    ((G.lamp_off (G.edge_off hT hx)).symm.trans
      (G.lamp_on (subset_closure (B.band_subset hb))).eq_of_nhds)⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma edge_fee (hz : B.Allowed pin z) (hT : B.key.Range T) {x : Hy Sp}
    (hx : Ev (x ∈ B.key.overlap i T)) :
    B.fee z x ≐ 1 := by
  have hh : x 0 ≲ 1 := by
    refine bound_one_iff.mpr ⟨|B.fleet.clock i (-T)| + |B.fleet.clock i T|, ?_⟩
    filter_upwards [hx] with _ hx
    rcases hx.1 with ⟨y, hy, e⟩
    have h := abs_lt.mp (dia_time hy)
    have t := range_lt hT
    have c := G.fleet_core.clock_mono i
    rw [← e, Fleet.chart_time]
    rw [abs_le]
    constructor
    · refine le_trans ?_ (c ?_ ?_ h.1).le
      · linarith [neg_abs_le (B.fleet.clock i (-T)), abs_nonneg (B.fleet.clock i T)]
      all_goals constructor <;> linarith
    · refine le_trans (c ?_ ?_ h.2).le ?_
      · constructor <;> linarith
      · constructor <;> linarith
      · linarith [abs_nonneg (B.fleet.clock i (-T)), le_abs_self (B.fleet.clock i T)]
  simpa [fee, fare] using fare_comparable B.P hz.diffraction (u := 0) (by simpa)

lemma soundA_edge {f : Hy WaveFn} (hz : B.Allowed pin z) (hT : B.key.Range T)
    {d} (h : B.SoundA β 1 z (univ : Set ℝ) d (fun _ => f)) :
    Runs β (padded (B.key.overlap i T)) 1 f := by
  intro x hx
  have hx' : Ev (x.1 ∈ B.key.overlap i T) := hx
  have j := h.flat (p := 0) (.of_forall trivial) x.1
    (hx'.mono fun hx => G.edge_flat hT hx) x.2
  exact ((JetRoute.const.prodMk (JetRoute.id (x := x))).pull j).mono
    (by simpa using β.of_bound (G.edge_fee hz hT hx').1)

private lemma phase_edge_hi (hz : B.Allowed pin z) (hT : B.key.Range T)
    {p} (h : (B.phaseRaw pin z).Ok β 1 p) (k) :
    Runs β (B.key.overlap i T) 1 (p k).1 := by
  have d := (phase_bounds ((B.phaseRaw_valid ..).family (P := ℝ) (U := univ) h).hi).sound
    G isOpen_univ hz.freq_nonzero k
  intro x hx
  have j := d.flat (p := 0) (.of_forall trivial) x (hx.mono fun hx => G.edge_flat hT hx)
  exact ((JetRoute.const.prodMk JetRoute.id).pull j).mono
    (by simpa using β.of_bound (G.edge_fee hz hT hx).1)

lemma phase_edge (hz : B.Allowed pin z) (hT : B.key.Range T)
    {p} (h : (B.phaseRaw pin z).Ok β 1 p) (k) :
    Stamp β (B.key.overlap i T) 1 (p k).1 :=
  ⟨phase_edge_hi G hz hT h k, (hz.freezeFreq.and h.lo).mono fun ⟨hz, h⟩ =>
    phase_edge_hi G hz hT ⟨h, .of_forall h⟩ k⟩

private lemma amp_edge_hi (hz : B.Allowed pin z) (hT : B.key.Range T)
    {silent p} (h : (B.weakAmp silent z).Ok β 1 p) (k) :
    Runs β (padded (B.key.overlap i T)) 1 (p k).1 :=
  G.soundA_edge hz hT
    ((amp_bounds ((B.weakAmp_valid ..).family h).hi).sound G isOpen_univ hz.freq_nonzero k)

lemma amp_edge (hz : B.Allowed pin z) (hT : B.key.Range T)
    {silent p} (h : (B.ampRaw silent z).Ok β 1 p) (k) :
    Stamp β (padded (B.key.overlap i T)) 1 (p k).1 :=
  ⟨amp_edge_hi G hz hT (Screen.ok_and.mp h).1 k,
    (hz.freezeFreq.and h.lo.left).mono fun ⟨hz, h⟩ =>
      amp_edge_hi G hz hT ⟨h, .of_forall h⟩ k⟩

end Globe

/-! ## Sources to sleeves -/

def lay (B : Board θ) (i : Fin B.count) (f : WaveFn) : WaveFn :=
  fun w => f (B.fleet.map i w.1, w.2)

namespace Globe

variable (G : B.Globe)
include G

private lemma phase_in {f} (h : (B.phaseScreen z).Ok β 1 f) (k) :
    B.Rail β z B.phaseShine i s (f k ∘ B.fleet.map i) := by
  have o := (B.phaseScreen_valid ..).family (P := ℝ) (U := univ) h
  intro x hx
  have j := G.heard_on (rayScore_family.mp (o.hi.1 k)) (by norm_num)
    (p := 0) (.of_forall trivial) hx
  simp only [one_mul] at j
  exact (JetRoute.const.prodMk JetRoute.id).pull j

private lemma amp_in {f} (h : (B.waveScreen z).Ok β 1 f) (k) :
    Runs β (padded (B.sleeve i s 12)) (B.rayFeeA z B.waveShine) (B.lay i (f k)) := by
  have o := (B.waveScreen_valid ..).family (P := ℝ) (U := univ) h
  intro x hx
  have j := G.heardA (w := 12) (scoreA_family.mp (o.hi.1 k)) (by norm_num)
    (p := 0) (.of_forall trivial) (y := x.1) hx x.2
  simp only [one_mul] at j
  exact (JetRoute.const.prodMk (JetRoute.id (x := x))).pull j

lemma phase_in_stamp {f} (h : (B.phaseScreen z).Ok β 1 f) (k) :
    Stamp β (B.sleeve i s 12) (B.rayFee z B.phaseShine) (f k ∘ B.fleet.map i) :=
  ⟨phase_in G h k, h.lo.mono fun h => phase_in G ⟨h,.of_forall h⟩ k⟩

lemma amp_in_stamp {f} (h : (B.waveScreen z).Ok β 1 f) (k) :
    Stamp β (padded (B.sleeve i s 12)) (B.rayFeeA z (B.beamRemainder-1)) (B.lay i (f k)) := by
  rw [beamRemainder, add_sub_assoc]
  exact ⟨amp_in G h k, h.lo.mono fun h => amp_in G ⟨h,.of_forall h⟩ k⟩

end Globe

/-! ## Phase primitive -/

/-- Unmodified ray primitive. -/
def cantus (B : Board θ) (i : Fin B.count) (s : Half) (f : PhaseFn) : PhaseFn :=
  B.prismPrim i s (B.descale i (f ∘ B.fleet.map i))

theorem Stock.cantus_spec [RetAPI] (G : B.Stock) (hz : B.Allowed pin z)
    {f} (h : B.PhaseSource z f) (k) :
    Stamp B.ω.sub (B.sleeve i s 12) (B.rayFee z B.beamGain) (B.cantus i s (f k)) ∧
      Ev (∀ l, ∀ t ∈ B.arc i s l, HasDerivAt (fun u => B.cantus i s (f k) (l.pack u))
        ((B.key.tc (B.fleet.place i l t))⁻¹ * f k (B.fleet.place i l t)) t) := by
  have j := G.phase_in_stamp (i := i) (s := s) h k
  obtain ⟨hi, eqn⟩ := G.prismPrim_spec hz (G.descale_rail j.hi)
  refine ⟨⟨hi, ?_⟩, ?_⟩
  · filter_upwards [j.lo, hz.freezeFreq] with _ j hz
    exact (G.prismPrim_spec hz (G.descale_rail j)).1
  · simp only [descale, Function.comp_apply, Fleet.map_pack] at eqn
    exact eqn

/-- Sleeve seam evaluation. -/
def ringlet (B : Board θ) (i : Fin B.count) (s : Half) (l : Label) :=
  l.pack (B.fleet.seam i s)

lemma ringlet_map (B : Board θ) (i s l) :
    B.fleet.map i (B.ringlet i s l) = B.key.seam i s l := Fleet.map_pack ..

namespace Globe

variable (G : B.Globe)
include G

lemma labels_compact :
    IsCompact {l | B.fleet.size l ≤ 12} :=
  B.fleet.compact_labels G.fleet_core.width_pos 12

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma ringlet_cost (hz : B.Allowed pin z) {d} {f : Hy (Sp → F)} (h : B.Rail β z d i s f) :
    Runs β B.trayLabels 1 (f ∘ B.ringlet i s) := by
  intro l hl
  have j : AllJetAt β 1 (B.ringlet i s) l :=
    .of_compact G.labels_compact
      (fun _ _ => (Label.cd_pack.comp (contDiff_id.prodMk contDiff_const)).contDiffAt)
      (hl.mono fun h => (show _ < (12 : ℝ) from h).le)
  refine j.comp_left ((h _ (hl.mono fun h => G.arc_seam h)).mono ?_)
  exact β.of_bound (rayFee_finite hz.diffraction d (.const _)).1

lemma ringlet_stamp (hz : B.Allowed pin z) {d} {f : Hy (Sp → F)}
    (h : Stamp β (B.sleeve i s 12) (B.rayFee z d) f) :
    Stamp β B.trayLabels 1 (f ∘ B.ringlet i s) :=
  ⟨G.ringlet_cost hz h.hi,
    (hz.freezeFreq.and h.lo).mono fun ⟨hz, h⟩ => G.ringlet_cost hz h⟩

lemma seam_lane (hT : B.key.Range T) {w} (hw : w ≤ 16) {l : Label}
    (hl : B.fleet.size l < w) :
    B.key.seam i s l ∈ B.key.overlap i T ∩ B.key.lane i s w :=
  ⟨G.core.seam_overlap _ _ hT (hl.trans_le hw), l,
    G.core.seam_on _ _ (hl.trans_le hw), hl⟩

private lemma seam_cost (hT : B.key.Range T) {f : Hy (Sp → F)}
    (h : Runs β (B.key.overlap i T ∩ B.key.lane i s 12) 1 f) :
    Runs β B.trayLabels 1 (f ∘ B.key.seam i s) :=
  fun _ hl => (G.core.seam_tame i s β hl).comp_left
    (h _ (hl.mono fun hl => G.seam_lane hT (by norm_num) hl))

lemma seam_stamp (hT : B.key.Range T) {f : Hy (Sp → F)}
    (h : BoundedOn β (B.key.overlap i T ∩ B.key.lane i s 12) f) :
    Stamp β B.trayLabels 1 (f ∘ B.key.seam i s) :=
  ⟨seam_cost G hT h.jet,
    (stamp_unit_iff.mpr h).lo.mono fun h => seam_cost G hT h⟩

end Globe

/-! ## Cutting and adding constants -/

def baffle (B : Board θ) (l : Label) : ℝ :=
  Real.smoothTransition (11 - B.fleet.size l)

lemma baffle_on {l} (h : B.fleet.size l < 10) : B.baffle l = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma baffle_off {l} (h : 11 ≤ B.fleet.size l) : B.baffle l = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

/-- Solution after adding a constant. -/
def tune (B : Board θ) (p : PhaseFn) (g : Label → ℝ) (y : Sp) :=
  B.baffle (Label.unpack y) * (p y + g (Label.unpack y))

def tunedLimit (B : Board θ) (s : Half) (g : Label → ℝ) (l : Label) :=
  match s with
  | .back => B.baffle l * g l
  | .out => 0

namespace Globe
open scoped SmoothBranching.Ultra.Grow

variable (G : B.Globe)
include G

lemma baffle_cost : Runs β B.trayLabels 1 B.baffle :=
  fun _ hl => .of_compact G.labels_compact
    (fun _ _ => (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub B.fleet.cd_size)).contDiffAt)
    (hl.mono fun h => (show _ < (12 : ℝ) from h).le)

private lemma limit_cost {g : Hy (Label → ℝ)} (h : Runs β B.trayLabels 1 g) :
    Runs β univ 1 (B.tunedLimit s g) := by
  intro l _
  cases s
  case out => exact .zero
  by_cases hl : Ev (l ∈ B.trayLabels)
  · exact ((G.baffle_cost l hl).mul (h l hl)).mono (by simp only [Pi.one_apply, mul_one]; exact .refl _)
  refine AllJetAt.zero.congr ((ev_not.mpr hl).mono ?_)
  intro _ h
  have hc := (B.fleet.cd_size (m := ∞)).continuous
  filter_upwards [(hc.tendsto l).eventually
    (lt_mem_nhds ((by norm_num : (11:ℝ)<12).trans_le (not_lt.mp h)))] with l hl
  simp [tunedLimit, baffle_off hl.le]

variable {p : Hy PhaseFn} {g : Hy (Label → ℝ)}

private lemma tune_cost (hz : B.Allowed pin z) (hp : B.Rail β z B.beamGain i s p)
    (hg : Runs β B.trayLabels 1 g) :
    B.Rail β z B.beamGain i s (fun y => B.tune p g y - B.tunedLimit s g (Label.unpack y)) := by
  intro y hy
  have hl : Ev (Label.unpack y ∈ B.trayLabels) := hy.mono fun h => h.1
  have j : AllJetAt β 1 (fun y => B.baffle (Label.unpack y)) y :=
    (route_unpack y).pull (G.baffle_cost _ hl)
  cases s
  case back =>
    simp only [tune, tunedLimit, mul_add, add_sub_cancel_right]
    exact (j.mul (hp _ hy)).mono (by ugrow [])
  case out =>
    simp only [tune, tunedLimit, sub_zero]
    exact (j.mul ((hp _ hy).add
      (((route_unpack y).pull (hg _ hl)).mono
        (β.of_bound (G.rayFee_out hz.diffraction _ hy).2)))).mono (by ugrow [])

lemma tune_bit (hz : B.Allowed pin z)
    (hp : Stamp β (B.sleeve i s 12) (B.rayFee z B.beamGain) p)
    (hg : Stamp β B.trayLabels 1 g) (hpin : s = .back → pin = true → Ev (g = 0)) :
    B.PhaseBit pin β z i s (B.tune p g) (B.tunedLimit s g) where
  limit := ⟨limit_cost G hg.hi, hg.lo.mono fun h => limit_cost G h⟩
  sleeve := by
    refine ⟨tune_cost G hz hp.hi hg.hi, ?_⟩
    filter_upwards [hz.freezeFreq, hp.lo, hg.lo] with _ hz hp hg using tune_cost G hz hp hg
  trim := .of_forall fun l hl => by cases s <;> simp [tunedLimit, baffle_off hl]
  support := .of_forall fun _ _ hl => by rw [tune, baffle_off hl, zero_mul]
  pinned := by
    cases s
    case out => exact .of_forall fun _ => rfl
    cases pin
    · filter_upwards [hz.unit rfl] with _ h
      simp [h]
    · filter_upwards [hpin rfl rfl] with _ h
      intro _
      funext l
      simp [tunedLimit, h]

end Globe

/-- Seam function when a target is prescribed on this sleeve.
We ignore the target for pinned back. -/
def sundance (B : Board θ) (pin : Bool) (f : PhaseFn) (i : Fin B.count) (s : Half)
    (target : Label → ℝ) (l : Label) :=
  if pin = true ∧ s = .back then B.cantus i s f (B.ringlet i s l) else target l

/-- ODE on a sleeve in label coordinates (on the smaller size). -/
def Sun (B : Board θ) (f : PhaseFn) (i : Fin B.count) (s : Half) (p : PhaseFn) : Prop :=
  ∀ l, B.fleet.size l < 10 → ∀ t ∈ B.arc i s l,
    HasDerivAt (fun u => p (l.pack u)) ((B.key.tc (B.fleet.place i l t))⁻¹ * f (B.fleet.place i l t)) t

lemma Stock.phase_bit [RetAPI] (G : B.Stock) (hz : B.Allowed pin z)
    {f} (hf : B.PhaseSource z f) (k) {target : Hy (Label → ℝ)}
    (ht : Stamp B.ω.sub B.trayLabels 1 target) :
    ∃ (p : Hy PhaseFn) (g : Hy (Label → ℝ)), B.PhaseBit pin B.ω.sub z i s p g ∧ Ev (B.Sun (f k) i s p) ∧
      Ev (∀ l, B.fleet.size l < 10 →
        p (B.ringlet i s l) = B.sundance pin (f k) i s target l) := by
  obtain ⟨hp, d⟩ := G.cantus_spec (i := i) (s := s) hz hf k
  let g : Hy (Label → ℝ) :=
    if pin = true ∧ s = .back then 0 else target - B.cantus i s (f k) ∘ B.ringlet i s
  have hg : Stamp B.ω.sub B.trayLabels 1 g := by
    by_cases h : pin = true ∧ s = .back
    · simp only [g, ite_eq_left h]; exact Stamp.zero
    · simp only [g, ite_eq_right h]; exact ht.sub (G.ringlet_stamp hz hp)
  refine ⟨_, _, G.tune_bit hz hp hg ?_, d.mono ?_, .of_forall ?_⟩
  · exact fun e h => .of_forall (ite_eq_left ⟨h, e⟩)
  · intro _ d l hl t ht
    simp only [tune, Label.unpack_pack, baffle_on hl, one_mul]
    exact (d l t ht).add_const _
  · intro _ l hl
    simp only [tune, ringlet, Label.unpack_pack, baffle_on hl, one_mul, sundance, g]
    split
    · exact add_zero _
    · exact add_sub_cancel _ _

/-! ## Passing equations to echoes -/

section
open Function
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Sp → F} {p : Sp}

private lemma pd_per (h : Periodic f p) (i) : Periodic (pd i f) p := by
  intro x
  rw [pd, pd, ← fderiv_comp_add_right, funext h]

private lemma grad_per (h : Periodic f p) : Periodic (grad f) p :=
  fun x => funext fun i => pd_per h i x

private lemma hess_per (h : Periodic f p) : Periodic (hess f) p :=
  fun x => funext fun i => funext fun j => pd_per (pd_per h j) i x

lemma lens_j2_per (h : Periodic f p) : Periodic (j2 f) p :=
  fun x => Prod.ext (Prod.ext (h x) (grad_per h x)) (hess_per h x)

end

lemma Stock.lc_per (G : B.Stock) : Function.Periodic B.key.lc (tx B.P 0) := by
  intro x
  simp only [Key.lc, Key.state, G.param_per _, lens_j2_per G.base_per _]

variable {v : Show θ} {j : Beam}

namespace Portico

variable (G : B.Portico v j)
include G

lemma phi_per : Function.Periodic j.φ (tx B.P 0) :=
  G.period ▸ G.per.per_φ

lemma cov_per : Function.Periodic (jCov j.φ) (tx B.P 0) :=
  fun x => Prod.ext (grad_per G.phi_per x) (hess_per G.phi_per x)

lemma phi_germ {x : Sp} (hx : x ∈ B.rays 10) :
    j.φ =ᶠ[𝓝 x] B.key.fleet.phase := by
  filter_upwards [G.isOpen_rays.eventually_mem hx] with x hx
  have h : B.fleet.size (B.fleet.label x) < 10 := hx.2.2
  rw [(G.wears.lane hx.2.1).2, amp_small (h.le.trans (by norm_num)), one_mul]
  rfl

lemma phi_grad {x : Sp} (hx : x ∈ B.rays 10) :
    grad j.φ x = grad B.key.fleet.phase x :=
  congrArg Prod.fst (jCov_congr (G.phi_germ hx))

lemma D_change {x : Sp} (hx : x ∈ B.rays 10) (p) :
    B.key.D j.φ p x = B.key.D B.key.fleet.phase p x := by
  simp only [Key.D, G.phi_grad hx]

lemma D_repeats {z : ℂ} {p} (h : Repeats z (tx B.P 0) B.E p)
    (d : ∀ k, ∀ x ∈ B.E, DifferentiableAt ℝ (p k) x) :
    Repeats z (tx B.P 0) B.E (fun k => B.key.D j.φ (p k)) := by
  intro x hx
  simp only [Key.D, G.lc_per _, grad_per G.phi_per _]
  exact ((h.grad G.isOpen_E d x hx).map (dotProductBilin ℝ ℝ _)).neg

end Portico

lemma rays_per_step (G : B.Globe) {w} (x) :
    x + tx B.P 0 ∈ B.rays w ↔ x ∈ B.rays w := by
  rw [← G.step_one, G.rays_add_iff]

namespace Globe

variable (G : B.Globe)
include G

lemma map_mem {y : Sp} {w} (hy : y ∈ B.sleeve i s w) : B.fleet.map i y ∈ B.rays w := by
  rw [← deploy_zero]; exact G.deploy_mem hy _

lemma echo_eq {F : Type} [AddCommGroup F] [Module ℝ F]
    {p q : Duo (Sp → F)} {z : ℂ} {w} (hz : z ≠ 0)
    (hp : Repeats z (tx B.P 0) (B.rays w) p)
    (hq : Repeats z (tx B.P 0) (B.rays w) q)
    (e : ∀ k i s y, y ∈ B.sleeve i s w → p k (B.fleet.map i y) = q k (B.fleet.map i y)) :
    ∀ k x, x ∈ B.rays w → p k x = q k x := by
  intro k x hx
  obtain ⟨i, s, n, y, hy, rfl⟩ := G.address hx
  rw [deploy, G.step_zsmul]
  refine (hp.zsmul hz (rays_per_step G) n _ (G.map_mem hy) k).trans
    (Eq.trans ?_ (hq.zsmul hz (rays_per_step G) n _ (G.map_mem hy) k).symm)
  rw [funext (fun k => e k i s y hy)]

end Globe

lemma sleeve_le {w w'} (h : w ≤ w') : B.sleeve i s w ⊆ B.sleeve i s w' :=
  fun _ hy => ⟨hy.1.trans_le h, hy.2⟩

lemma Portico.D_sun (G : B.Portico v j) {f p r} (h : B.Sun f i s r)
    (e : EqOn (p ∘ B.fleet.map i) r (B.sleeve i s 12)) {y : Sp}
    (hy : y ∈ B.sleeve i s 10)
    (d : DifferentiableAt ℝ p (B.fleet.map i y)) :
    B.key.D j.φ p (B.fleet.map i y) = -f (B.fleet.map i y) := by
  have ht := arc_self (sleeve_le (by norm_num) hy)
  have d₁ := G.core.phase_deriv hy.2.1 hy.2.2.1 d
  have d₂ := h _ hy.1 _ ht
  rw [G.D_change (G.map_mem hy)]
  apply mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero
    (G.core.tc_pos hy.2.2.1 hy.2.1.on.lanes).ne'))
  rw [neg_mul_neg]
  refine d₁.unique (d₂.congr_of_eventuallyEq ?_)
  filter_upwards [G.open_arc.eventually_mem ht] with t ht
  have k := e ht
  rw [Function.comp_apply, Fleet.map_pack] at k
  exact k

/-! ## Global solution with seam data -/

abbrev Phases (B : Board θ) := Duo (PhRaw B.count)

structure Sung (B : Board θ) (pin : Bool) (z : Hy ℂ) (j : Beam)
    (f : Hy (Duo PhaseFn)) (p : Hy B.Phases) : Prop where
  ok : (B.phaseRaw pin z).Ok B.ω.sub 1 p
  eqn : Ev (∀ k, ∀ x ∈ B.rays 10, B.key.D j.φ (p k).1 x = -f k x)

theorem Portico.sung_of_bits (G : B.Portico v j) (hz : B.Allowed pin z)
    {f} (hf : B.PhaseSource z f)
    {p : Hy (Duo (B.Pieces ℝ))}
    {g : Hy (Duo (Fin B.count → Half → Label → ℝ))}
    (hp : ∀ k i s, B.PhaseBit pin B.ω.sub z i s (p k i s) (g k i s))
    (hs : ∀ k i s, Ev (B.Sun (f k) i s (p k i s))) :
    B.Sung pin z j f (B.weavePhase z p g) := by
  have h := G.weavePhase_ok hz.freq_nonzero hp
  have srep := Screen.ok_require.mp (Screen.ok_and.mp hf).2
  refine ⟨h, ?_⟩
  filter_upwards [eventually_all.mpr (fun k => eventually_all.mpr fun i =>
    eventually_all.mpr (hs k i)), phase_ok.mp h |>.2, G.phase_ok_cd hz.freq_nonzero h,
    hz.freq_nonzero, srep] with _ hs e c nz sf
  have d := fun k x hx => (c k x hx).differentiableAt (by decide)
  refine G.echo_eq nz ((G.D_repeats e d).mono inter_subset_left)
    (sf.neg.mono (rays_le (by norm_num))) ?_
  exact fun k i s y hy => G.D_sun (p := (B.weavePhase z p g k).1) (hs k i s)
    (fun _ hy => G.stitch_map z p hy k) hy (d k _ hy.2.2)

set_option backward.isDefEq.respectTransparency.types false in
theorem Portico.sung [RetAPI] (G : B.Portico v j) (hz : B.Allowed pin z)
    {f} (hf : B.PhaseSource z f)
    {target : Half → Slot B.key → Hy (Label → ℝ)}
    (ht : ∀ s q, Stamp B.ω.sub B.trayLabels 1 (target s q)) :
    ∃ p : Hy B.Phases, B.Sung pin z j f p ∧
      ∀ s (q : Slot B.key), Ev (∀ l, B.fleet.size l < 10 →
        (p q.2).1 (B.key.seam q.1 s l) = B.sundance pin (f q.2) q.1 s (target s q) l) := by
  choose a g ha hd he using fun k i s => G.phase_bit (i := i) (s := s) hz hf k (ht s (i,k))
  let A : Hy (Duo (B.Pieces ℝ)) := fun k i s => a k i s
  refine ⟨_, G.sung_of_bits hz hf (p := A) (g := fun k i s => g k i s) ha hd, ?_⟩
  rintro s ⟨i,k⟩
  filter_upwards [he k i s] with _ h
  intro l hl
  rw [← ringlet_map]
  exact (G.stitch_map z A (G.arc_seam (hl.trans (by norm_num))) k).trans (h l hl)

lemma Globe.edge_lane (G : B.Globe) (hT : B.key.Range T) {w} :
    B.key.overlap i T ∩ B.key.lane i s w ⊆ B.rays w := by
  rintro x ⟨hx, l, hon, hl⟩
  exact ⟨G.edge_inside hT hx, hon.lanes, by rwa [G.core.geometry.on_label hon]⟩

lemma Sung.inbox {f p} (h : B.Sung pin z j f p) (G : B.Portico v j)
    (hz : B.Allowed pin z) (hT : B.key.Range T) (s) :
    B.Inbox T f s (fun q => (p q.2).1) := by
  rintro ⟨i,k⟩
  refine ⟨stamp_unit_iff.mp ((G.phase_edge hz hT h.ok k).restrict inter_subset_left), ?_⟩
  filter_upwards [h.eqn] with _ eqn
  intro x hx
  have hr := G.edge_lane hT hx
  have zero : B.key.h B.key.fleet.phase 0 x = 0 := by
    simp [Key.h, symb, boxJet]
  rw [zero, add_zero, ← G.D_change hr]
  exact eqn k x hr

/-- Obligation for a pinned incoming message. It will be conveyed
in the strategy that provides such messages. -/
def SungSeam (B : Board θ) (f : Hy (Duo PhaseFn)) (ψ : Slot B.key → Hy PhaseFn) :=
  ∀ q, Ev (∀ l, B.fleet.size l < 10 →
    ψ q (B.key.seam q.1 .back l) =
      B.cantus q.1 .back (f q.2) (B.ringlet q.1 .back l))

set_option backward.isDefEq.respectTransparency.types false in
theorem Portico.sung_match [RetAPI] (G : B.Portico v j)
    (hz : B.Allowed pin z) (hT : B.key.Range T)
    {f} (hf : B.PhaseSource z f) (ψ : Half → Slot B.key → Hy PhaseFn)
    (inbox : ∀ s, B.Inbox T f s (ψ s)) (pin_ok : pin = true → B.SungSeam f (ψ .back)) :
    B.PhaseReturn pin j.φ z T f (ψ .back) (ψ .out) := by
  obtain ⟨p, h, eh⟩ := G.sung hz hf
    (target := fun s q => ψ s q ∘ B.key.seam q.1 s)
    (fun s q => G.seam_stamp hT (inbox s q).regular)
  refine ⟨p, h.ok, (fun k => h.eqn.mono fun eqn => eqn k), ?_⟩
  intro q
  have edge (s) : Ev (EqOn (p q.2).1 (ψ s q)
      (B.key.overlap q.1 T ∩ B.key.lane q.1 s 10)) := by
    have e := h.inbox G hz hT s q
    refine G.core.phase_unique hT e.regular (inbox s q).regular ?_ ?_
    · filter_upwards [e.eqn, (inbox s q).eqn] with _ e d
      exact fun x hx => add_right_cancel ((e x hx).trans (d x hx).symm)
    · by_cases pa : pin = true ∧ s = .back
      · rcases pa with ⟨hp, rfl⟩
        filter_upwards [eh .back q, pin_ok hp q] with _ e d
        intro l hl
        rw [e l hl, d l hl, sundance, ite_eq_left ⟨hp, rfl⟩]
      · filter_upwards [eh s q] with _ e
        intro l hl
        rw [e l hl, sundance, ite_eq_right pa]; rfl
  filter_upwards [eventually_all.mpr edge] with _ edge
  rintro x ⟨hx, s, hl⟩
  exact (edge s ⟨hx, hl⟩).trans (G.core.combine_lane (fun s => ψ s q) hl).symm

theorem Portico.sung_return [RetAPI] (G : B.Portico v j)
    (hz : B.Allowed pin z) (hT : B.key.Range T)
    {f} (hf : B.PhaseSource z f) {b o}
    (hb : B.Inbox T f .back b) (ho : B.Inbox T f .out o)
    (pin_ok : pin = true → B.SungSeam f b) :
    B.PhaseReturn pin j.φ z T f b o := by
  refine G.sung_match hz hT hf (fun | .back => b | .out => o) ?_ pin_ok
  rintro (_|_) <;> assumption

theorem Portico.sung_choose [RetAPI] (G : B.Portico v j)
    (hz : B.Allowed true z) :
    ∃ P : Hy (Duo PhaseFn) → Hy B.Phases, ∀ f, B.PhaseSource z f →
      B.Sung true z j f (P f) ∧ B.SungSeam f (fun q => (P f q.2).1) := by
  suffices ∀ f : Hy (Duo PhaseFn), ∃ p : Hy B.Phases, B.PhaseSource z f →
      B.Sung true z j f p ∧ B.SungSeam f (fun q => (p q.2).1) from Classical.skolem.mp this
  intro f
  by_cases hf : B.PhaseSource z f
  · obtain ⟨p, h, e⟩ := G.sung hz hf (target := fun _ _ _ => 0) (fun _ _ => Stamp.zero)
    exact ⟨p, fun _ => ⟨h, fun q => by simpa [sundance] using e .back q⟩⟩
  exact ⟨fun _ => 0, fun h => (hf h).elim⟩

/-! ## The pinned incoming phase -/

theorem Sung.incoming (G : B.Stock) (hz : B.Allowed true z)
    {f p} (h : B.Sung true z j f p) (k i) :
    Ev (∀ l, B.fleet.size l < 10 →
      Tendsto (fun t => (p k).1 (B.fleet.place i l t)) atBot (𝓝 0)) := by
  have hp := (phase_ok.mp h.ok).1 k
  filter_upwards [hz.lower, hp.rule, (hp.sleeve i .back).lo] with _ z hp ht
  intro l hl
  obtain ⟨c, hc⟩ := runStd_iff.mp ht 0
  have n := ((G.payment_atBot z).abs).const_mul c
  rw [abs_zero, mul_zero] at n
  apply squeeze_zero_norm' _ n
  filter_upwards [eventually_lt_atBot (B.fleet.cut i .back)] with t ht
  have hy : l.pack t ∈ B.sleeve i .back 12 := by
    rw [G.sleeve_back (by norm_num), Label.unpack_pack, Label.pack_time]
    exact ⟨hl.trans (by norm_num), ht⟩
  simpa only [jnorm_zero, phaseTail, Fleet.map_pack, hp.pinned (.inl rfl),
    Pi.zero_apply, sub_zero, rayFee_eq, Label.pack_time] using (hc _ hy).2

open Branching.Stab.Port SmoothBranching.Stab.Port Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control MeasureTheory

/-!
## Matching long reads

For the pinned game we must account for changes in eikonal phase
from all the way back. Keeping the label fixed, let `p` be the
pinned solution difference along the lane, and `w` the phase
motion correction. Thus `p` tends to zero; `w` agrees with the corner
term at the remote end and vanishes at the seam.
The equation for `p-w` has exactly the RHS of the Sky reading.
-/

private lemma collects {p w f corner : ℝ → ℝ} {s t y : ℝ}
    (hst : s ≤ t)
    (hp : Tendsto p atBot (𝓝 0))
    (past : w =ᶠ[atBot] corner) (ws : w s = 0)
    (d : ∀ u ≤ s, HasDerivAt (fun v => p v - w v) (f u) u)
    (hint : ∀ u ≤ t, IntervalIntegrable f volume u t)
    (read : Tendsto (fun u => -corner u + ∫ v in u..t, f v) atBot (𝓝 y)) :
    p s = y - ∫ v in s..t, f v := by
  rw [eq_sub_iff_add_eq]
  symm
  apply tendsto_nhds_unique read
  rw [← sub_zero (p s + _)]
  refine (hp.const_sub _).congr' ?_
  filter_upwards [eventually_le_atBot s, past] with u hu hw
  have h := (hint u (hu.trans hst)).trans (hint s hst).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals h (hint s hst),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ hx =>
      d _ ((uIcc_of_le hu ▸ hx).2)) h, ws, hw]
  ring

def phaseMotion (B : Board θ) (j : Beam) (a : Song θ) (x : Sp) :=
  fderiv ℝ j.φ x (B.move (fun t => (a.slots t).frame) x)

lemma Portico.motion_d (G : B.Portico v j) {a : Song θ}
    (d : Differentiable ℝ (fun t => (a.slots t).frame)) {x}
    (hx : x ∈ B.rays 10) :
    DifferentiableAt ℝ (B.phaseMotion j a) x := by
  have c : ContDiffAt ℝ ∞ j.φ x :=
    (G.core.geometry.smoothD.phase hx.2.1 hx.1.1).congr_of_eventuallyEq (G.phi_germ hx)
  unfold phaseMotion
  simp only [move_eq]
  exact ((c.fderiv_right (m := ∞) (by decide)).differentiableAt (by decide)).clm_apply
    (G.moveL_cd.contDiffAt.differentiableAt (by decide) |>.clm_apply
      ((d _).comp _ ((differentiable_apply 0) x)))

variable {l : Label} {t : ℝ}

structure Dawn (B : Board θ) (i : Fin B.count) (l : Label) (t : ℝ) : Prop where
  pass : B.fleet.Pass i .back l t
  ray : B.fleet.place i l t ∈ B.rays 10

namespace Globe

variable (G : B.Globe) (hl : B.fleet.size l < 10)
include G hl

lemma sleeve_dawn (ht : t ≤ B.fleet.seam i .back) :
    l.pack t ∈ B.sleeve i .back 10 := by
  have h := G.past_open.past (G.arc_seam (hl.trans (by norm_num))) ht
  exact ⟨by simpa, h.2⟩

lemma dawn (ht : t ≤ B.fleet.seam i .back) : B.Dawn i l t := by
  have h := G.sleeve_dawn hl ht
  exact ⟨by simpa using h.2.1, by simpa using G.map_mem h⟩

lemma dawn_time : B.fleet.seam i .back ≤ (B.fleet.sky i l).t := by
  have a := (G.dawn (i := i) hl le_rfl).pass.side
  rw [Half.sign] at a
  linarith

lemma dawn_lamp (i) : ∀ᶠ t in atBot, B.lamp (B.fleet.place i l t) = 1 := by
  apply eventually_iff_near.mpr
  intro t ht
  have hs := (ht.ev (eventually_le_atBot (B.fleet.seam i .back))).mono (G.sleeve_dawn hl)
  have hd := (G.rayD_iff_coord hs (.of_forall (B.deploy_zero ..))).mp
    (G.rayD_tiny.mpr ht)
  have hb : Ev (B.fleet.map i (l.pack t) ∈ B.band) := by
    by_contra hn
    exact G.large_flat ((hs.and (ev_not.mpr hn)).mono fun ⟨hs, hn⟩ =>
      ⟨⟨hs.2.2, hn⟩, (G.map_mem hs).2.1⟩) hd
  simp only [Fleet.map_pack] at hb
  exact hb.mono fun h => (G.lamp_on (subset_closure (B.band_subset h))).eq_of_nhds

end Globe

namespace Portico

variable (G : B.Portico v j)
include G

lemma sky_force (a : Song θ) :
    (v.portVary a).1 = Sky.variation B.key.base a.u.uncurry := by
  rw [show B.key.base = v.u.uncurry by
    change B.τ.u.uncurry = _
    rw [G.take]]
  rfl

omit G in
private lemma dot_corner (g : Bichar.Met) (z : Sky) (e : V 3) :
    tx 0 e ⬝ᵥ z.cov g = z.2 ⬝ᵥ e := by
  rw [dotProduct_comm z.2, Sky.cov, Bichar.wav, dotProduct, Fin.sum_univ_succ]
  simp; rfl

lemma motion_corner (a : Song θ) (h : B.Dawn i l t)
    (hlamp : B.lamp (B.fleet.place i l t) = 1) :
    B.phaseMotion j a (B.fleet.place i l t) =
      Sky.corner (fun t => (v.slots t).frame) (v.portVary a).2 (B.fleet.fly i l t) := by
  let x := B.fleet.place i l t
  have grad : grad j.φ x = (B.fleet.fly i l t).cov B.fleet.g :=
    (G.phi_grad h.ray).trans (G.fleet_core.k_fly h.pass.on)
  rw [phaseMotion, move_eq, moveL_apply, hlamp, one_smul, fderiv_apply_eq_sum_pd]
  change tx 0 _ ⬝ᵥ SmoothBranching.grad j.φ x = _
  have hf : (fun t => (v.slots t).frame) = B.frame := by
    unfold frame
    rw [G.take]
  rw [grad, dot_corner, hf]
  rfl

lemma motion_seam (a : Song θ) (hT : B.key.Range T) (hl : B.fleet.size l < 10) :
    B.phaseMotion j a (B.key.seam i .back l) = 0 := by
  rw [phaseMotion, G.move_off _ (G.edge_off hT (G.seam_lane hT (by norm_num) hl).1), map_zero]

lemma dawn_deriv {a : Song θ} (da : Differentiable ℝ (fun t => (a.slots t).frame))
    (h : B.Dawn i l t)
    {p q} (dp : DifferentiableAt ℝ p (B.fleet.place i l t))
    (dq : DifferentiableAt ℝ q (B.fleet.place i l t))
    (eqn : B.key.D j.φ p (B.fleet.place i l t) - B.key.D j.φ q (B.fleet.place i l t) =
      -B.songDrift j.φ a (B.fleet.place i l t)) :
    HasDerivAt (fun u => p (B.fleet.place i l u) - q (B.fleet.place i l u) -
        B.phaseMotion j a (B.fleet.place i l u))
      (Sky.rhs B.fleet.g (v.portVary a).1 (B.fleet.fly i l t)) t := by
  let x := B.fleet.place i l t
  let w := B.phaseMotion j a
  have deriv (f) (d : DifferentiableAt ℝ f x) :
      HasDerivAt (fun t => f (B.fleet.place i l t)) (-(B.key.tc x)⁻¹ * B.key.D j.φ f x) t := by
    rw [G.D_change h.ray]
    exact G.core.phase_deriv h.pass h.ray.1.1 d
  have e := ((deriv p dp).sub (deriv q dq)).sub (deriv w (G.motion_d da h.ray))
  change B.key.D j.φ p x - B.key.D j.φ q x =
    -(B.key.h j.φ a.u.uncurry x - B.key.D j.φ w x) at eqn
  rw [← mul_sub, ← mul_sub, eqn, neg_sub, sub_right_comm (B.key.D j.φ w x), sub_self, zero_sub,
    neg_mul_neg] at e
  have hr : Sky.rhs B.fleet.g (v.portVary a).1 (B.fleet.fly i l t) =
      (B.key.tc x)⁻¹ * B.key.h j.φ a.u.uncurry x := by
    rw [G.sky_force, Key.h, G.phi_grad h.ray]
    exact G.core.rhs_eq h.pass h.ray.1.1 _
  rw [hr]; exact e

set_option backward.isDefEq.respectTransparency.types false in
lemma dawn_reward (hT : B.key.Range T) (hl : B.fleet.size l < 10)
    {a : Song θ} (da : Differentiable ℝ (fun t => (a.slots t).frame))
    {p q} (dp : ∀ x ∈ B.rays 10, DifferentiableAt ℝ p x)
    (dq : ∀ x ∈ B.rays 10, DifferentiableAt ℝ q x)
    (eqn : ∀ x ∈ B.rays 10, B.key.D j.φ p x - B.key.D j.φ q x = -B.songDrift j.φ a x)
    (past : Tendsto (fun t => p (B.fleet.place i l t) - q (B.fleet.place i l t)) atBot (𝓝 0))
    {y : ℝ}
    (read : Sky.Reads B.fleet.g (fun t => (v.slots t).frame) (v.portVary a)
      (B.fleet.sky i l) y) :
    p (B.key.seam i .back l) =
      q (B.key.seam i .back l) + y - B.key.readShort i a.u.uncurry l := by
  rw [add_sub_assoc, ← sub_eq_iff_eq_add', Key.readShort, ← G.sky_force]
  refine collects (G.dawn_time hl) past ?_ (w := fun t => B.phaseMotion j a (B.fleet.place i l t))
    (G.motion_seam a hT hl) ?_ read.integrable read.tendsto
  · filter_upwards [eventually_le_atBot (B.fleet.seam i .back), G.dawn_lamp hl i] with t ht lamp
    exact G.motion_corner a (G.dawn hl ht) lamp
  intro t ht
  have h := G.dawn hl ht
  exact G.dawn_deriv da h (dp _ h.ray) (dq _ h.ray) (eqn _ h.ray)

end Portico

lemma duty_label_size (B : Board θ) {δ r : Hy ℝ} (hd : δ ≺ 1) (hr : r ≺ 1)
    {w : ℝ} (hw : 0 < w) :
    Ev (∀ l ∈ duty δ r, B.fleet.size l < w) := by
  have hh : B.fleet.size 0 < w := by simpa [Fleet.size]
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp
    (((B.fleet.cd_size (m := ∞)).continuous.tendsto 0) (gt_mem_nhds hh))
  filter_upwards [(near_zero_iff.mpr hd).ev (gt_mem_nhds he),
    (near_zero_iff.mpr hr).ev (gt_mem_nhds he)] with _ hd hr
  intro l hl
  apply hb
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  exact ⟨hl.1.trans_lt hd, hl.2.trans_lt hr⟩

private lemma collects_zero {p : ℝ → ℝ} {s} (hp : Tendsto p atBot (𝓝 0))
    (d : ∀ u ≤ s, HasDerivAt p 0 u) : p s = 0 := by
  refine tendsto_nhds_unique tendsto_const_nhds (hp.congr' ?_)
  filter_upwards [eventually_le_atBot s] with u hu
  symm
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun _ => (0:ℝ)) (fun _ hx => d _ ((uIcc_of_le hu ▸ hx).2))
      intervalIntegrable_const]
  simp

/-- Phase transport in both games. -/
theorem Portico.phase [RetAPI] (G : B.Portico v j) :
    B.PhasePlayer v j.φ where
  free hz hT hf hb ho := G.sung_return hz hT hf hb ho (by simp)
  pin hz hT := by
    obtain ⟨P, hP⟩ := G.sung_choose hz
    have box := fun f hf => (hP f hf).1.inbox G hz hT .back
    refine ⟨fun f q => (P f q.2).1, fun hf => box _ hf,
      fun hf ho => G.sung_return hz hT hf (box _ hf) ho (fun _ => (hP _ hf).2), ?_, ?_⟩
    · intro f δ r hf hd hr eqn q
      have h := (hP f hf).1
      filter_upwards [eqn q.2, h.eqn, h.incoming G.toStock hz q.2 q.1,
        G.phase_ok_cd hz.freq_nonzero h.ok, B.duty_label_size hd hr (show (0:ℝ)<10 by norm_num)]
        with _ zero e past c duty l hl
      refine collects_zero (past l (duty l hl)) (fun t ht => ?_)
      have r := G.dawn (duty l hl) ht
      have d := G.core.phase_deriv r.pass r.ray.1.1
        ((c q.2 _ r.ray.1).differentiableAt (by decide))
      erw [← G.D_change r.ray, e _ _ r.ray, zero r.ray, Pi.zero_apply, neg_zero, mul_zero] at d
      exact d
    intro f g δ r song hf hg hd hr eqn d read q
    have h := (hP f hf).1
    have h' := (hP g hg).1
    filter_upwards [eqn q.2, d q.2, read q.2 q.1, h.eqn, h'.eqn,
      h.incoming G.toStock hz q.2 q.1, h'.incoming G.toStock hz q.2 q.1,
      G.phase_ok_cd hz.freq_nonzero h.ok, G.phase_ok_cd hz.freq_nonzero h'.ok,
      B.duty_label_size hd hr (show (0:ℝ)<10 by norm_num)]
      with _ drift d read e e' past past' c c' duty
    intro l hl
    have hs := duty l hl
    refine G.dawn_reward hT hs d
      (fun x hx => (c' q.2 x hx.1).differentiableAt (by decide))
      (fun x hx => (c q.2 x hx.1).differentiableAt (by decide)) ?_ ?_ (read l hl)
    · intro x hx
      rw [e' _ _ hx, e _ _ hx, ← drift hx, Pi.sub_apply, neg_sub_neg, neg_sub]
    · simpa using (past' l hs).sub (past l hs)

end

/-!
# Wave transport: global equation and matching by the seam

For exterior waves already assembled with echo:

* `Portico.bores` passes from the sleeve equation to the global
  wave equation.
* `Reed` gives other properties of a good single-channel wave.
  Its edge components `shade` are legal waves for the matching game,
  with uniqueness from seam values (`Reed` lemmas).

For the wave player (`Portico.wave`), we need two building blocks:
to emit a prescribed outgoing seam signal, and the source-driven
particular solution (by finite sampling). Together with the
general tools this gives exact matching to the interior wave
messages.
-/

variable {B : Board θ} {i : Fin B.count} {s : Half} {β : Budget} {n : ℕ}
  {T : ℝ} {v : Show θ} {j : Beam}

/-! ## Wave operator on echoes -/

lemma W_in_dark {φ : Scalar} {a : WaveFn} {w}
    (h : a =ᶠ[𝓝 w] 0) : B.key.W φ a w = 0 := by
  rw [Key.W, jFast_congr h, jFast_zero, ← LC.transportL_apply]
  exact map_zero _

lemma Globe.repeat_fast (G : B.Globe) {z : ℂ} {a : Duo WaveFn}
    (h : Repeats z (tx B.P 0, 0) (padded B.E) a)
    (c : ∀ k, ∀ w ∈ padded B.E, ContDiffAt ℝ ∞ (a k) w) :
    Repeats z (tx B.P 0, 0) (padded B.E) (fun k => jFast (a k)) := by
  have o : IsOpen (padded B.E) := G.isOpen_E.preimage continuous_fst
  have d := h.fderiv o (fun k w hw => (c k w hw).differentiableAt (by decide))
  have e := d.fderiv o fun k w hw =>
    ((c k w hw).fderiv_right (m := ∞) (by decide)).differentiableAt (by decide)
  obtain ⟨L,hL⟩ := reads_jFast (E := Ten ℝ)
  exact ((h.prodMk (d.prodMk e)).clm L).congr (fun w hw => (G.E_per w.1).mpr hw)
    (fun k _ hw => hL ((c k _ hw).of_le (by decide)))

lemma Portico.W_repeats (G : B.Portico v j) {z : ℂ} {a}
    (h : Repeats z (tx B.P 0, 0) (padded B.E) a)
    (c : ∀ k, ∀ w ∈ padded B.E, ContDiffAt ℝ ∞ (a k) w) :
    Repeats z (tx B.P 0, 0) (padded B.E) (fun k => B.key.W j.φ (a k)) := by
  have g := (G.repeat_fast h c).snd.fst
  exact g.apply_clm (L := fun w => (B.key.lc w.1).transportL (jCov j.φ w.1)) fun w _ => by
    simp only [Prod.fst_add, G.lc_per _, G.cov_per _]

lemma Portico.W_change (G : B.Portico v j) {x : Sp} (hx : x ∈ B.rays 10) (a t) :
    B.key.W j.φ a (x,t) = B.key.W B.key.fleet.phase a (x,t) := by
  unfold Key.W
  simp only [jCov_congr (G.phi_germ hx)]

/-! ## From sleeve equations to the exterior -/

/-- A piece satisfies the ray equation with forcing `f` (already
normalized to time transport). -/
def Bore (B : Board θ) (i : Fin B.count) (s : Half) (f a : WaveFn) :=
  ∃ u : WaveFn,
    (∀ y ∈ B.sleeve i s 12, ∀ t, HasDerivAt (fun t => a (y,t)) (u (y,t)) t) ∧
    ∀ l, ∀ τ ∈ B.arc i s l, ∀ t, HasDerivAt (fun r => u (l.pack r, t))
      (B.rop i l τ *ᵥ u (l.pack τ, t) + f (l.pack τ, t)) τ

lemma Bore.congr {f a f' a'} (h : B.Bore i s f a)
    (ef : EqOn f f' (padded (B.sleeve i s 12))) (ea : EqOn a a' (padded (B.sleeve i s 12))) :
    B.Bore i s f' a' := by
  obtain ⟨u, d, e⟩ := h
  refine ⟨u, fun y hy t => (d y hy t).congr_of_eventuallyEq
      (.of_forall fun v => (ea (x := (y,v)) hy).symm), ?_⟩
  intro l τ h t
  rw [← ef (x := (l.pack τ,t)) h]
  exact e l τ h t

lemma Bore.add {f a g b} (h : B.Bore i s f a) (h' : B.Bore i s g b) :
    B.Bore i s (f + g) (a + b) := by
  obtain ⟨u, d, e⟩ := h
  obtain ⟨w, d', e'⟩ := h'
  refine ⟨u + w, fun y hy t => (d y hy t).add (d' y hy t), ?_⟩
  intro l τ h t
  simp only [Pi.add_apply]
  rw [Matrix.mulVec_add, add_add_add_comm]
  exact (e l τ h t).add (e' l τ h t)

lemma Bore.zero : B.Bore i s 0 0 :=
  ⟨0, fun _ _ _ => hasDerivAt_const _ 0,
    fun _ τ _ _ => by simpa using hasDerivAt_const τ (0 : Ten ℝ)⟩

def ink (B : Board θ) (i : Fin B.count) (f : WaveFn) : WaveFn :=
  fun w => (B.key.tc (B.fleet.map i w.1))⁻¹ • -B.lay i f w

lemma ink_zero (B : Board θ) (i) : B.ink i 0 = 0 := by funext _; simp [ink, lay]

lemma Globe.W_bore (G : B.Globe)
    {a} (c : ∀ w ∈ padded B.E, ContDiffAt ℝ ∞ a w)
    {f} (h : B.Bore i s (B.ink i f) (B.lay i a))
    {l : Label} {τ} (hτ : τ ∈ B.arc i s l) (t) :
    B.key.W B.key.fleet.phase a (B.fleet.place i l τ, t) =
      - f (B.fleet.place i l τ, t) := by
  obtain ⟨u, d, e⟩ := h
  have eq {r} (hr : r ∈ B.arc i s l) :
      dTheta a (B.fleet.place i l r, t) = u (l.pack r, t) := by
    rw [← Fleet.map_pack]
    exact (Key.theta_deriv ((c _ hr.2.2).differentiableAt (by decide))).unique (d _ hr t)
  have hp : B.fleet.Pass i s l τ := by simpa using hτ.2.1
  have hx : B.fleet.place i l τ ∈ B.E := by simpa using hτ.2.2
  have g := G.core.wave_deriv hp hx.1 (c (_, t) hx)
  dsimp only at g
  have z := e l τ hτ t
  simp only [ink, lay, Fleet.map_pack] at z
  rw [← eq hτ] at z
  have he := g.unique (z.congr_of_eventuallyEq ((G.open_arc.eventually_mem hτ).mono fun _ => eq))
  exact smul_right_injective _ (inv_ne_zero (G.core.tc_pos hx.1 hp.on.lanes).ne') (add_left_cancel he)

lemma Globe.dark_germ (G : B.Globe) {a} (h : B.BeamLit 1 a)
    {x} (hx : x ∈ B.E) (hn : x ∉ B.rays 10) (t) :
    a =ᶠ[𝓝 (x,t)] 0 :=
  ((continuous_fst.tendsto (x,t)).eventually
    (G.away_lanes hx hn (show (1:ℝ)<10 by norm_num) (by norm_num))).mono
    fun _ hy => h _ hy.1 hy.2 _

theorem Portico.bores (G : B.Portico v j) {z : ℂ} (hz : z ≠ 0)
    {f a : Duo WaveFn}
    (ef : Repeats z (tx B.P 0, 0) (padded B.E) f)
    (ea : Repeats z (tx B.P 0, 0) (padded B.E) a)
    (sf : ∀ k, B.BeamLit 1 (f k)) (sa : ∀ k, B.BeamLit 1 (a k))
    (c : ∀ k, ∀ w ∈ padded B.E, ContDiffAt ℝ ∞ (a k) w)
    (h : ∀ k i s, B.Bore i s (B.ink i (f k)) (B.lay i (a k))) :
    ∀ k, ∀ w ∈ padded B.E, B.key.W j.φ (a k) w = -f k w := by
  rintro k ⟨x,t⟩ hx
  by_cases hn : x ∉ B.rays 10
  · rw [W_in_dark (G.dark_germ (sa k) hx hn t),
      (G.dark_germ (sf k) hx hn t).eq_of_nhds]
    exact (neg_zero).symm
  have m : MapsTo (fun x => (x,t)) (B.rays 10) (padded B.E) := fun _ hx => hx.1
  have n : ∀ x ∈ B.rays 10, (x + tx B.P 0, t) = (x,t) + (tx B.P 0, 0) :=
    fun _ _ => Prod.ext rfl (add_zero _).symm
  refine G.echo_eq hz ((G.W_repeats ea c).comp m n) (ef.neg.comp m n) ?_ k x (not_not.mp hn)
  intro k i s y hy
  rw [G.W_change (G.map_mem hy)]
  exact G.W_bore (c k) (h k i s) (arc_self (sleeve_le (by norm_num) hy)) t

/-! ## Reeds and edge messages -/

structure Reed (B : Board θ) (β : Budget) (n : ℕ) (a : Hy WaveFn) : Prop where
  cd : Ev (∀ w ∈ padded B.E, ContDiffAt ℝ ∞ a w)
  edge {T : ℝ} : B.key.Range T → ∀ i, Stamp β (padded (B.key.overlap i T)) 1 a
  musical : ∃ m, Ev (∀ x ∈ B.E, Musical m n (fun t => a (x,t)))
  support {w} : 0 < w → Ev (B.BeamLit w a)

open Classical in
def shade (B : Board θ) (i) (s) (a : WaveFn) (w) :=
  if w.1 ∈ B.key.lane i s 10 then a w else 0

namespace Globe
open SmoothBranching.Ultra.Extensions

variable (G : B.Globe)
include G

lemma edge_in_lane (hT : B.key.Range T) {x} (hx : x ∈ B.key.overlap i T)
    {w} (hr : x ∈ B.rays w) : ∃ s, x ∈ B.key.lane i s w :=
  (G.core.geometry.on_diamond hr.2.1
    (B.fleet.diamond_mono i (range_lt hT).le hx.1)).imp
    fun _ hon => ⟨_, hon, hr.2.2⟩

lemma shade_germ_on (hT : B.key.Range T) {y} (a)
    (hy : y ∈ padded (B.key.overlap i T ∩ B.key.lane i s 10)) :
    B.shade i s a =ᶠ[𝓝 y] a :=
  ((continuous_fst.tendsto y).eventually
    ((G.core.side_open i hT s 10).eventually_mem hy)).mono fun _ hy => ite_eq_left hy.2

lemma shade_germ (hT : B.key.Range T) {a} (h : B.BeamLit 1 a)
    {y} (hy : y ∈ padded (B.key.overlap i T)) :
    B.shade i s a =ᶠ[𝓝 y] a ∨ B.shade i s a =ᶠ[𝓝 y] 0 := by
  by_cases hr : y.1 ∈ B.rays 10
  · obtain ⟨r, hl⟩ := G.edge_in_lane hT hy hr
    by_cases e : s = r
    · exact .inl (G.shade_germ_on hT a ⟨hy, e ▸ hl⟩)
    exact .inr (((continuous_fst.tendsto y).eventually
      ((G.core.side_open i hT r 10).eventually_mem ⟨hy, hl⟩)).mono
       fun _ hy => ite_eq_right fun hs => e (G.core.unique_side hs hy.2))
  right
  have hh : a =ᶠ[𝓝 y] 0 := G.dark_germ h (G.edge_inside hT hy) hr y.2
  filter_upwards [hh] with z hz
  simp [shade, hz]

private lemma shade_runs (hT : B.key.Range T) {a : Hy WaveFn}
    (h : Runs β (padded (B.key.overlap i T)) 1 a) (lit : Ev (B.BeamLit 1 a)) :
    Runs β (padded (B.key.overlap i T)) 1 (B.shade i s a) := by
  intro y hy
  rcases ev_or.mp ((lit.and hy).mono fun ⟨l, hy⟩ => G.shade_germ (s := s) hT l hy) with g|g
  · exact (h y hy).congr g
  · exact AllJetAt.zero.congr g

lemma shade_join (hT : B.key.Range T) {a} (h : B.BeamLit 1 a) :
    EqOn a (B.shade i .back a + B.shade i .out a) (padded (B.key.overlap i T)) := by
  rintro ⟨x,t⟩ hx
  simp only [shade, Pi.add_apply]
  split_ifs with hb ho
  · cases G.core.unique_side hb ho
  · rw [add_zero]
  · rw [zero_add]
  rw [zero_add]
  refine h x (G.edge_inside hT hx) (fun hr => ?_) t
  rcases G.edge_in_lane hT hx (rays_le (show (1:ℝ) ≤ 10 by norm_num) hr) with ⟨_|_, hl⟩ <;>
    contradiction

lemma label_tiny {l : Hy Label} :
    Near (𝓝 0) l ↔ ∀ c : ℝ, 0 < c → Ev (B.fleet.size l < c) := by
  have t := (B.fleet.cd_size (m := ∞)).continuous
  refine ⟨fun n c hc => n.ev ((t.tendsto _).eventually
    (gt_mem_nhds (by simpa [Fleet.size] using hc))), fun h => ?_⟩
  obtain ⟨u, -, n⟩ := G.labels_compact.exists_near
    ((h 12 (by norm_num)).mono fun hu => hu.le)
  by_cases hu : u = 0
  · exact hu ▸ n
  have hp : 0 < B.fleet.size u := by
    unfold Fleet.size
    refine div_pos ?_ (sq_pos_of_pos G.fleet_core.width_pos)
    by_cases a : u.1 = 0
    · have b := rad_pos_iff.mpr (fun b => hu (Prod.ext a b))
      positivity
    · positivity
  obtain ⟨c, hc, hs⟩ := exists_between hp
  obtain ⟨_, h, h'⟩ := ((h c hc).and
    (n.ev ((t.tendsto _).eventually (lt_mem_nhds hs)))).exists
  exact (h.asymm h').elim

end Globe

namespace Reed

variable {a : Hy WaveFn} (h : B.Reed β n a) (hT : B.key.Range T)
include h hT

set_option backward.isDefEq.respectTransparency.types false in
theorem message (G : B.Globe) :
    B.key.WaveAt i T n β s (B.shade i s a) where
  regular := by
    have d := h.edge hT i
    have l := h.support zero_lt_one
    refine stamp_unit_iff.mp ⟨Globe.shade_runs G hT d.hi l, ?_⟩
    filter_upwards [d.lo, l] with _ d l using Globe.shade_runs G hT d (.of_forall l)
  musical := by
    obtain ⟨m, hm⟩ := h.musical
    refine ⟨m, hm.mono fun h x hx => ?_⟩
    simp only [shade]
    by_cases e : x ∈ B.key.lane i s 10
    · simp only [ite_eq_left e]; exact h x (G.edge_inside hT hx)
    · simp only [ite_eq_right e]; exact .zero
  support y hy nz := by
    refine ⟨B.key.fleet.label y.1, G.label_tiny.mpr (fun c hc => ?_), nz.mono ?_⟩
    · filter_upwards [h.support hc, hy, nz] with _ l hy nz
      by_cases e : y.1 ∈ B.rays c
      · exact e.2.2
      exfalso; apply nz
      rw [shade]
      split
      · exact l _ (G.edge_inside hT hy) e _
      · rfl
    · intro _ nz
      obtain ⟨_, hon, _⟩ : y.1 ∈ B.key.lane i s 10 :=
        of_not_not (fun h => nz (ite_eq_right h))
      change B.key.fleet.On i s (B.key.fleet.label y.1) y.1
      rwa [G.core.geometry.on_label hon]

omit h in
theorem shade_E (G : B.Portico v j) {y} (a)
    (hy : y ∈ padded (B.key.overlap i T ∩ B.key.lane i s 10)) :
    B.key.W B.key.fleet.phase (B.shade i s a) y = B.key.W j.φ a y := by
  have k := G.shade_germ_on hT a hy
  rcases y with ⟨x,t⟩
  rw [G.W_change (G.edge_lane hT hy), Key.W, Key.W, jFast_congr k]

/-- If equations agree with a pair of incoming and outgoing messages,
we have an exact match to them provided the seam matches. -/
theorem matching (G : B.Portico v j) {γ : Budget} {b : Half → Hy WaveFn}
    (msg : ∀ s, B.key.WaveAt i T n γ s (b s))
    (eqn : ∀ s, Ev (EqOn (B.key.W j.φ a) (B.key.W B.key.fleet.phase (b s))
      (padded (B.key.overlap i T ∩ B.key.lane i s 10))))
    (seam : ∀ s, Ev (∀ l, B.fleet.size l < 10 → ∀ t,
      a (B.key.seam i s l, t) = b s (B.key.seam i s l, t))) :
    Ev (EqOn a (b .back + b .out) (padded (B.key.overlap i T))) := by
  have e (s) : Ev (EqOn (B.shade i s a) (b s) (padded (B.key.overlap i T))) := by
    refine G.core.wave_unique hT (message h hT G.toGlobe) (msg s)
      ((eqn s).mono fun e _ hy => (shade_E hT G a hy).trans (e hy))
      ((seam s).mono fun e l hl t => ?_)
    exact (G.shade_germ_on hT a (G.seam_lane hT (by norm_num) hl)).eq_of_nhds.trans (e l hl t)
  filter_upwards [e .back, e .out, h.support zero_lt_one] with _ eb eo l
  intro y hy
  exact (G.shade_join hT l hy).trans (congrArg₂ (· + ·) (eb hy) (eo hy))

end Reed

/-! ## The outgoing free solution -/

/-- Propagate a message by taking its outgoing seam data and
transporting exactly. -/
def gust (B : Board θ) (i : Fin B.count) (m : WaveFn) : WaveFn :=
  fun y => B.reelF i y.1 *ᵥ m (B.key.seam i .out (Label.unpack y.1), y.2)

lemma gust_seam (B : Board θ) (i m l t) :
    B.gust i m (B.ringlet i .out l, t) = m (B.key.seam i .out l, t) := by
  simp [gust, reelF, ringlet, Micro.ampAlong_self]

namespace Stock
open SmoothBranching.Micro.Extensions

variable (G : B.Stock) {pin : Bool} {z : Hy ℂ}
include G

private lemma gust_cost (hz : B.Allowed pin z) (hT : B.key.Range T) {a : Hy WaveFn}
    (h : Runs β (padded (B.key.overlap i T)) 1 a) :
    Runs β (padded (B.sleeve i .out 12)) (B.rayFeeA z B.beamRemainder) (B.gust i a) := by
  intro y hy
  have hl : Ev (B.fleet.size (Label.unpack y.1) < 12) := hy.mono fun h => h.1
  have hx := hl.mono fun h => (G.seam_lane (i := i) (s := .out) hT (by norm_num) h).1
  have k := (Globe.route_unpack y.1).trans (.of_jet (G.core.seam_tame i .out _ hl))
  have d := (k.withRight y.2).pull (h _ hx)
  have e := (JetRoute.fst (y := y.2)).pull (G.reelF_runs (β := β) y.1 hy)
  refine (e.bilinear mulVecB d).mono ?_
  simp only [Pi.one_apply, mul_one]
  exact β.of_bound (G.rayFee_out hz.diffraction _ hy).2

lemma gust_bore (hT : B.key.Range T) {a}
    (c : ∀ y ∈ padded (B.key.overlap i T), ContDiffAt ℝ ∞ a y) :
    B.Bore i .out 0 (B.gust i a) := by
  refine ⟨B.gust i (dTheta a), ?_, ?_⟩
  · intro y hy t
    have hm := (G.seam_lane (i := i) (s := .out) hT (by norm_num) hy.1).1
    exact (mulVecB (B.reelF i y)).hasFDerivAt.comp_hasDerivAt t
      (Key.theta_deriv ((c _ hm).differentiableAt (by decide)))
  · intro l τ ht t
    have k := (G.reel_deriv ht).cmat_vec
      (hasDerivAt_const τ (dTheta a (B.key.seam i .out l, t)))
    simp only [gust, Label.unpack_pack, Pi.zero_apply, Matrix.mulVec_mulVec]
    rwa [Matrix.mulVec_zero] at k

lemma thin_edge {a : Hy WaveFn} (h : B.key.WaveAt i T n β s a)
    {w : ℝ} (hw : 0 < w) :
    Ev (∀ y ∈ padded (B.key.overlap i T), y.1 ∉ B.key.lane i s w → a y = 0) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun hn => ?_
  by_contra hnz
  obtain ⟨l, hl, ho⟩ := h.support y hy (ev_not.mpr hnz)
  apply ev_not.mp hn
  filter_upwards [ho, G.label_tiny.mp hl w hw] with _ ho hl using ⟨l, ho, hl⟩

lemma thin_seam (hT : B.key.Range T) {a : Hy WaveFn} (h : B.key.WaveAt i T n β s a)
    {w : ℝ} (hw : 0 < w) :
    Ev (∀ l ∈ B.trayLabels, w ≤ B.fleet.size l → ∀ t, a (B.key.seam i s l, t) = 0) := by
  filter_upwards [G.thin_edge h hw] with _ thin
  intro l hl hw t
  have hlt : B.fleet.size l < 16 := lt_trans hl (by norm_num)
  refine thin _ (G.core.seam_overlap i s hT hlt) ?_
  rintro ⟨u, hon, hu⟩
  rw [← G.core.geometry.on_label hon,
    G.core.geometry.on_label (G.core.seam_on i s hlt)] at hu
  exact hu.not_ge hw

lemma gust_spec (hz : B.Allowed pin z) (hT : B.key.Range T)
    {a : Hy WaveFn} (h : B.key.WaveAt i T n β .out a) {m}
    (hm : Ev (∀ x ∈ B.key.overlap i T, Musical m n (fun t => a (x,t)))) :
    B.AmpBit m n β z i .out (B.gust i a) ∧
      Ev (B.Bore i .out 0 (B.gust i a)) := by
  have d := stamp_unit_iff.mpr h.regular
  refine ⟨⟨⟨G.gust_cost hz hT d.hi, ?_⟩, ?_, ?_⟩,
    d.cd.mono (G.gust_bore hT)⟩
  · filter_upwards [hz.freezeFreq, d.lo] with _ hz d using G.gust_cost hz hT d
  · intro w hw
    filter_upwards [G.thin_seam hT h hw] with _ thin
    intro y hy hle t
    simp only [gust, thin _ hy.1 hle, Matrix.mulVec_zero]
  · filter_upwards [hm] with _ hm
    intro y hy
    exact (hm _ (G.seam_lane (s := .out) hT (by norm_num) hy.1).1).clm
      (F := Ten ℝ) (mulVecB (B.reelF i y))

end Stock

/-! ## Particular solution

Use finite sampling in angle, preserving the musical range.
-/

lemma bell_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hc : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*π)) (t : Hy ℝ) :
    AllJetAt β 1 f t := by
  choose k hk using fun t => (existsUnique_add_zsmul_mem_Ico
    (show 0 < 2*π by positivity) t 0).exists
  let a : Hy ℝ := k t • (2*π)
  have hu : Ev (a + t ∈ Icc 0 (0+2*π)) :=
    .of_forall (by intro; rw [add_comm a]; exact Ico_subset_Icc_self (hk t))
  refine (AllJetAt.comp_add_left a (.of_compact isCompact_Icc
    (fun _ _ => hc.contDiffAt) hu)).congr ?_
  exact .of_forall (.of_forall fun u => by
    change f u = f (a + u); rw [add_comm]; exact (hp.zsmul _ _).symm)

variable {m : ℕ}

def lowNote (n) (l : Trig.Index m) :=
  (Musical.musical_wt n l).exists_antideriv.choose

lemma lowNote_spec (n) (l : Trig.Index m) :
    Musical m n (lowNote n l) ∧
      ∀ t, HasDerivAt (lowNote n l) (Musical.wt n l t) t :=
  (Musical.musical_wt n l).exists_antideriv.choose_spec

def bell (B : Board θ) (i : Fin B.count) (s) (f : WaveFn) (l : Trig.Index m) :=
  B.brush i s (fun y => B.ink i f (y, Trig.node l)) 0

def piping (B : Board θ) (i : Fin B.count) (s : Half) (m n : ℕ) (f : WaveFn) : WaveFn :=
  fun w => ∑ l : Trig.Index m, lowNote n l w.2 • B.bell i s f l w.1

lemma piping_sings (B : Board θ) (i s m n f y) :
    Musical m n (fun t => B.piping i s m n f (y,t)) :=
  Musical.sum (u := fun l t => lowNote n l t • B.bell i s f l y) fun l _ =>
    (lowNote_spec n l).1.smul_const _

lemma piping_seam (B : Board θ) (i m n f l t) :
    B.piping i .out m n f (B.ringlet i .out l, t) = 0 := by
  simp [piping, bell, ringlet, brush_seam]

variable {pin : Bool} {z : Hy ℂ}

namespace Globe

variable (G : B.Globe)
include G

lemma piping_zero {y} (hy : y ∈ B.sleeve i s 12) {f}
    (h : ∀ r ∈ B.arc i s (Label.unpack y), ∀ t, f (B.fleet.place i (Label.unpack y) r, t) = 0)
    (m n t) :
    B.piping i s m n f (y,t) = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  have e : B.bell i s f l y = 0 := by
    rw [← Label.pack_unpack y]
    refine G.brush_zero (fun r hr => ?_) rfl (arc_self hy)
    simp [ink, lay, h r hr]
  rw [e, smul_zero]

lemma piping_lit {w} {f} (h : B.BeamLit w f) {y} (hy : y ∈ B.sleeve i s 12)
    (hw : w ≤ B.fleet.size (Label.unpack y)) (m n t) :
    B.piping i s m n f (y,t) = 0 := by
  refine G.piping_zero hy ?_ _ _ _
  intro r hr
  rw [← Fleet.map_pack]
  refine h _ hr.2.2 fun k => not_lt_of_ge hw ?_
  have e := G.fleet_core.on_label hr.2.1.on
  rw [Label.unpack_pack] at e
  rw [← e]
  exact k.2.2

end Globe

namespace Stock

variable [RetAPI] (G : B.Stock)
include G

lemma bell_spec (hz : B.Allowed pin z) {f : Hy WaveFn}
    (hf : Runs β (padded (B.sleeve i s 12)) (B.rayFeeA z (B.beamRemainder-1)) (B.lay i f))
    (l : Trig.Index m) :
    B.Rail β z B.beamRemainder i s (B.bell i s f l) ∧
      Ev (∀ u, ∀ r ∈ B.arc i s u,
        HasDerivAt (fun r => B.bell i s f l (u.pack r))
          (B.rop i u r *ᵥ B.bell i s f l (u.pack r) +
            B.ink i f (u.pack r, Trig.node l)) r) := by
  have d : B.Rail β z B.beamRemainder i s (fun y => B.ink i f (y,Trig.node l)) :=
    G.descale_rail (f := fun y => -B.lay i f (y, Trig.node l))
      (fun y hy => ((JetRoute.id.prodMk JetRoute.const).pull
        (hf (y, Trig.node l) hy)).neg)
  exact G.brush_spec hz d (fun _ _ => AllJetAt.zero)

lemma piping_cost (hz : B.Allowed pin z) {f : Hy WaveFn}
    (hf : Runs β (padded (B.sleeve i s 12)) (B.rayFeeA z (B.beamRemainder-1)) (B.lay i f))
    (m n) :
    Runs β (padded (B.sleeve i s 12)) (B.rayFeeA z B.beamRemainder) (B.piping i s m n f) := by
  intro w hw
  refine AllJetAt.sum (f := fun (l : Trig.Index m) (w : Pad) => lowNote n l w.2 • B.bell i s f l w.1)
    fun l _ => ?_
  have h := (lowNote_spec n l).1.trig
  have d := bell_jet (β := β) h.contDiff h.periodic w.2
  have e := (JetRoute.fst (y := w.2)).pull ((G.bell_spec hz hf l).1 w.1 hw)
  exact ((JetRoute.snd.pull d).smul e).mono (.of_ev_eq (.of_forall (one_mul _)))

lemma piping_bore (hz : B.Allowed pin z) {f : Hy WaveFn}
    (hf : Runs β (padded (B.sleeve i s 12)) (B.rayFeeA z (B.beamRemainder-1)) (B.lay i f))
    (hm : Ev (∀ x ∈ B.E, Musical m n (fun t => f (x,t)))) :
    Ev (B.Bore i s (B.ink i f) (B.piping i s m n f)) := by
  filter_upwards [eventually_all.mpr (fun l : Trig.Index m => (G.bell_spec hz hf l).2), hm]
    with _ eqn hm
  refine ⟨fun w => ∑ l : Trig.Index m, Musical.wt n l w.2 • B.bell i s f l w.1, ?_, ?_⟩
  · intro y _ t
    exact HasDerivAt.fun_sum (A := fun l t => lowNote n l t • B.bell i s f l y)
      fun l _ => ((lowNote_spec n l).2 t).smul_const _
  · intro u r hr t
    have d := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (eqn l _ _ hr).const_smul (Musical.wt n l t)
    have mus : Musical m n (fun t => B.ink i f (u.pack r,t)) :=
      (hm _ hr.2.2).neg.const_smul (B.key.tc (B.fleet.map i (u.pack r)))⁻¹
    simp only [smul_add, Finset.sum_add_distrib] at d
    rw [mus.reconstruct] at d
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    exact d

lemma piping_spec (hz : B.Allowed pin z) {f : Hy (Duo WaveFn)}
    (hf : B.WaveSource z n f)
    (hm : Ev (∀ k, ∀ x ∈ B.E, Musical m n (fun t => f k (x,t)))) (k) :
    B.AmpBit m n B.ω.sub z i s (B.piping i s m n (f k)) ∧
      Ev (B.Bore i s (B.ink i (f k)) (B.piping i s m n (f k))) := by
  have d := G.amp_in_stamp (i := i) (s := s) hf.ok k
  refine ⟨⟨⟨G.piping_cost hz d.hi m n, ?_⟩, ?_,
      .of_forall fun _ _ => piping_sings ..⟩,
    G.piping_bore hz d.hi (hm.mono fun h => h k)⟩
  · filter_upwards [hz.freezeFreq, d.lo] with _ hz d using G.piping_cost hz d _ _
  · exact fun c hc => (hf.support hc).mono fun l _ hy hw => G.piping_lit (l k) hy hw m n

end Stock

lemma AmpBit.add {a b : Hy WaveFn} (h : B.AmpBit m n β z i s a)
    (h' : B.AmpBit m n β z i s b) :
    B.AmpBit m n β z i s (a + b) :=
  ⟨h.sleeve.add h'.sleeve, fun c hc => ((h.support c hc).and (h'.support c hc)).mono
    (fun ⟨h,k⟩ y hy hw t => by rw [Pi.add_apply, h y hy hw, k y hy hw, add_zero]),
    (h.musical.and h'.musical).mono fun ⟨h,k⟩ y hy => (h y hy).add (k y hy)⟩

/-! ## Putting wave solutions together -/

structure Blast (B : Board θ) (j : Beam) (z : Hy ℂ) (n : ℕ) (f a : Hy (Duo WaveFn)) :
    Prop where
  wave : Ev (∀ k, ∀ y ∈ padded B.E, B.key.W j.φ (a k) y = -f k y)
  shout : B.Shout z n a
  reed (k) : B.Reed B.ω.sub n (a k)

namespace Portico

variable (G : B.Portico v j)
include G

lemma blast (hz : B.Allowed pin z) {f} (hf : B.WaveSource z n f)
    {a : Hy (Duo B.Swatches)}
    (h : ∀ k i s, ∃ m, B.AmpBit m n B.ω.sub z i s (a k i s))
    (e : ∀ k i s, Ev (B.Bore i s (B.ink i (f k)) (a k i s))) :
    B.Blast j z n f (B.weave z a) := by
  obtain ⟨m, h⟩ := ampBit_bound h
  have good := fun silent => G.weave_ok (silent := silent) (f := fun _ _ => 0)
    hz.freq_nonzero h (fun _ _ => .zero)
  obtain ⟨ok, range⟩ := good true
  obtain ⟨-, echo, supp⟩ := amp_ok.mp ok
  have c := G.amp_ok_cd hz.freq_nonzero ok
  have r (k) : B.Reed B.ω.sub n (B.weave z a k) :=
    ⟨c.mono fun c => c k, fun hT _ => G.amp_edge hz hT ok k,
      ⟨m, (range k).mono fun d x _ => d.field x⟩,
      fun hw => (supp k _ hw).mono fun d _ hx hn => d.field hx hn⟩
  refine ⟨?_, ⟨fun s => (good s).1, fun k => (range k).mono SongRange.mirror,
    m, fun k => (range k).mono SongRange.tuned⟩, r⟩
  filter_upwards [hz.freq_nonzero, Screen.ok_require.mp (Screen.ok_and.mp hf.ok).2, echo,
    hf.support zero_lt_one, eventually_all.mpr (fun k => (r k).support zero_lt_one),
    c, eventually_all.mpr (fun k => eventually_all.mpr fun i => eventually_all.mpr (e k i))]
    with _ hz ef ea sf sa c e
  exact G.bores hz ef ea sf sa c fun k i s =>
    (e k i s).congr (fun _ _ => rfl) (fun {w} hw => (G.weave_map z a hw k w.2).symm)

variable [RetAPI]

set_option backward.isDefEq.respectTransparency.types false in
lemma launch (hz : B.Allowed pin z) (hT : B.key.Range T)
    {f} (hf : B.WaveSource z n f)
    (hm : Ev (∀ k, ∀ x ∈ B.E, Musical m n (fun t => f k (x,t))))
    {w : Slot B.key → Hy WaveFn} (hw : ∀ q, B.key.WaveAt q.1 T n B.ω.sub .out (w q)) :
    ∃ a : Hy (Duo WaveFn), B.Blast j z n f a ∧
      (∀ k i, Ev (∀ l, B.fleet.size l < 10 → ∀ t,
        a k (B.key.seam i .back l, t) =
          B.piping i .back m n (f k) (B.ringlet i .back l, t))) ∧
      (∀ k i, Ev (∀ l, B.fleet.size l < 10 → ∀ t,
        a k (B.key.seam i .out l, t) = w (i,k) (B.key.seam i .out l, t))) := by
  let p : Hy (Duo B.Swatches) := fun k i s =>
    match s with
    | .back => B.piping i .back m n (f k)
    | .out => B.piping i .out m n (f k) + B.gust i (w (i,k))
  have spec (k i s) :
      (∃ d, B.AmpBit d n B.ω.sub z i s (p k i s)) ∧
        Ev (B.Bore i s (B.ink i (f k)) (p k i s)) := by
    obtain ⟨a, e⟩ := G.piping_spec (i := i) (s := s) hz hf hm k
    cases s
    case back => exact ⟨⟨_, a⟩, e⟩
    obtain ⟨d, hd⟩ := (hw (i,k)).musical
    obtain ⟨b, e'⟩ := G.gust_spec hz hT (hw (i,k)) hd
    refine ⟨⟨max m d, (a.mono (le_max_left ..)).add (b.mono (le_max_right ..))⟩, ?_⟩
    filter_upwards [e, e'] with _ e e'
    have x := e.add e'
    rw [add_zero] at x
    exact x
  refine ⟨_, G.blast hz hf (a := p) (fun k i s => (spec k i s).1)
    (fun k i s => (spec k i s).2), ?_, ?_⟩
  · exact fun k i => .of_forall fun l hl t => by
      rw [← ringlet_map]
      exact G.weave_map z p (G.arc_seam (hl.trans (by norm_num))) k t
  · refine fun k i => .of_forall fun l hl t => ?_
    have hh : B.ringlet i .out l ∈ B.sleeve i .out 12 :=
      G.arc_seam (hl.trans (by norm_num))
    have e := G.weave_map z p hh k t
    rw [ringlet_map] at e
    rw [e]
    simp only [p, Pi.add_apply, piping_seam, gust_seam, zero_add]

lemma launch_match (hz : B.Allowed pin z) (hT : B.key.Range T)
    {f} (hf : B.WaveSource z n f)
    (hm : Ev (∀ k, ∀ x ∈ B.E, Musical m n (fun t => f k (x,t))))
    {w : Half → Slot B.key → Hy WaveFn}
    (hw : ∀ s, B.Pulled T n f s (w s))
    (hs : ∀ q, Ev (∀ l, B.fleet.size l < 10 → ∀ t,
      w .back q (B.key.seam q.1 .back l, t) =
        B.piping q.1 .back m n (f q.2) (B.ringlet q.1 .back l, t))) :
    ∃ a : Hy (Duo WaveFn), B.Blast j z n f a ∧
      B.OnEdge T a (fun q => w .back q + w .out q) := by
  obtain ⟨a, h, b, o⟩ := G.launch hz hT hf hm fun q => (hw .out q).reg
  refine ⟨a, h, ?_⟩
  rintro ⟨i,k⟩
  refine (h.reed k).matching hT G (b := fun s => w s (i,k))
    (fun s => (hw s (i,k)).reg) ?_ ?_
  · intro s
    filter_upwards [h.wave, (hw s (i,k)).eqn] with _ e e'
    exact fun y hy => (e k y (G.edge_inside hT hy.1)).trans (e' y hy).symm
  · intro s
    cases s
    case out => exact o k i
    filter_upwards [b k i, hs (i,k)] with _ b s
    exact fun l hl t => (b l hl t).trans (s l hl t).symm

end Portico

lemma waveAt_zero (B : Board θ) {i} : B.key.WaveAt i T n β s 0 where
  regular := stamp_unit_iff.mp Stamp.zero
  musical := ⟨0, .of_forall fun _ _ => .zero⟩
  support _ _ h := by obtain ⟨_, h⟩ := h.exists; exact (h rfl).elim

namespace Portico

variable (G : B.Portico v j) [RetAPI]
include G

/-- The exterior's incoming wave message known before the interior response. -/
lemma propose (hz : B.Allowed pin z) (hT : B.key.Range T)
    {f} (hf : B.WaveSource z n f)
    (hm : Ev (∀ k, ∀ x ∈ B.E, Musical m n (fun t => f k (x,t)))) :
    ∃ w, B.Pulled T n f .back w ∧
      ∀ q, Ev (∀ l, B.fleet.size l < 10 → ∀ t,
        w q (B.key.seam q.1 .back l, t) =
          B.piping q.1 .back m n (f q.2) (B.ringlet q.1 .back l, t)) := by
  obtain ⟨a, h, b, -⟩ := G.launch hz hT hf hm (w := fun _ => 0) fun _ => B.waveAt_zero
  refine ⟨fun q => B.shade q.1 .back (a q.2), ?_, ?_⟩
  · intro q
    refine ⟨(h.reed q.2).message hT G.toGlobe, ?_⟩
    filter_upwards [h.wave] with _ e
    exact fun y hy => (Reed.shade_E hT G _ hy).trans
      (e _ _ (G.edge_inside hT hy.1))
  · exact fun q => (b q.2 q.1).mono fun b l hl t =>
      (G.shade_germ_on hT _ (G.seam_lane hT (by norm_num) hl)).eq_of_nhds.trans (b l hl t)

end Portico

/-- Solution for homogeneous messages; also used in pressure shifts. -/
def puffPiece (B : Board θ) (w : Slot B.key → WaveFn) : Duo B.Swatches :=
  fun k i =>
    fun
    | .back => 0
    | .out => B.gust i (w (i,k))

def puff (B : Board θ) (z : ℂ) (w : Slot B.key → WaveFn) :=
  B.weave z (B.puffPiece w)

lemma Globe.puff_map (G : B.Globe) (w) {y} (hy : y ∈ B.sleeve i s 12) (z k t) :
    B.puff z w k (B.fleet.map i y,t) = B.puffPiece w k i s (y,t) :=
  G.weave_map z _ hy k t

namespace Portico

variable (G : B.Portico v j)
include G

set_option backward.isDefEq.respectTransparency.types false in
lemma deliver (hz : B.Allowed pin z) (hT : B.key.Range T)
    {w : Hy (Slot B.key → WaveFn)}
    (hw : ∀ q, B.key.WaveFree q.1 T n (w q)) :
    B.Blast j z n 0 (B.puff z w) ∧ B.OnEdge T (B.puff z w) (fun q => w q) := by
  have hh (k i s) : (∃ m, B.AmpBit m n B.ω.sub z i s (B.puffPiece w k i s)) ∧
      Ev (B.Bore i s 0 (B.puffPiece w k i s)) := by
    cases s
    case back =>
      exact ⟨⟨0, .zero, fun _ _ => .of_forall fun _ _ _ _ => rfl,
        .of_forall fun _ _ => .zero⟩, .of_forall Bore.zero⟩
    obtain ⟨m, hm⟩ := (hw (i,k)).reg.musical
    obtain ⟨a,e⟩ := G.gust_spec hz hT (hw (i,k)).reg hm
    exact ⟨⟨m,a⟩,e⟩
  have hm : Ev (∀ k, ∀ x ∈ B.E, Musical 0 n
      (fun t => (0 : Duo WaveFn) k (x,t))) :=
    .of_forall fun _ _ _ => .zero
  have hf : B.WaveSource z n 0 :=
    ⟨(B.waveScreen_valid _).zero, ⟨0,hm⟩, fun _ => .of_forall fun _ _ _ _ _ => rfl⟩
  have h : B.Blast j z n 0 (B.puff z w) :=
    G.blast hz hf (a := B.puffPiece w) (fun k i s => (hh k i s).1)
      (fun k i s => by simp only [Pi.zero_apply, ink_zero]; exact (hh k i s).2)
  refine ⟨h, ?_⟩
  rintro ⟨i,k⟩
  have t := hw (i,k)
  suffices Ev (EqOn (B.puff z w k) (0 + w (i,k)) (padded (B.key.overlap i T))) by simpa
  refine (h.reed k).matching hT G (γ := B.ω.sub)
    (b := fun | .back => 0 | .out => w (i,k))
    (by rintro (_|_); exact t.reg; exact B.waveAt_zero) ?_ ?_
  · intro s
    filter_upwards [h.wave,t.eqn] with _ e e'
    intro y hy
    refine ((e k y (G.edge_inside hT hy.1)).trans neg_zero).trans (Eq.symm ?_)
    cases s
    · exact e' y hy
    · exact W_in_dark .rfl
  · refine fun s => .of_forall fun l hl t => ?_
    have h : B.ringlet i s l ∈ B.sleeve i s 12 := G.arc_seam (hl.trans (by norm_num))
    rw [← ringlet_map, G.puff_map _ h, ringlet_map]
    cases s
    · exact gust_seam ..
    · rfl

variable [RetAPI]

theorem wave : B.WavePlayer j.φ where
  drive hz hT hf := by
    obtain ⟨m, hm⟩ := hf.musical
    obtain ⟨w, hw, e⟩ := G.propose hz hT hf hm
    refine ⟨w, hw, fun u hu => ?_⟩
    obtain ⟨a, h, k⟩ := G.launch_match hz hT hf hm
      (w := fun | .back => w | .out => u) (by rintro (_|_) <;> assumption) e
    exact ⟨a, h.shout, k, eventually_all.mp h.wave⟩
  receive := by
    intro pin z T n w hz hT hw
    obtain ⟨h,k⟩ := G.deliver (w := fun q => w q) hz hT hw
    exact ⟨_, h.shout, k, fun b => h.wave.mono fun h y hy => (h b y hy).trans (neg_zero)⟩

end Portico

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
