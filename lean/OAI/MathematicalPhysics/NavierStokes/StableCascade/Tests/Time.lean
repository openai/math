module

public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval
public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
public import OAI.Analysis.AsymptoticField.ValuationHistory.Definition
import OAI.Analysis.AsymptoticField.Growth

/-!
# Time, tapers and weight (§GX)

Here and throughout GX we reason in slot time. We keep hypertime, not
just Col time: exact matching of jumps, and exact support on half-open
intervals, may matter.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Tests
open Analysis.AsymptoticField Set Filter

/-!
## Smooth tapers on histories

The test operations often combine cadlag dependence with the trace of
a slow, regular multiplier. We retain the ability to reason globally
with a taper (say support), doing calculus on its Col trace.
-/

section
variable [Scale]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

scoped infixr:73 " •ₜ " => MCad.overlay

omit [Scale] in
def Raw.overlay (u : Cad ℝ) (f : Cad E) : Cad E :=
  (u.prod f).map (fun v => v.1 • v.2) (by fun_prop)

theorem represents_overlay {u : CCad ℝ} {f : CCad E} {u₀ f₀}
    (hu : Represents u₀ u) (hf : Represents f₀ f) :
    Represents (fun i => Raw.overlay (u₀ i) (f₀ i)) (u •ₜ f) :=
  MCad.represents_iff.mpr fun t => by
    rw [MCad.overlay_apply]
    exact (Rep.atMk hu t).smul (Rep.atMk hf t)

/-- Smooth at log rate `r` and cost `A` via the Col trace
(at all moderate hypertimes). -/
def SmoothTrace (r : ℝ) (u : CCad E) (A : ℝ) : Prop :=
  ∃ v : 𝓡 → Col E, Regular v ∧
    MCad.Traces u v {t | t.Moderate} ∧
    ∀ t, JetBound {x | ‖x‖ ≤ Real.exp (-r)} v t A

/-- A unit-cost scalar taper history. -/
abbrev Taper (r : ℝ) (u : CCad ℝ) := SmoothTrace r u 1

namespace SmoothTrace
variable {r s A : ℝ} {u v : CCad E} {w : CCad ℝ}

theorem norm (hu : SmoothTrace r u A) {t : Hyper ℝ} (ht : t.Moderate) : ‖u t‖ ≤ A := by
  obtain ⟨_, _, h, j⟩ := hu
  rw [h _ ht]
  exact (j _).norm

theorem mono (hu : SmoothTrace r u A) (hle : r ≤ s) : SmoothTrace s u A := by
  obtain ⟨f, hf, h, j⟩ := hu
  exact ⟨f, hf, h, fun t => (j t).mono_ball (Real.exp_le_exp.mpr (neg_le_neg hle))⟩

theorem sub (hu : SmoothTrace r u A) (hv : SmoothTrace r v A) : SmoothTrace r (u - v) A := by
  obtain ⟨_, h, htr, hj⟩ := hu
  obtain ⟨_, k, ktr, kj⟩ := hv
  exact ⟨_, h.sub k, fun t ht => by rw [MCad.sub_apply, htr t ht, ktr t ht],
    fun t => ((hj t).sub (kj t)).mono (max_le le_rfl le_rfl)⟩

theorem mul (hw : SmoothTrace r w 1) (hu : SmoothTrace r u A) : SmoothTrace r (w •ₜ u) A := by
  obtain ⟨_, h, htr, hj⟩ := hw
  obtain ⟨_, k, ktr, kj⟩ := hu
  exact ⟨_, h.smul k, fun t ht => by rw [MCad.overlay_apply, htr t ht, ktr t ht],
    fun t => ((hj t).smul (kj t)).mono (one_mul _).le⟩

end SmoothTrace

end

/-! ## Ramp histories -/

namespace Raw

def ramp (a d : ℝ) : Cad ℝ :=
  .mk (cramp.raw a |d|) (by
    by_cases hd : d = 0
    · unfold cramp.raw
      simp only [hd, abs_zero, div_zero]
      exact .const _
    refine .ofContinuous (cramp.raw_smooth _ _).continuous
      ⟨1, tendsto_const_nhds.congr' ?_⟩ ⟨0, tendsto_const_nhds.congr' ?_⟩
    · exact (eventually_ge_atTop _).mono fun _ h => (cramp.raw_right (abs_pos.mpr hd) h).symm
    · exact (eventually_le_atBot _).mono fun _ h => (cramp.raw_left (abs_pos.mpr hd) h).symm)

theorem norm_ramp_le (a d : ℝ) : ‖ramp a d‖ ≤ 1 :=
  Cad.norm_le_iff.mpr fun _ =>
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)

private theorem growth [Scale] (a d : RepresentativeSequence ℝ) :
    (fun i => ramp (a i) (d i)) ≼ scalePower 0 := by
  rw [scalePower_zero]
  exact Growth.of_le_const 1 (holds_of_all fun _ => norm_ramp_le _ _)

end Raw

section
variable [Scale]

/-- Smooth step starting at `a`, of width `|d|`. -/
def ramp (a d : Hyper ℝ) : CCad ℝ :=
  MCad.lift fun i => Raw.ramp (a.seq i) (d.seq i)

theorem represents_ramp (a d : RepresentativeSequence ℝ) :
    Represents (fun i => Raw.ramp (a i) (d i)) (ramp (Hyper.mk a) (Hyper.mk d)) := by
  refine (MCad.represents_lift (X := 𝓡) ?_).congr ?_
  · exact (Raw.growth _ _).polyGrowth
  · filter_upwards [Hyper.seq_mk a, Hyper.seq_mk d] with i h j
    rw [h, j]

theorem ramp_norm (a d : Hyper ℝ) : ‖ramp a d‖ ≤ 1 := by
  have := (represents_ramp a.seq d.seq).norm_le_exp_iff.mpr (Raw.growth _ _)
  rwa [Hyper.mk_seq, Hyper.mk_seq, Real.exp_zero] at this

theorem represents_ramp_val (a d t : Hyper ℝ) :
    Represents (fun i => Raw.ramp (a.seq i) (d.seq i) (t.seq i)) (ramp a d t) := by
  simpa only [Hyper.mk_seq] using Rep.atSeq (represents_ramp a.seq d.seq) t

theorem ramp_early {a d t : Hyper ℝ} (h : t ≤ a) : ramp a d t = 0 := by
  refine ((represents_ramp_val ..).congr ?_).eq Represents.zero
  transfer i [h]
  exact cramp.raw_left_of_nonneg (abs_nonneg _) h

theorem ramp_late {a d t : Hyper ℝ} (hd : 0 < d) (h : a + d ≤ t) : ramp a d t = 1 := by
  refine ((represents_ramp_val ..).congr ?_).eq Represents.one
  transfer i [hd, h]
  change cramp.raw _ |d.seq i| _ = 1
  rw [abs_of_pos hd]
  exact cramp.raw_right hd h

theorem taper_ramp {r : ℝ} {a d : Hyper ℝ} (ha : a.Moderate) (hd : d.Moderate)
    (h : Real.exp (-r) ≤ ‖d.col‖) : Taper r (ramp a d) := by
  have hp : |d.col| ≠ 0 :=
    abs_ne_zero.mpr (norm_pos_iff.mp ((Real.exp_pos _).trans_le h))
  refine ⟨_, cramp.reg a.col |d.col|, fun t ht => ?_,
    fun _ => cramp.jetNorm (h.trans_eq (norm_abs_eq_norm _).symm)⟩
  change t.Moderate at ht
  exact (represents_ramp_val ..).eq (((ht.rep.sub ha.rep).div hd.rep.abs hp).cstep)

section
variable {a b d f t : Hyper ℝ}

theorem inside_ramps (hd : 0 < d) (ha : a + d ≤ t) (hb : t ≤ b) :
    (ramp a d - ramp b f) t = 1 := by
  rw [MCad.sub_apply, ramp_late hd ha, ramp_early hb, sub_zero]

theorem active_ramps (hd : 0 < d) (hf : 0 < f) (h : a + d ≤ b)
    (ht : (ramp a d - ramp b f) t ≠ 0) : t ∈ Ioo a (b + f) := by
  rw [MCad.sub_apply, Ne, sub_eq_zero] at ht
  constructor
  · by_contra! ht'
    exact ht (by rw [ramp_early ht', ramp_early (by linarith)])
  · by_contra! ht'
    exact ht (by rw [ramp_late hf ht', ramp_late hd (by linarith)])

end

end

/-! ## Test interval -/

abbrev left : Hyper ℝ := 0.144
/-- The point by which the insertion taper has definitely risen to 1. -/
abbrev cut : Hyper ℝ := 0.145

theorem zero_lt_left : 0 < left := by unfold left; norm_num
theorem left_lt_one : left < 1 := by unfold left; norm_num

variable [Scale] [p : Params]

/-- Buffer used for sessions, handoff and memory cuts. -/
def margin : Hyper ℝ := Hyper.mk (scalePower (-(p.S 208)))
abbrev right : Hyper ℝ := 0.30 - margin
/-- The GX test interval: from 0.144 to one margin shy of 0.30. -/
abbrev I := Ico left right

theorem rep_margin : margin.ProjectsTo (cpowN (-(p.S 208))) :=
  Hyper.projectsTo_mk.mpr (represents_cpowN _)

theorem moderate_margin : margin.Moderate := rep_margin.moderate

theorem margin_pos : 0 < margin := by
  unfold margin
  transfer i
  exact scalePower_pos _ _

theorem margin_tiny : margin < 0.00001 := by
  unfold margin
  have : Tendsto (scalePower (-p.S 208)) ultra (nhds 0) := by
    rw [scalePower_neg]
    exact (scalePower_tendsto (p.S_pos _)).inv_tendsto_atTop
  rw [← Hyper.std_ofScientific]
  have h : Ev i, scalePower (-p.S 208) i < 0.00001 :=
    this.eventually (gt_mem_nhds (by norm_num))
  transfer i [h]
  exact h

theorem left_lt_right : left < right := by
  unfold left right; linarith [margin_tiny]

theorem right_lt : right < 0.30 := sub_lt_self _ margin_pos

theorem right_one : right < 1 := right_lt.trans (by norm_num)

theorem moderate_right : right.Moderate :=
  (Hyper.moderate_ofScientific ..).sub moderate_margin

theorem I_epoch : I ⊆ Ico 0 1 :=
  Ico_subset_Ico zero_lt_left.le right_one.le

theorem moderate_I {t} (ht : t ∈ I) : t.Moderate :=
  moderate_right.of_le (I_epoch ht).1 ht.2.le

/-! ### Insertion taper -/

def fall : Hyper ℝ := 0.30 - 7 * margin

/-- Insertion taper. Supported in `testCore`,
and one on the whole plateau `[0.1448, fall]`. -/
def φ : CCad ℝ := ramp 0.1442 0.0006 - ramp fall margin

theorem fall_gt : 0.29 < fall := by unfold fall; linarith [margin_tiny]

theorem moderate_fall : fall.Moderate :=
  (Hyper.moderate_ofScientific ..).sub ((Hyper.moderate_ofNat _).mul moderate_margin)

theorem fall_right : fall < right := by unfold fall right; linarith [margin_pos]

theorem active_φ {t} (ht : φ t ≠ 0) : t ∈ Ioo 0.1442 (fall + margin) :=
  active_ramps (by norm_num) margin_pos (by linarith only [fall_gt]) ht

theorem φ_one {t : Hyper ℝ} (hl : 0.1448 ≤ t) (hu : t ≤ fall) : φ t = 1 :=
  inside_ramps (by norm_num) (le_trans (by norm_num) hl) hu

abbrev testCore := Icc (left + margin) (right - margin)

theorem core_φ {t} (ht : φ t ≠ 0) : t ∈ testCore :=
  Icc_subset_Icc (show left + margin ≤ 0.1442 by unfold left; linarith [margin_tiny])
    (show fall + margin ≤ right - margin by unfold fall right; linarith [margin_pos])
    (Ioo_subset_Icc_self (active_φ ht))

theorem φ_off {t : Hyper ℝ} (ht : t ∉ I) : φ t = 0 := by
  by_contra h
  obtain ⟨l, u⟩ := core_φ h
  exact ht ⟨(le_add_of_nonneg_right margin_pos.le).trans l, u.trans_lt (sub_lt_self _ margin_pos)⟩

theorem norm_φ_le : ‖φ‖ ≤ 1 := um_sub (ramp_norm ..) (ramp_norm ..)

theorem taper_φ : Taper (p.S 208) φ := by
  have he := ((norm_cpowN (-p.S 208)).symm.trans (congrArg norm rep_margin.col.symm)).le
  refine (taper_ramp (Hyper.moderate_ofScientific ..) (Hyper.moderate_ofScientific ..)
    (he.trans ?_)).sub (taper_ramp moderate_fall moderate_margin he)
  exact norm_mono (moderate_margin.col_nonneg margin_pos.le)
    (moderate_margin.col_le (Hyper.moderate_ofScientific ..) (by linarith [margin_tiny]))

/-!
## Time cuts and weight

`G` acts directly on sharp prices. It may have jumps, and we don't
require right continuity or internality. It is **antitone** not just on
the test interval.
-/

/-- Graph switch, Euler handoff, virtual meeting, memory switch. -/
class Cuts where
  tg : Hyper ℝ
  ti : Hyper ℝ
  tv : Hyper ℝ
  tb : Hyper ℝ

export Cuts (tg ti tv tb)

/-- All margins below eat `margin` (slot units). -/
class Cuts.OK [Cuts] : Prop where
  g : 0.18 ≤ tg
  gi : tg ≤ ti - 100 * margin
  iv : ti ≤ tv - 100 * margin
  vb : tv ≤ tb - 100 * margin
  b : tb ≤ 0.30 - 100 * margin

/-- The through-price and (unweighted) depth factor.
`R13` only meant on graph and later; no monotonicity through ti. -/
class Weight where
  G : Hyper ℝ → ℝ
  R13 : Hyper ℝ → ℝ

export Weight (G R13)

/-- Size and order, price along the five stretches, depth laws and
near-internal thresholds. The further specifications (via physical graph
and modeled depth) are in `WeightDepth`. -/
class Weight.OK [Cuts] [Weight] : Prop where
  lo (t) : 1 ≤ G t
  anti : Antitone G
  hi (t) : G t ≤ Real.exp (1.01 * Expo.visc)
  /-- Low prices through the handoff. Used at the strong/full marker seam. -/
  late_le {t} : ti - 8 * margin ≤ t → G t ≤ Real.exp (p.B 895)

  spec {t} : t < 0.173 → G t = Real.exp (Expo.visc + 6 * Expo.memSpec)
  ord {t} : 0.173 ≤ t → t < tg → G t = Real.exp (Expo.visc + 6 * Expo.memOrd)
  graph {t} : tg ≤ t → t < ti → G t = Real.exp (p.B 894) * R13 t
  curb {t} : ti ≤ t → t < tv → G t = Real.exp (p.B 890) * R13 t
  late {t} : tv ≤ t → t ≤ 0.30 → G t = Real.exp (p.B 885) * R13 t

  depth_lo (t) : 1 ≤ R13 t
  depth_late {t} : ti ≤ t → R13 t ≤ Real.exp (p.B 871)
  depth_anti : AntitoneOn R13 (Ici ti)

  /-- Log thresholds. This lets internal tests discretize even a
  non-internal weight into finitely many price levels. -/
  ticket (z : ℝ) (hz : 1 ≤ z) : ∃ u : Hyper ℝ,
    (∀ t ∈ I, Real.exp 1 * z ≤ G t → t < u) ∧
    (∀ t ∈ I, G t ≤ z → u ≤ t)

section
variable [Cuts] [Cuts.OK]

theorem tg_lt_ti : tg < ti := by linarith [margin_pos, Cuts.OK.gi]
theorem ti_lt_tv : ti < tv := by linarith [margin_pos, Cuts.OK.iv]
theorem tv_lt_tb : tv < tb := by linarith [margin_pos, Cuts.OK.vb]
theorem ti_lt_tb : ti < tb := ti_lt_tv.trans tv_lt_tb

theorem tb_fall : tb < fall := by unfold fall; linarith [margin_pos, Cuts.OK.b]
theorem tv_fall : tv < fall := tv_lt_tb.trans tb_fall
theorem tb_lt_right : tb < right := tb_fall.trans fall_right
theorem tv_right : tv < right := tv_fall.trans fall_right
theorem ti_right : ti < right := ti_lt_tb.trans tb_lt_right

theorem ti_lower : 0.18 < ti := Cuts.OK.g.trans_lt tg_lt_ti
theorem tv_lower : 0.18 < tv := ti_lower.trans ti_lt_tv
theorem tb_lower : 0.18 < tb := tv_lower.trans tv_lt_tb
theorem tg_pos : 0 < tg := lt_of_lt_of_le (by norm_num) Cuts.OK.g
theorem ti_pos : 0 < ti := tg_pos.trans tg_lt_ti
theorem tv_pos : 0 < tv := ti_pos.trans ti_lt_tv

theorem moderate_ti : ti.Moderate := moderate_right.of_le ti_pos.le ti_right.le
theorem moderate_tv : tv.Moderate := moderate_right.of_le tv_pos.le tv_right.le
theorem moderate_tb : tb.Moderate :=
  moderate_right.of_le (le_trans (by norm_num) tb_lower.le) tb_lt_right.le

end

end StableCascade.Tests

end

end OAI.MathematicalPhysics.NavierStokes
