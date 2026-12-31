module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.WeightDepth
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Venue
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.View
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RiggingBasic

/-!
# Setting the time weights

GX.b1. Use log prices and join bands with jumps.
Graph piece: read off the exact layer depth price
and check that it's already small in a calendar margin ending at
`ti`. Post: follow depth price in Col, not via any internal
interpolation.

Even within a piece, exact prices could lack a timestamp
for a level crossing. The ticket property is a buffer
for such a timestamp.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Tests
open Analysis.AsymptoticField Set

namespace Tariff

/-! ## Assembly algebra -/

section

variable [Scale] [p : Params] {A B C D : ℝ} {f g : Hyper ℝ → ℝ}

/-- Log prices in `[lo,hi]`. Use on an individual piece by defining
prices (satisfying all the conditions) even outside the piece. -/
structure Band (lo hi : ℝ) (f : Hyper ℝ → ℝ) : Prop where
  lower (t) : lo ≤ f t
  upper (t) : f t ≤ hi
  anti : Antitone f
  ticket (z : ℝ) : ∃ u, (∀ t ∈ I, 1 + z ≤ f t → t < u) ∧ (∀ t ∈ I, f t ≤ z → u ≤ t)

namespace Band

theorem mk_of_hit (lo : ∀ t, A ≤ f t) (hi : ∀ t, f t ≤ B) (anti : Antitone f)
    (hit : ∀ (z : ℝ) (s t), f s ≤ z → 1 + z ≤ f t → ∃ u, f u ∈ Ioo z (1 + z)) :
    Band A B f where
  lower := lo
  upper := hi
  anti := anti
  ticket z := by
    by_cases h : ∃ s, f s ≤ z
    · obtain ⟨s, hs⟩ := h
      by_cases ht : ∃ t, 1 + z ≤ f t
      · obtain ⟨t, ht⟩ := ht
        obtain ⟨u, hu, hu'⟩ := hit z s t hs ht
        exact ⟨u, fun _ _ h => anti.reflect_lt (hu'.trans_le h),
          fun _ _ h => (anti.reflect_lt (h.trans_lt hu)).le⟩
      exact ⟨left, fun t _ h => (ht ⟨t, h⟩).elim, fun _ h _ => h.1⟩
    exact ⟨right, fun _ h _ => h.2, fun s _ hs => (h ⟨s, hs⟩).elim⟩

theorem const (x : ℝ) : Band x x (fun _ => x) :=
  mk_of_hit (fun _ => le_rfl) (fun _ => le_rfl) antitone_const
    (by intros; exfalso; linarith)

theorem shift (hf : Band A B f) (x : ℝ) : Band (x + A) (x + B) (fun t => x + f t) where
  lower t := by gcongr; exact hf.lower t
  upper t := by gcongr; exact hf.upper t
  anti _ _ h := by dsimp only; gcongr; exact hf.anti h
  ticket z := by
    obtain ⟨u, h₁, h₂⟩ := hf.ticket (z - x)
    exact ⟨u, fun _ ht h => h₁ _ ht (by linarith), fun _ ht h => h₂ _ ht (by linarith)⟩

/-- Ticket for the depth factor. Enough to be able to hit
tenths inside the log range of depths `R`. -/
theorem depth {R : Hyper ℝ → ℝ} (lo : ∀ t, 1 ≤ R t) (hi : ∀ t, R t ≤ Real.exp B)
    (budget : B * 1.3 ≤ C)
    (anti : Antitone R)
    (hit : ∀ (b : ℝ) (s t), R s < Real.exp b → Real.exp (b + 0.1) < R t →
      ∃ u, R u ∈ Icc (Real.exp b) (Real.exp (b + 0.1))) :
    Band 0 C (fun t => Real.log (R t) * 1.3) := by
  have h : (0 : ℝ) ≤ 1.3 := by norm_num
  have pos t := zero_lt_one.trans_le (lo t)
  refine mk_of_hit (fun t => mul_nonneg (Real.log_nonneg (lo t)) h)
    (fun t => le_trans (mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (pos t)).mpr
      (hi t)) h) budget)
    (fun s t hst => mul_le_mul_of_nonneg_right (Real.log_le_log (pos t) (anti hst)) h) ?_
  intro z s t hs ht
  obtain ⟨u, hu, hu'⟩ := hit ((10 * z + 5) / 13) s t
    ((Real.log_lt_iff_lt_exp (pos s)).mp (by linarith only [hs]))
    ((Real.lt_log_iff_exp_lt (pos t)).mp (by linarith only [ht]))
  exact ⟨u, by linarith only [(Real.le_log_iff_exp_le (pos u)).mpr hu],
    by linarith only [(Real.log_le_iff_le_exp (pos u)).mpr hu']⟩

/-- Concatenate two bands at a seam. For a ticket in either band, clip its
time against the seam. -/
theorem jump (c : Hyper ℝ) (hf : Band A B f) (hg : Band C D g) (h : D ≤ A) :
    Band C B (fun t => if t < c then f t else g t) :=
  have mix s t : g s ≤ f t := (hg.upper s).trans (h.trans (hf.lower t))
  { lower t := by split; exact (hg.lower t).trans (mix _ _); exact hg.lower _
    upper t := by split; exact hf.upper _; exact (mix t t).trans (hf.upper t)
    anti s t hst := by
      dsimp only
      split
      · rename_i ht
        rw [ite_eq_left (hst.trans_lt ht)]
        exact hf.anti hst
      split
      · exact mix ..
      exact hg.anti hst
    ticket z := by
      rcases lt_or_ge z A with hz | hz
      · obtain ⟨u, h₁, h₂⟩ := hg.ticket z
        refine ⟨max c u, fun t ht => ?_, fun t ht => ?_⟩
        · split
          · exact fun _ => lt_of_lt_of_le ‹_› (le_max_left ..)
          · exact fun h => (h₁ _ ht h).trans_le (le_max_right ..)
        · split
          · exact fun h => (hz.not_ge ((hf.lower t).trans h)).elim
          · exact fun h => max_le (not_lt.mp ‹_›) (h₂ _ ht h)
      · obtain ⟨u, h₁, h₂⟩ := hf.ticket z
        refine ⟨min c u, fun t ht => ?_, fun t ht => ?_⟩
        · split
          · exact fun h => lt_min ‹_› (h₁ _ ht h)
          · intro; exfalso; linarith [hg.upper t]
        · split
          · exact fun h => (min_le_right ..).trans (h₂ _ ht h)
          · exact fun _ => (min_le_left ..).trans (not_lt.mp ‹_›) }

end Band

variable [Cuts]

def tariff (f g : Hyper ℝ → ℝ) (t : Hyper ℝ) :=
  if t < 0.173 then Expo.visc + 6 * Expo.memSpec
  else if t < tg then Expo.visc + 6 * Expo.memOrd
  else if t < ti then p.B 894 + f t
  else if t < tv then p.B 890 + g t
  else p.B 885 + g t

@[implicit_reducible] def weight (f g : Hyper ℝ → ℝ) : Weight where
  G t := Real.exp (tariff f g t)
  R13 t := Real.exp (if t < ti then f t else g t)

/-- Assembly: use two constant bands for preparation, the pre-`ti`
depth band `f` (shifted), then post-`ti` depth band `g` with two
different shifts. -/
theorem ok [Separated p] [Cuts.OK]
    (hf : Band 0 (0.799 * Expo.visc) f) (hg : Band 0 (p.B 871) g)
    (hfi : f (ti - 8 * margin) ≤ p.B 871) :
    letI := weight f g; Weight.OK :=
  letI := weight f g
  have ht : Band (p.B 885 + 0) (Expo.visc + 6 * Expo.memSpec) (tariff f g) :=
    Band.jump _ (.const _) (Band.jump _ (.const _) (Band.jump _ (hf.shift _)
      (Band.jump _ (hg.shift _) (hg.shift _) (by separate)) (by separate))
      (by separate)) (by separate)
  have h : 0.173 < tg := (show (0.173 : Hyper ℝ) < 0.18 by norm_num).trans_le Cuts.OK.g
  have graph {t} (hl : tg ≤ t) (hu : t < ti) : tariff f g t = p.B 894 + f t := by
    rw [tariff, ite_eq_right (h.le.trans hl).not_gt, ite_eq_right hl.not_gt, ite_eq_left hu]
  have post {t} (hl : ti ≤ t) :
      tariff f g t = if t < tv then p.B 890 + g t else p.B 885 + g t := by
    have h' := tg_lt_ti.le.trans hl
    rw [tariff, ite_eq_right (h.le.trans h').not_gt, ite_eq_right h'.not_gt, ite_eq_right hl.not_gt]
  have price (t) : G t = Real.exp (tariff f g t) := rfl
  have depth (t) : R13 t = Real.exp (if t < ti then f t else g t) := rfl
  have hist {t} (hl : ti ≤ t) : R13 t = Real.exp (g t) := by rw [depth, ite_eq_right hl.not_gt]
  { lo t := Real.one_le_exp_iff.mpr (le_trans (by separate) (ht.lower t))
    anti _ _ h := Real.exp_le_exp.mpr (ht.anti h)
    hi t := Real.exp_le_exp.mpr ((ht.upper t).trans (by separate))
    late_le hl := by
      rw [price, Real.exp_le_exp]
      apply (ht.anti hl).trans
      rw [graph (by linarith only [Cuts.OK.gi, margin_pos]) (by linarith only [margin_pos])]
      exact (add_le_add le_rfl hfi).trans (by separate)
    spec hl := by rw [price, tariff, ite_eq_left hl]
    ord hl hu := by rw [price, tariff, ite_eq_right hl.not_gt, ite_eq_left hu]
    graph hl hu := by rw [price, depth, graph hl hu, ite_eq_left hu, Real.exp_add]
    curb hl hu := by rw [price, hist hl, post hl, ite_eq_left hu, Real.exp_add]
    late hl _ := by
      have h := ti_lt_tv.le.trans hl
      rw [price, hist h, post h, ite_eq_right hl.not_gt, Real.exp_add]
    depth_lo t := by
      rw [depth, Real.one_le_exp_iff]
      split
      · exact hf.lower _
      · exact hg.lower _
    depth_late hl := by rw [hist hl, Real.exp_le_exp]; exact hg.upper _
    depth_anti _ ha _ hb hab := by rw [hist ha, hist hb, Real.exp_le_exp]; exact hg.anti hab
    ticket z hz := by
      rw [← Real.exp_log (zero_lt_one.trans_le hz)]
      simpa only [price, ← Real.exp_add, Real.exp_le_exp] using ht.ticket (Real.log z) }

end

/-! ## Graph piece -/

open LayerGeneration

section

/-- Raw depth; freeze at both ends. -/
def clock (P : LayerGeneration.Plan) (t : ℝ) := P.R (max P.g (min t P.f))

variable [Scale] [p : Params]

/-- Raw price range and timing of the graph piece. -/
structure Shape (i : ℕ) (P : LayerGeneration.Plan) : Prop where
  g : 0.18 ≤ P.g
  gap : P.g ≤ P.f - 100 * scalePower (-p.S 208) i
  one t : 1 ≤ clock P t
  hi t : clock P t ≤ scalePower (0.61 * Expo.visc) i
  late : clock P (P.f - 8 * scalePower (-p.S 208) i) ≤ scalePower (p.B 870.5) i
  anti : Antitone (clock P)
  cont : Continuous (clock P)

variable [Separated p]

theorem shape {i} {P : LayerGeneration.Plan} {b : LayerGeneration.TierBudgets} (h : P.OK b)
    (pin : LayerGeneration.Pinned (Scale.n i) b)
    (h1 : 100 ≤ scalePower (p.S 211) i) :
    Shape i P := by
  have hgeom : b.geom = scalePower (p.S 211) i := pin.at_110000
  have hg := h.at_g
  have hf := h.at_f.1
  have gf := h.timeline.2.1.trans h.timeline.2.2.1
  have Rg : b.Rg = scalePower (Expo.visc * 0.60) i := by
    rw [TierBudgets.Rg, TierBudgets.V,
      pin.at_250000, ← Real.rpow_mul (Scale.pos i).le]; rfl
  rw [hgeom, Rg] at hg
  rw [hgeom, show b.Rf = scalePower (p.B 870) i from pin.at_180000, ← scalePower_add_apply] at hf
  have hm := scalePower_pos (-p.S 208) i
  -- Last hundred calendar margins: by rate bound on depth,
  -- R has to be cheap. Thus g can't be there.
  have near t (ht : t ∈ Icc P.g P.f) (tn : P.f - t ≤ 100 * scalePower (-p.S 208) i) :
      P.R t ≤ scalePower (p.B 870.5) i := by
    have pace : b.geom * (P.f - t) ≤ 1 := by
      rw [hgeom]
      have hn := tn.trans (mul_le_mul_of_nonneg_right h1 hm.le)
      apply (mul_le_mul_of_nonneg_left hn (scalePower_pos _ _).le).trans
      rw [← scalePower_add_apply, ← scalePower_add_apply]
      exact (scalePower_mono (b := 0) (by separate) i).trans_eq (by rw [scalePower_zero]; rfl)
    have h2 : 3 ≤ scalePower (p.S 211) i := le_trans (by norm_num) h1
    rw [← abs_of_nonneg (sub_nonneg.mpr ht.2), abs_sub_comm] at pace
    apply (h.depth.ratio (convex_Icc ..) ht ⟨gf, le_rfl⟩ pace).trans
    apply (mul_le_mul h2 hf (zero_le_one.trans (h.depth.one _ ⟨gf, le_rfl⟩))
      (scalePower_pos _ _).le).trans
    rw [← scalePower_add_apply]
    apply scalePower_mono
    separate
  have gap : P.g ≤ P.f - 100 * scalePower (-p.S 208) i := by
    by_contra! he
    have bad := hg.2.trans (mul_le_mul_of_nonneg_left
      (near P.g ⟨le_rfl, gf⟩ (by linarith only [he])) (scalePower_pos _ _).le)
    rw [← scalePower_add_apply] at bad
    exact bad.not_gt (scalePower_lt (by separate) i)
  have mem t : max P.g (min t P.f) ∈ Icc P.g P.f :=
    ⟨le_max_left .., max_le gf (min_le_right ..)⟩
  exact {
    g := h.timeline.1
    gap := gap
    one t := h.depth.one _ (mem t)
    hi t := by
      apply ((h.anti ⟨le_rfl, gf⟩ (mem t) (le_max_left ..)).trans hg.1).trans
      rw [← scalePower_add_apply]
      apply scalePower_mono
      separate
    late := near _ (mem _) (by
      rw [sub_le_comm]
      exact le_max_of_le_right (le_min (by linarith only [hm]) (by linarith only [hm])))
    anti := fun s t hst => h.anti (mem s) (mem t) (by gcongr)
    cont := h.depth.smooth.continuous.comp (by fun_prop)
  }

open Premiere

variable [LayerGeneration.Premiere] [LaunchDepth.Screening]
  [LayerGeneration.Cache] [Premiere.OK] [Cache.Pins]

theorem ready : Ev i, Shape i (program i) := by
  filter_upwards [OK.ready, Cache.Pins.has,
      holds_le_scalePower (p.S_pos 211) 100]
    with i hi pin h1
  exact shape hi.toOK pin h1

def atG : Hyper ℝ := Hyper.mk fun i => (program i).g
def atI : Hyper ℝ := Hyper.mk fun i => (program i).f

theorem atG_ge : 0.18 ≤ atG := by
  rw [← Hyper.std_ofScientific, atG]
  have h := ready
  transfer i [h]; exact h.g

theorem gap : atG ≤ atI - 100 * margin := by
  unfold atG atI margin
  have h := ready
  transfer i [h]; exact h.gap

def early : Hyper (ℝ → ℝ) := Hyper.mk fun i => clock (program i)

theorem limits t : 1 ≤ early t ∧ early t ≤ Hyper.mk (scalePower (0.61 * Expo.visc)) := by
  have h := ready
  transfer i [h]
  exact ⟨h.one _, h.hi _⟩

theorem moderate t : (early t).Moderate :=
  (Hyper.projectsTo_mk.mpr (represents_cpowN _)).moderate.of_le
    (zero_le_one.trans (limits t).1) (limits t).2

theorem one_col t : 1 ≤ (early t).col := by
  simpa using Hyper.slow_one.moderate.col_le (moderate t) (limits t).1

def cost (t) := ‖(early t).col‖

def pre (t : Hyper ℝ) := Real.log (cost t) * 1.3

theorem one t : 1 ≤ cost t := by simpa [cost] using norm_mono zero_le_one (one_col t)

theorem cost_upper t {a} (h : early t ≤ Hyper.mk (scalePower a)) : cost t ≤ Real.exp a := by
  rw [← norm_cpowN]
  exact norm_mono (zero_le_one.trans (one_col t))
    ((moderate t).represents.le (Hyper.projectsTo_mk.mpr (represents_cpowN _)) h)

theorem pre_late : pre (atI - 8 * margin) ≤ p.B 871 := by
  have hi : cost (atI - 8 * margin) ≤ Real.exp (p.B 870.5) := by
    apply cost_upper
    have h := ready
    transfer i [h]
    exact h.late
  exact (mul_le_mul_of_nonneg_right
    ((Real.log_le_iff_le_exp (zero_lt_one.trans_le (one _))).mpr hi)
    (by norm_num)).trans (by separate)

theorem band_pre : Band 0 (0.799 * Expo.visc) pre := by
  have h := ready
  have anti : Antitone cost := by
    intro s t hst
    refine norm_mono (zero_le_one.trans (one_col t)) ((moderate t).col_le (moderate s) ?_)
    transfer i [h, hst]
    exact h.anti hst
  refine Band.depth one (fun t => cost_upper t (limits t).2) (by separate) anti ?_
  intro a s t hs ht
  have le : Real.exp a ≤ Real.exp (a + 0.1) := Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (by norm_num))
  -- Can hit the exact level by continuity before taking the sharp norm.
  have eq : ∃ u, early u = Hyper.mk (scalePower a) := by
    have lo : early s ≤ Hyper.mk (scalePower a) := by
      by_contra! hl
      rw [← norm_cpowN] at hs
      exact hs.not_ge (norm_mono (cpowN_pos a).le
        ((Hyper.projectsTo_mk.mpr (represents_cpowN a)).le (moderate s).represents hl.le))
    have hi : Hyper.mk (scalePower a) ≤ early t := le_of_not_gt fun hh =>
      ht.not_ge ((cost_upper t hh.le).trans le)
    have hts := (anti.reflect_lt (hs.trans (le.trans_lt ht))).le
    transfer i [h, lo, hi, hts]
    obtain ⟨u, -, e⟩ := intermediate_value_Icc' hts h.cont.continuousOn
      (show scalePower a i ∈ _ from ⟨lo, hi⟩)
    exact ⟨u, e⟩
  obtain ⟨u, hu⟩ := eq
  refine ⟨u, ?_⟩
  rw [cost, hu, (Hyper.projectsTo_mk.mpr (represents_cpowN a)).col, norm_cpowN]
  exact ⟨le_rfl, le⟩

theorem graph (t : RepresentativeSequence ℝ) (ht : Hyper.mk t ∈ Ico atG atI) :
    let r := Hyper.mk fun i => (program i).R (t i)
    r.Moderate ∧ Real.exp (pre (Hyper.mk t)) = ‖r.col‖ ^ (1.3 : ℝ) := by
  have eq : early (Hyper.mk t) = Hyper.mk fun i => (program i).R (t i) := by
    obtain ⟨h1, h2⟩ := ht
    transfer i [h1, h2]
    rw [clock, min_eq_left h2.le, max_eq_right h1]
  dsimp only
  rw [← eq]
  exact ⟨moderate _, by rw [pre, Real.exp_mul, Real.exp_log (zero_lt_one.trans_le (one _)), cost]⟩

end

end Tariff

/-! ## Gates and post-switch depth -/

open Cadence LayerGeneration

namespace Tariff

open BufferedCylinder WindingPlacement LaunchDepth
open scoped FastCol

variable [Scale] [p : Params]

section
variable [Separated p]

theorem clear {x y : Hyper ℝ} {a b c : 𝓡}
    (hx : x.ProjectsTo a) (hy : y.ProjectsTo c)
    (hab : a ≤ b) (hbc : b < c) (hn : ‖c - b‖ = Real.exp (-p.S 214)) :
    x ≤ y - 100 * margin := by
  have lt : 100 * cpowN (-p.S 208) < c - b := by
    by_contra! h
    have bad := norm_mono (sub_nonneg.mpr hbc.le) h
    rw [hn, norm_mul, norm_ofNat_col, norm_cpowN, one_mul, Real.exp_le_exp] at bad
    exact bad.not_gt (by separate)
  exact (hx.lt (hy.sub ((Hyper.projectsTo_ofNat _).mul rep_margin))
    (hab.trans_lt (lt_sub_comm.mp lt))).le

variable [Day] [Hall] [Act] [Encore] [GridOK]

theorem cuts [LayerGeneration.Premiere] [Screening]
    [LayerGeneration.Cache] [Premiere.OK] [Cache.Pins]
    (h : atI.ProjectsTo (t2.gate nodeF)) :
    ∃ _ : Cuts, Cuts.OK ∧ Cuts.Gates ∧ tg = atG ∧ ti = atI := by
  obtain ⟨v, hv⟩ := Hyper.exists_projectsTo (t2.gate nodeV)
  obtain ⟨b, hb⟩ := Hyper.exists_projectsTo (t1.gate nodeB)
  let : Cuts := ⟨atG, atI, v, b⟩
  refine ⟨inferInstance, ⟨atG_ge, gap, ?_, ?_, ?_⟩, ⟨h.col, hv.col, hb.col⟩, rfl, rfl⟩
  · exact clear h hv le_rfl
      (GridOK.timed₂.laws.gate_lt GridOK.fv GridOK.v.lt.le)
      ((GridOK.timed₂.laws.norm_gate GridOK.fv GridOK.v.lt.le).trans GridOK.timed₂.speed)
  · have neck_lt : neck < t1.launch := sub_lt_self _ (by norm_num)
    have v_lt : t2.gate nodeV < neck :=
      (GridOK.timed₂.laws.gate_lt GridOK.v.lt le_rfl).trans_eq GridOK.finish₂
    exact clear hv hb (v_lt.trans neck_lt).le
      (GridOK.timed₁.laws.launch_lt GridOK.b.lt.le)
      ((GridOK.timed₁.laws.norm_launch GridOK.b.lt.le).trans GridOK.timed₁.speed)
  · have hh : (0.30 : Hyper ℝ).ProjectsTo (t1.gate nodeH) := by
      rw [show t1.gate nodeH = 0.30 from sub_add_cancel ..]
      exact Hyper.projectsTo_ofScientific ..
    exact clear hb hh le_rfl
      (GridOK.timed₁.laws.gate_lt GridOK.bh GridOK.h.lt.le)
      ((GridOK.timed₁.laws.norm_gate GridOK.bh GridOK.h.lt.le).trans GridOK.timed₁.speed)

end

variable [Day] [Hall] [Act] [Encore] [Interlude] [Cuts]

open Classical in
/-- Depth cost on the last piece; extend constantly to the left. -/
def track (t : Hyper ℝ) : ℝ :=
  if (max ti t).Moderate then d₂ true 0 (max ti t).col else 1

def post (t : Hyper ℝ) := Real.log (track t) * 1.3

theorem track_late {t} (hi : ti ≤ t) (ht : t.Moderate) :
    track t = d₂ true 0 t.col := by
  simp [track, max_eq_right hi, ht]

variable [Depth₂]

theorem one_track t : 1 ≤ track t := by
  unfold track
  split
  · exact (Depth₂.line true).one_le (Nat.zero_le _) _
  · exact le_rfl

variable [Cuts.OK]

theorem track_bound t : track t ≤ d₂ true 0 ti.col := by
  unfold track
  split
  · exact Depth₂.anti _ (moderate_ti.col_le ‹_› (le_max_left ..))
  · exact (Depth₂.line true).one_le (Nat.zero_le _) _

theorem track_anti : Antitone track := by
  intro s t hst
  by_cases h : (max ti t).Moderate
  · have hp := ti_pos.le
    have le : max ti s ≤ max ti t := by gcongr
    have h' := h.of_le (hp.trans (le_max_left ..)) le
    rw [track, ite_eq_left h, track, ite_eq_left h']
    exact Depth₂.anti _ (h'.col_le h le)
  rw [track, ite_eq_right h]
  exact one_track _

variable [Separated p] [GridOK] [Cuts.Gates]

theorem band_post : Band 0 (p.B 871) post := by
  have price : d₂ true 0 ti.col ≤ R₂ nodeF := by
    apply (Depth₂.line true).suffixBand (Nat.zero_le _) GridOK.f.lt.le
    rw [Cuts.Gates.i]
    exact ⟨_, le_rfl, by rw [sub_self, norm_zero]; exact Real.exp_pos _⟩
  refine Band.depth one_track (fun t => ((track_bound t).trans price).trans GridOK.f.hi)
    (by separate) track_anti ?_
  intro a s t hs ht
  -- Need to hit an interval below the ti price. Thus the underlying
  -- depth hitting it gives us a time after ti.
  have lt := ht.trans_le (track_bound t)
  obtain ⟨x, h1, h2⟩ := Depth₂.reach (Nat.zero_le _) (Real.exp a)
    ⟨(one_track s).trans hs.le, le_trans ((Real.exp_le_exp.mpr
      (le_add_of_nonneg_right (by norm_num))).trans lt.le)
      ((Depth₂.line true).ceiling (Nat.zero_le _) _)⟩
  rw [buckle, ← Real.exp_add, add_comm] at h2
  have hx := h2.trans (Real.exp_le_exp.mpr (add_le_add le_rfl (show p.S 250 ≤ 0.1 by separate)))
  have xt := (Depth₂.anti _).reflect_lt (hx.trans_lt lt)
  obtain ⟨u, hu⟩ := Hyper.exists_projectsTo x
  refine ⟨u, ?_⟩
  rw [track_late (moderate_ti.represents.lt hu xt).le hu.moderate, hu.col]
  exact ⟨h1, hx⟩

end Tariff

open Tariff

public theorem weightStep :
    WStep (GridOK Depth₂ Premiere.OK Cache.Pins
      View.Booked View.Scene)
      (Cuts Cuts.OK Cuts.Gates Cuts.Layer Weight Weight.Gates Weight.Layer : Weight.OK) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  obtain ⟨c, hc, hg, hG, hI⟩ := cuts (View.Scene.f ▸
    Hyper.projectsTo_mk.mpr View.Booked.seats.f)
  let := weight pre post
  refine ⟨c, hc, hg, ⟨hG, hI⟩, inferInstance, ⟨?_⟩, ⟨?_⟩,
    ok band_pre band_post (by rw [hI]; exact pre_late)⟩
  · intro t hi ht
    change Real.exp (if t < ti then _ else post t) = _
    rw [ite_eq_right hi.not_gt, post, Real.exp_mul, Real.exp_log
      (zero_lt_one.trans_le (one_track t)), track_late hi ht]
  · intro t ht r
    change _ ∧ Real.exp (if Hyper.mk t < ti then pre (Hyper.mk t) else _) = _
    rw [ite_eq_left ht.2]
    rw [hG, hI] at ht
    exact graph t ht

end StableCascade.Tests

end

end OAI.MathematicalPhysics.NavierStokes
