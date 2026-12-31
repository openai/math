module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDK.Tests
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Finance
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PassiveMotionAndEstimates
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Compose
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra

/-!
# Weather and chamber rates

Spatial cost bookkeeping; tools for meeting, comparing and restricting
the chamber hypotheses.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace VorticityPreparation.LocalizedVorticity

open Set
open scoped FastNormed FastVector ContDiff Finance

/-! ## Spatial rates; from realization to grade -/

section

variable {c : Caps} {I J : Set ℝ} {i k : ℕ} {A B : ℝ} {f g : ℝ → VF}

namespace Pace

theorem mono (h : Pace I k A f) (le : J ⊆ I) : Pace J k A f :=
  fun _ ht => h _ (le ht)

theorem congr (h : Pace I k A f) (he : EqOn g f I) : Pace I k A g :=
  fun _ ht => (he ht).symm ▸ h _ ht

theorem order (h : Pace I k A f) (le : i ≤ k) : Pace I i A f :=
  fun _ ht _ hx => (h _ ht _ hx).order le

theorem weaken (h : Pace I k A f) (le : A ≤ B) : Pace I k B f :=
  fun _ ht _ hx => (h _ ht _ hx).weaken le

end Pace

variable {S : MotionSchedule}

theorem MotionSchedule.Performs.seat (c : Caps) {A B : Set R3} (h : S.Performs (c.seated A))
    (le : A ⊆ B) : S.Performs (c.seated B) :=
  have cover : ControlBudget.Covers (c.seated A) (c.seated B) :=
    ⟨rfl, le_rfl, le_rfl, rfl, subset_rfl, subset_rfl, le, id⟩
  cover.performs h

variable [fund : c.Funds]

theorem Caps.Length.pos {d} (h : c.Length d) : 0 < d := by
  pay [h.1]

theorem Grade.lt (h : Grade c S) : S.a < S.b :=
  sub_pos.mp h.length.pos

/-- Grading is already fully paid by realization. -/
theorem MotionSchedule.Performs.regular {A} (h : S.Performs (c.seated A)) :
    S.Regular c := by
  obtain ⟨_, u, ⟨_, g⟩, e⟩ := h
  change ∀ t ∈ S.I, S.H t = periodize c.pay.L (u t) at e
  rw [fund.L] at e
  have pos : 0 < c.L := by pay []
  have r : c.L / 8 < c.L / 2 := by pay []
  have supp (t) : Function.support (u t) ⊆ Metric.closedBall 0 (c.L / 8) :=
    subset_trans (Function.support_subset_iff'.mpr fun x => g.field.supp t x) fund.supports
  have cx : CxPer ∞ c.L (fun t => periodize c.L (u t)) S.I :=
    ⟨SpatialContDiffOn.periodize (cxOn_of_contDiff g.field.smooth) pos r (fun _ _ => supp _),
      fun _ _ => isPer_periodize _ _⟩
  refine ⟨(cx.cxRPer pos isCompact_Icc).congr (fun t ht => e t ht), ?_, ?_⟩
  · intro t ht
    rw [e t ht, coordDivergence_periodize pos r (supp t), g.field.div, periodize_zero]
  · intro k t ht
    rw [e t ht]
    exact JetBoundOn.periodize pos r (supp t) fun x _ => (g.field.jet k (t, x)).slice_right

theorem MotionSchedule.Performs.grade {A} (h : S.Performs (c.seated A)) (hl : c.Length (S.b - S.a)) :
    Grade c S := ⟨h.regular, hl⟩

end

/-! ## Clipping

Resetting the wind and viscosity outside `I` (typically a right-open
time interval) to provide a global environment on the basis of data
on `I`.
-/

section

variable {a b : ℝ} {I J : Set ℝ} {e e' e'' : Env} {δ : ℝ}

namespace Env.Agrees

theorem refl : e.Agrees I e := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem mono (h : e.Agrees I e') (hs : J ⊆ I) : e.Agrees J e' :=
  ⟨h.w.mono hs, h.ν.mono hs⟩

theorem symm (h : e.Agrees I e') : e'.Agrees I e := ⟨h.w.symm, h.ν.symm⟩

theorem trans (h : e.Agrees I e') (k : e'.Agrees I e'') : e.Agrees I e'' :=
  ⟨h.w.trans k.w, h.ν.trans k.ν⟩

end Env.Agrees

theorem Env.ζ_eq_zero {r : Room} (hv : 0 < r.V) {t}
    (h : e.ν t = (((r.V ^ 2)⁻¹ : ℝ) : ℂ)) : e.ζ r t = 0 := by
  simp [Env.ζ, h, Complex.ofReal_ne_zero.mpr hv.ne']

namespace Caps

variable (c : Caps)

theorem agrees_clip (I : Set ℝ) (e : Env) : e.Agrees I (c.clip I e) := by
  classical
  exact ⟨fun t ht => (indicator_of_mem ht _).symm, fun t ht => by simp [clip, ht]⟩

theorem clip_w (I : Set ℝ) (e : Env) : (c.clip I e).w = I.indicator e.w := rfl

theorem clip_out {t} (ht : t ∉ I) : (c.clip I e).ν t = (c.V ^ 2)⁻¹ := by
  simp [clip, ht]

theorem clip_viscosity_local (hv : 0 < c.V) (hδ : 0 ≤ δ)
    (hn : ∀ t ∈ I, ‖e.ζ c.toRoom t‖ ≤ δ) :
    ∀ t, ‖(c.clip I e).ζ c.toRoom t‖ ≤ δ := by
  intro t
  by_cases h : t ∈ I
  · unfold Env.ζ; rw [(c.agrees_clip ..).symm.ν h]; exact hn t h
  · rw [Env.ζ_eq_zero hv (c.clip_out h), norm_zero]; exact hδ

theorem clip_local (h : e.Agrees I e') : c.clip I e = c.clip I e' := by
  refine Env.ext ?_ ?_
  · rw [clip_w, clip_w]
    exact indicator_congr h.w
  · funext t
    by_cases ht : t ∈ I
    · simpa [clip, ht] using h.ν ht
    · rw [c.clip_out ht, c.clip_out ht]

end Caps

theorem Pace.clip {c : Caps} {k B} (hp : Pace I k B e.w) (hb : 0 ≤ B) :
    Pace J k B (c.clip I e).w := by
  intro t _
  rw [c.clip_w]
  by_cases ht : t ∈ I
  · rw [indicator_of_mem ht]; exact hp t ht
  · rw [indicator_of_notMem ht]; exact fun _ _ => JetBoundAt.zero.weaken hb

theorem SDK.TestTape.indicator {m f} (hf : SDK.TestTape m I f) :
    SDK.TestTape m J (fun z => I.indicator (f z)) := by
  intro t _
  by_cases ht : t ∈ I
  · exact (hf t ht).congr fun _ _ => indicator_of_mem ht _
  · exact SDK.TestVF.zero.congr fun _ _ => indicator_of_notMem ht _

theorem SDK.TestEnv.clip {m e} (he : SDK.TestEnv m I e) (c : Caps) :
    SDK.TestEnv m J (fun z => c.clip I (e z)) where
  w := he.w.indicator
  ν t := by
    by_cases ht : t ∈ I
    · exact (he.ν t).congr fun _ _ => (c.agrees_clip ..).symm.ν ht
    · exact (SDK.Test.real ((c.V ^ 2)⁻¹)).congr fun _ _ => c.clip_out ht

namespace Env

variable {c : Caps}

theorem Regular.clip_univ (he : e.Regular c.toRoom (Ico a b)) :
    (c.clip (Ico a b) e).Regular c.toRoom univ where
  reg := he.reg.indicator_Ico
  div t _ := by
    by_cases h : t ∈ Ico a b
    · rw [(c.agrees_clip ..).symm.w h]; exact he.div t h
    · rw [c.clip_w, indicator_of_notMem h]; exact Sol.zero.div
  ν := by
    rw [← union_compl_self (Ico a b)]
    exact ((he.ν.mono (subset_univ _)).congr (c.agrees_clip ..).symm.ν).union
      ((continuousOnR_of_continuousOn continuousOn_const).congr (fun _ ht => c.clip_out ht))
      rightClosed_Ico rightClosed_compl_Ico

theorem Small.clip [c.Funds] (he : e.Small c.toRoom δ (Ico a b)) :
    (c.clip (Ico a b) e).Small c.toRoom δ (Icc a b) where
  toRegular := he.toRegular.clip_univ.mono (subset_univ _)
  viscosity := c.clip_viscosity_local (by pay []) ((norm_nonneg _).trans (he.viscosity 0))
    (fun t _ => he.viscosity t)
  w t _ := by
    by_cases h : t ∈ Ico a b
    · rw [(c.agrees_clip ..).symm.w h]; exact he.w t h
    · rw [c.clip_w, indicator_of_notMem h]
      refine le_trans (JetBoundOn.sup_le (fun _ _ => JetBoundAt.zero) univ_nonempty) ?_
      exact div_nonneg ((norm_nonneg _).trans (he.viscosity t)) (by pay [])

end Env

end

/-!
## Passing between chambers of weather

For allows hypotheses and decreasing E applications.
`he.clip` (Small) takes Ico weather to Icc weather.
Costs hypotheses can usually be paid with `finance [hE, ...]`.

For example (hE : c.Allows E):

* Mild → Spring: `he.spring hE`, any badge B
* Spring → Allowed at `c.cell E B`: `he.allowed hE`
* Mild or Spring → Calm: `he.calm hE`
* Lower E: `he.lower hpos hle`
* After a `Nudge` costing ≤ high⁻¹ from Mild:
  `he.spring_nudge hE bias cost`
* Ditto Spring → Allowed: `he.allowed_nudge hE bias cost`
-/

section

variable {c : Caps} {E E' : ℝ} {B : Set R3}
  {I J : Set ℝ} {e e' : Env} {t δ w g : ℝ}

namespace Caps.Calm

theorem mono (he : c.Calm I e) (h : J ⊆ I) : c.Calm J e :=
  ⟨he.toRegular.mono h, he.viscosity, fun t ht => he.speed t (h ht)⟩

theorem of_charged (he : e.Charged c.toRoom B δ w g I) (hd : δ ≤ 1 / 2) (hw : w ≤ c.V) :
    c.Calm I e :=
  ⟨he.toRegular, fun t => (he.viscosity t).trans hd,
    fun t ht => (he.speed t ht).mono hw⟩

variable [c.Funds]

theorem near (he : c.Calm I e) : Chamber.Near e.ν univ (c.V ^ 2)⁻¹ (1 / 2) :=
  near_of_ζ he.ν he.viscosity (by pay []) le_rfl

end Caps.Calm

variable [c.Funds]

namespace Env.Charged

theorem lower (he : c.Spring B E I e) (hpos : 0 < E') (hle : E' ≤ E) :
    c.Spring B E' I e := by
  have h := Real.rpow_le_rpow_of_nonpos hpos hle (show (-3.991 : ℝ) ≤ 0 by norm_num)
  exact he.weaken h (div_le_div_of_nonneg_right h (by pay [])) le_rfl

theorem allowed_nudge (he : c.Spring B E I e) (hE : c.Allows E)
    (hn : e.Nudge c.toRoom I t e') (ht : t ≤ c.high⁻¹) :
    e'.Allowed (c.cell E B) I := by
  change e'.Charged c.toRoom B (E ^ (-3.99 : ℝ)) (E ^ (-3.99 : ℝ) / c.V) (c.V ^ (-0.35 : ℝ)) I
  exact (he.nudge hn).weaken (by pay [hE]) (by pay [hE, ht]) (by pay [ht])

theorem allowed (he : c.Spring B E I e) (hE : c.Allows E) :
    e.Allowed (c.cell E B) I :=
  he.allowed_nudge hE (he.toRegular.self le_rfl) (by pay [])

theorem calm (he : c.Spring B E I e) (hE : c.Allows E) : c.Calm I e :=
  .of_charged he (by pay [hE]) (by pay [hE])

theorem spring (he : c.Cool E I e) (hE : c.Allows E) :
    c.Spring B E I e :=
  (he.enlarge (empty_subset _)).weaken (by pay [hE]) (by pay [hE]) (by pay [hE])

end Env.Charged

namespace Env.Small

theorem weaken {r : Room} (he : e.Small r δ I) (hd : δ ≤ t) (hv : 0 ≤ r.V) :
    e.Small r t I :=
  ⟨he.toRegular, fun s => (he.viscosity s).trans hd,
    fun s hs => (he.w s hs).trans (div_le_div_of_nonneg_right hd hv)⟩

theorem lower (he : c.Mild E I e) (hpos : 0 < E') (hle : E' ≤ E) :
    c.Mild E' I e :=
  he.weaken (Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num)) (by pay [])

theorem cool_nudge (he : c.Mild E I e) (hE : c.Allows E)
    (hn : e.Nudge c.toRoom I c.high⁻¹ e') :
    c.Cool E I e' :=
  ((he.charged (by pay [])).nudge hn).weaken (by pay [hE]) (by pay [hE]) (by pay [hE])

theorem cool (he : c.Mild E I e) (hE : c.Allows E) : c.Cool E I e :=
  he.cool_nudge hE (he.toRegular.self (by pay []))

theorem spring_nudge (he : c.Mild E I e) (hE : c.Allows E)
    (hn : e.Nudge c.toRoom I t e') (ht : t ≤ c.high⁻¹) :
    c.Spring B E I e' :=
  (he.cool_nudge hE (hn.relax ht)).spring hE

theorem spring (he : c.Mild E I e) (hE : c.Allows E) : c.Spring B E I e :=
  (he.cool hE).spring hE

theorem calm (he : c.Mild E I e) (hE : c.Allows E) : c.Calm I e :=
  (he.spring (B := ∅) hE).calm hE

end Env.Small

end

/-! ## Drift bounds -/

section

variable {c : Caps} {S : MotionSchedule} {e : Env}
variable {k : ℕ} {D t : ℝ}

namespace MotionSchedule.Regular

variable (h : S.Regular c)
include h

theorem speed (t) (ht : t ∈ S.I) (x) : ‖S.H t x‖ ≤ c.pay.P :=
  ((h.jet 0 t ht).everywhere x).norm_le

variable [c.Funds]

theorem jets (k) (hk : k ≤ c.depth) (t) (ht : t ∈ S.I) :
    JetBoundOn k 1 1 (S.H t) univ (c.tax k ^ (0.001 : ℝ)) :=
  (c.quote hk (by pay []) (h.jet k t ht)).weaken (by pay [])

theorem drift_reg (he : e.Regular c.toRoom S.I) :
    CxRPer ∞ c.L (S.drift e) S.I :=
  MotionSchedule.drift_regular (by pay []) h.reg he

theorem drift_speed (he : c.Calm S.I e) (t) (ht : t ∈ S.I) : SupLe (S.drift e t) (2 * c.V) :=
  fun x => by
    rw [MotionSchedule.drift, Pi.add_apply, Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_ofRealVec]
    pay [h.speed t ht x, he.speed t ht x]

theorem drift_jets (ht : t ∈ S.I) (hk : k ≤ c.depth) (hp : Jets k D (e.w t)) :
    Jets k (c.tax k ^ (0.001 : ℝ) + D) (S.drift e t) :=
  fun x hx => ((h.jets k hk t ht x hx).map_of_le_one (ofRealVec ℂ)
    norm_ofRealVec_le_one).add (hp x hx)

theorem «prefix» {F} (le : S.a ≤ S.b) (he : c.Calm S.I e)
    (plays : Plays c.toRoom S e F) : RunPrefix c.toRoom S e F S.b where
  L := by pay []
  time := right_mem_Icc.mpr le
  H := h.reg
  div_H := h.div
  env := he.toRegular
  visc := he.near.visc
  toAdvects := plays

end MotionSchedule.Regular

end

/-! ## A chamber solution in good weather -/

structure Scene (c : Caps) (S : MotionSchedule) (e : Env) (F : VF) : Prop where
  grade : Grade c S
  calm : c.Calm S.I e
  plays : Plays c.toRoom S e F

namespace Scene

variable {c : Caps} [c.Funds] {S : MotionSchedule} {e : Env} {F : VF}
  (h : Scene c S e F)
include h

theorem «prefix» : RunPrefix c.toRoom S e F S.b :=
  h.grade.prefix h.grade.lt.le h.calm h.plays

theorem probe_le [KernelTheory] [Chamber.ViscousTheory] {g A : ℝ} {f : VF}
    (hg : Gain c.L e.ν (wind c.toRoom S e F) S.a S.b g)
    (hf : WellField c.L f) (hA : SupLe f A)
    (t) (ht : t ∈ S.I) : SupLe (probe c.toRoom S e F f t) (g * A) :=
  hg.bound_at (h.prefix.test hf).toAdvects (probe_start .. ▸ hA) ht

end Scene

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
