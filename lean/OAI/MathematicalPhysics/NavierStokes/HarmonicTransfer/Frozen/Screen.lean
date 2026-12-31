module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrozenBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Linear response and screening

Paper II A8.6. First, for the linear moment we prove the Green
formula (for use in the dispersion calculation) and size (via
width gain integrating in speed). Then, linear spin-layer system:
the elastic feedback in moment is a contraction even on the
ambient packet space thanks to our bound on the linear moment.
Produce a resolvent for this feedback, and prove the properties of
screened responses.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Frozen
open Analysis.AsymptoticField Packet Compact Set
open scoped FastPack

/-! ## Moment calculation -/

section

variable [Scale]

lemma lift_left {w} {p : Ypk} (hp : Macro w p) (hk : kp p = p) : Left (liftQ p) :=
  Left.of_core (vert_liftQ.core hp.core) (by rw [← vert_liftQ.kp, hk])

/-- Take moment in pressure units. -/
def collect : Qpkt →L[𝓒] Ypk := (K : 𝓒) • intQ

lemma collect_eq (f : Qpkt) : collect f = (K : 𝓒) • intQ f := rfl

lemma collect_kp (f : Qpkt) : collect (kp f) = kp (collect f) := by
  simp only [collect_eq, vert_intQ.kp, ContinuousLinearMap.map_smul]

lemma collect_dz (f : Qpkt) : collect (dz f) = dz (collect f) := by
  simp only [collect_eq, vert_intQ.dz, ContinuousLinearMap.map_smul]

lemma collect_star (f : Qpkt) : collect (star f) = star (collect f) := by
  simp only [collect_eq, vert_intQ.star, star_smul]
  simp

lemma collect_macro {w f} (hf : CompactSym w f) : Macro w (collect f) :=
  hf.intQ.csmul _

lemma collect_apply (f : Qpkt) (i) {x} (hx : x ∈ ySlab.dom) :
    collect f i x = K • intervalIntegral (1 / 2) 4 (fun q => f i (x, q)) := by
  rw [collect_eq, Pack.smul_apply, TrigonometricField.smul_apply, algebraMap_smul, intQ_apply _ _ hx]
  rfl

/-- Speed integration gaining a width. -/
lemma collect_width {f : Qpkt} {i} {x} (hx : x ∈ ySlab.dom)
    {M : ℝ} (cs : Finset 𝓡)
    (h : ∀ q ∈ qBand.dom, ∃ c ∈ cs, ‖q - c‖ * ‖f i (x, q)‖ ≤ M) :
    ‖collect f i x‖ ≤ ‖K‖ * M := by
  rw [collect_apply f i hx, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact norm_intervalIntegral_le_of_centers
    (qBand.ni_interval (f i) hx qBand.lo_mem qBand.hi_mem)
    cs fun q hq => h q (qBand.uIcc_dom hq)

lemma lap_lift (p : Ypk) :
    lap (liftQ p) = liftQ (dz (dz p) + da (da p)) := by
  simp only [lap_eq, ContinuousLinearMap.map_add, vert_liftQ.dz, vert_liftQ.da]

variable [KPop]

def response (s : Bank) : Ypk →L[𝓒] Ypk :=
  collect ∘L den s ∘L liftQ

lemma response_eq (s) (p : Ypk) :
    response s p = collect (den s (liftQ p)) := rfl

variable [KPopBounds]

abbrev responseCost : ℝ := Real.exp (10 * Ex.b)

lemma response_at (s) {p i t M} (ht : t ∈ timeTile.dom) (hp : YAt p t i M) :
    YAt (response s p) t i (responseCost * M) := by
  obtain ⟨cs, hc⟩ := (KPopBounds.properties s).centers
  let J := Real.exp (6 * Ex.b) * ‖K‖ ^ 2
  have hJ : 0 ≤ J * M := mul_nonneg (by unfold J; positivity) hp.nonneg
  intro z y hy
  have hx : ((t, z), y) ∈ ySlab.dom := ⟨⟨ht, trivial⟩, hy⟩
  rw [response_eq]
  refine le_trans (b := ‖K‖ * (‖hM‖ * (J * M))) (collect_width hx cs ?_) ?_
  · intro q hq
    obtain ⟨c, hc, h⟩ := hc q
    refine ⟨c, hc, ?_⟩
    let r : Fiber := ⟨t, y, q, ht, hy, hq⟩
    have hl : Along (liftQ p) r i M := Along.lift fun z => hp z _ hy
    refine le_trans (mul_le_mul_of_nonneg_left (hl.den_fine s z) (norm_nonneg _)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hJ
  · rw [← mul_assoc ‖hM‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold J; tfast) hp.nonneg

variable [GratingSpectrum] [Data] [Formula]

omit [KPopBounds] in
lemma moment_response (s p) : moment s p = response s p :=
  Formula.moment_eq ..

lemma moment_at (s) {p i t M} (ht : t ∈ timeTile.dom) (hp : YAt p t i M) :
    YAt (moment s p) t i (responseCost * M) := by
  rw [moment_response]
  exact response_at s ht hp

lemma moment_macro (s) {w p} (hp : Macro w p) :
    Macro w (moment s p) := by
  rw [moment_response, response_eq]
  exact collect_macro (hp.compactLift.den s)

lemma moment_star (s p) : moment s (star p) = star (moment s p) := by
  simp only [moment_response, response_eq, vert_liftQ.star, den_star, collect_star]

omit [KPopBounds] in
lemma moment_kp (s) {p} (hk : kp p = p) : kp (moment s p) = moment s p := by
  have d (f : Qpkt) : kp (den s f) = den s (kp f) := (den_part _ _ _).symm
  rw [moment_response, response_eq, ← collect_kp, d, ← vert_liftQ.kp, hk]

lemma responds_aux : Responds where
  formula s {p} {w} hp hk i t ht y hy z hz := by
    have hx : ((t, z), y) ∈ ySlab.dom := ⟨⟨ht, trivial⟩, hy⟩
    rw [moment_response, response_eq, collect_apply _ _ hx]
    refine congrArg (_ • ·) (intervalIntegral_congr ?_)
    intro q hq
    dsimp only
    have hq' := qBand.uIcc_dom hq
    have dom (u) : (((t, u), y), q) ∈ qSlab.dom := ⟨⟨⟨ht, trivial⟩, hy⟩, hq'⟩
    rw [den_coeff, TrigonometricField.mul_apply, popFld_apply _ (dom z)]
    dsimp only
    conv_lhs =>
      rw [← Algebra.smul_def, ← div_mul_cancel₀ (popK s q) (pow_ne_zero 2 (qBand.ne hq'))]
    rw [mul_smul, fret_fret ht hy hq' (lift_left hp hk).lap i z hz]
    refine congrArg (_ • ·) (intervalIntegral_congr ?_)
    intro x _
    dsimp only
    rw [lap_lift, liftQ_apply _ _ (dom x)]

end

/-! ## Screened response -/

open Filter

section

variable {𝕜 E : Type} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

private lemma inverse (A : E →L[𝕜] E) (h : ‖A‖ < 1) :
    ∃ S : E →L[𝕜] E, (∀ x, S x = x + A (S x)) ∧ (∀ x, S (x - A x) = x) := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one h
  refine ⟨↑u⁻¹, fun x => sub_eq_iff_eq_add.mp ?_, fun x => ?_⟩
  · have h₁ := u.mul_inv
    rw [hu] at h₁
    exact DFunLike.congr_fun h₁ x
  · have h₂ := u.inv_mul
    rw [hu] at h₂
    exact DFunLike.congr_fun h₂ x

open scoped NNReal in
private lemma affine_induction (A : E →L[𝕜] E) (h : ‖A‖ < 1)
    {x y} (hx : y = x + A y)
    {P : E → Prop} (hc : IsClosed {z | P z})
    (h₀ : P x) (step : ∀ z, P z → P (x + A z)) : P y := by
  have ct : ContractingWith ‖A‖₊ (fun z => x + A z) :=
    ⟨h, fun u v => by rw [edist_add_left]; exact A.lipschitzWith u v⟩
  rw [ct.fixedPoint_unique hx.symm]
  apply hc.mem_of_tendsto (ct.tendsto_iterate_fixedPoint x)
  exact Eventually.of_forall <| fun n => (Set.MapsTo.iterate
    (f := fun z => x + A z) (s := {z | P z}) (fun z => step z) n) h₀

end

variable [Scale]

lemma YAt.pad {p i t M} (hp : YAt p t i M) (ht : t ∈ timeTile.dom) :
    YAt (Elastic.pad p) t i (Real.exp (-Ex.e) * M) := by
  intro z y hy
  have hx : ((t, z), y) ∈ ySlab.dom := ⟨⟨ht, trivial⟩, hy⟩
  exact Elastic.pad_point p hx fun u _ => hp u

variable [KPop] [KPopBounds]

private abbrev cost : ℝ := Real.exp (10 * Ex.b - Ex.e)

lemma feedback_at {p i t M} (ht : t ∈ timeTile.dom) (hp : YAt p t i M) :
    YAt (response .spin (Elastic.pad p)) t i (Real.exp (10 * Ex.b - Ex.e) * M) := by
  have h := response_at .spin ht (hp.pad ht)
  rwa [← mul_assoc, show responseCost * Real.exp (-Ex.e) = cost by tfast] at h

private def iterate : Ypk →L[𝓒] Ypk := response .spin ∘L Elastic.pad

omit [KPopBounds] in
private lemma iterate_eq (p) : iterate p = response .spin (Elastic.pad p) := rfl

private lemma feedback_lt : ‖iterate‖ < 1 := by
  refine lt_of_le_of_lt (b := cost) (iterate.opNorm_le_bound (by tfast) ?_) (by tfast)
  intro p
  rw [iterate_eq]
  exact YAt.norm_le fun i _ ht => feedback_at ht (.of_norm le_rfl)

/-- Inverse of identity minus the feedback. -/
lemma inverse_response :
    ∃ S : Ypk →L[𝓒] Ypk,
      (∀ m, S m = m + response .spin (Elastic.pad (S m))) ∧
      (∀ m, S (m - response .spin (Elastic.pad m)) = m) := by
  simpa only [iterate_eq] using inverse iterate feedback_lt

variable [GratingSpectrum] [Data] [Model] [Formula]

private lemma screen_induction {P : Ypk → Prop} (hc : IsClosed {p | P p})
    {p} (hp : P p) (step : ∀ q, P q → P (p + moment .spin (Elastic.pad q))) :
    P (screen p) := by
  have h := Model.screen_eq p
  simp only [moment_response, ← iterate_eq] at h step
  exact affine_induction iterate feedback_lt h hc hp step

omit [KPop] [KPopBounds] [GratingSpectrum] [Formula] in
lemma screen_ext {p q : Ypk} (h : q = p + moment .spin (Elastic.pad q)) :
    screen p = q :=
  congrArg screen (sub_eq_iff_eq_add.mpr h).symm |>.trans (Model.screen_inv q)

omit [KPop] [KPopBounds] [GratingSpectrum] [Formula] in
lemma outer_eq (p : Skt) : outer p = screen (moment .spin (liftY p)) := by
  refine (screen_ext ?_).symm
  have h := Model.outer_eq p
  rwa [Model.level_eq, ContinuousLinearMap.map_add] at h

/-! ## Fixed time estimates -/

variable {M : ℝ} {i : Label} {t : 𝓡}

lemma screen_at {p} (ht : t ∈ timeTile.dom) (hp : YAt p t i M) :
    YAt (screen p) t i M := by
  apply screen_induction YAt.closed hp
  intro q hq
  apply hp.add
  rw [moment_response]
  exact (feedback_at ht hq).mono (mul_le_of_le_one_left hp.nonneg (by tfast))

lemma screen_sub {p} (ht : t ∈ timeTile.dom) (hp : YAt p t i M) :
    YAt (screen p - p) t i (Real.exp (10 * Ex.b - Ex.e) * M) := by
  rw [Model.screen_eq, add_sub_cancel_left, moment_response]
  exact feedback_at ht (screen_at ht hp)

lemma outer_at {p} (ht : t ∈ timeTile.dom) (hp : SAt p t i M) :
    YAt (outer p) t i (responseCost * M) := by
  rw [outer_eq]
  exact screen_at ht (moment_at _ ht (hp.lift ht))

lemma level_sub {p} (ht : t ∈ timeTile.dom) (hp : SAt p t i M) :
    YAt (level p - liftY p) t i (Real.exp (10 * Ex.b - Ex.e) * M) := by
  have h := (outer_at ht hp).pad ht
  rw [Model.level_eq, add_sub_cancel_left]
  rwa [← mul_assoc, show Real.exp (-Ex.e) * responseCost = cost by tfast] at h

lemma level_at {p} (ht : t ∈ timeTile.dom) (hp : SAt p t i M) :
    YAt (level p) t i M := by
  rw [← sub_add_cancel (level p) (liftY p)]
  exact ((level_sub ht hp).mono (mul_le_of_le_one_left hp.nonneg (by tfast))).add (hp.lift ht)

/-! ## Preservation of macro packets -/

variable {w : Width}

lemma screen_macro {p} (hp : Macro w p) : Macro w (screen p) := by
  apply screen_induction isClosed_macro hp
  intro q hq
  exact hp.add (moment_macro _ (Elastic.macro_pad hq))

lemma outer_macro {p} (hp : Macro w p) : Macro w (outer p) := by
  rw [outer_eq]
  exact screen_macro (moment_macro _ (vert_liftY.isMacro hp))

lemma level_macro {p} (hp : Macro w p) : Macro w (level p) := by
  rw [Model.level_eq]
  exact (vert_liftY.isMacro hp).add (Elastic.macro_pad (outer_macro hp))

lemma screen_star (p) : screen (star p) = star (screen p) :=
  screen_ext (by simpa only [Elastic.pad_star, moment_star, star_add]
    using congrArg star (Model.screen_eq p))

lemma outer_star (p) : outer (star p) = star (outer p) := by
  simp only [outer_eq, vert_liftY.star, moment_star, screen_star]

lemma screen_kp {p} (hk : kp p = p) : kp (screen p) = screen p := by
  apply screen_induction (P := fun q => kp q = q) (isClosed_eq kp.continuous continuous_id) hk
  intro q hq
  have ha : kp (Elastic.pad q) = Elastic.pad q := by rw [← Elastic.pad_kp, hq]
  rw [ContinuousLinearMap.map_add, moment_kp _ ha, hk]

lemma outer_kp {p} (hk : kp p = p) : kp (outer p) = outer p := by
  rw [outer_eq]
  exact screen_kp (moment_kp _ (by rw [← vert_liftY.kp, hk]))

lemma level_kp {p} (hk : kp p = p) : kp (level p) = level p := by
  rw [Model.level_eq, ContinuousLinearMap.map_add, ← Elastic.pad_kp, outer_kp hk,
    ← vert_liftY.kp, hk]

end HarmonicTransfer.Frozen

end

end OAI.MathematicalPhysics.NavierStokes
