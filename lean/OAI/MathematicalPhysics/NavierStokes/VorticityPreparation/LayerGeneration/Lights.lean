module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RiggingBasic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.SharpEstimatesInMovingFrame
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Chart.ThreadEquation
import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.LP

open Filter Set
open scoped Topology ContDiff FastVector

open VortexLayer.Chart (Thread)

/-- Global frame from a motion on the torus. -/
def replay (F : Motion) : Reed where
  B t x := F.D t (F.symm t x)
  C t x := F.B t (F.symm t x)
  ρ := 0

/-- Rigging as a reference current on its torus. -/
def arena (d : Rigging) : Arena := ⟨d.L, d.H⟩

/-- Rate vector of a chart's axes: ax' = −ax diag(rate). -/
def rate (R : ℝ → ℝ) (t : ℝ) : R3 :=
  (deriv R t / R t) • !₂[-1, -1, 2]

/-- Test the equation along reference trajectories. -/
lemma material {I : Set ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Field E} (hc : SpatialContDiffOn 1 f (I ×ˢ univ))
    {F : Motion} {H : Field R3} (hv : EqOn F.velocity H I)
    (h : ∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => f s (F s x)) (g t (F t x)) I t) :
    HasDtR f (fun t y => g t y - advect (H t) (f t) y) I := by
  intro y
  refine ⟨?_, fun t ht => ?_⟩
  · exact hc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht, trivial⟩
  obtain ⟨x, rfl⟩ := (F.bijective t).surjective y
  refine HasDerivWithinAt.mono ((hc.chain_iff ht univ_mem self_mem_nhdsWithin
    (F.hasDerivAt t x).hasDerivWithinAt _).mp ?_) inter_subset_left
  dsimp only
  rw [hv ht, advect_eq_fderiv, sub_add_cancel]
  exact h t ht x

local notation "𝕋" => Mat 3 3

/-- Along-path characterization sufficient for a good frame. -/
lemma Reed.good_of_thread {p : TierBudgets} {r : Arena} {s : Segment} {F : Motion}
    (hv : EqOn F.velocity r.H s.I)
    {w : Reed} (hb : CxPer 1 r.L w.B s.I) (hc : CxPer 1 r.L w.C s.I)
    (hr : ContinuousOn w.ρ s.I)
    (hd : ∀ t ∈ s.I, ∀ x,
      Thread s.I t (jacobian (r.H t) (F t x)) (diagonal (w.ρ t)) (fun u => w.B u (F u x)) ∧
      Thread s.I t (diagonal (w.ρ t)) (jacobian (r.H t) (F t x)) (fun u => w.C u (F u x)))
    (hjb : ∀ t ∈ s.I, ∀ x, JetBoundAt 1 1 1 (w.B t) x (p.bond 155000))
    (hjc : ∀ t ∈ s.I, ∀ x, JetBoundAt 1 1 1 (w.C t) x (p.bond 155000))
    (hs : ∀ t ∈ s.I, ‖w.ρ t‖ ≤ p.bond 155000) :
    w.Good p r s := by
  refine ⟨hb, hc, continuousOnR_of_continuousOn hr, ?_, ?_, ?_, ?_, hs⟩
  · exact material hb.toSpatialContDiffOn hv (fun t ht x => (hd t ht x).1)
  · exact material hc.toSpatialContDiffOn hv (fun t ht x => (hd t ht x).2)
  · exact fun t ht => JetBoundOn.sup_le (fun x _ => hjb t ht x) univ_nonempty
  · exact fun t ht => JetBoundOn.sup_le (fun x _ => hjc t ht x) univ_nonempty

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : R3 → E} {x : R3} {σ r A : ℝ}

lemma jet_unit (h : JetBoundAt 1 σ r f x A) (hr : 0 < r) (hr' : r ≤ 1) :
    JetBoundAt 1 1 1 f x (r⁻¹ * A) := by
  have h' := h.scale ((one_le_inv₀ hr).mpr hr')
  rw [inv_mul_cancel₀ hr.ne', pow_one] at h'
  exact ⟨h.smooth, by simpa only [jetNorm_one] using h'.le⟩

lemma jet_pd (h : JetBoundAt 1 1 1 f x A) (i : Fin 3) : ‖partialDeriv i f x‖ ≤ A := by
  apply (norm_partialDeriv_le i).trans
  simpa using h.fderiv_le zero_lt_one le_rfl

end

/-! ## Replay -/

section
variable {F : Motion} {t : ℝ} {x : R3} {P l n : ℝ}

lemma replay_dual (F : Motion) (t : ℝ) (x : R3) :
    (replay F).C t x * (replay F).B t x = 1 :=
  F.B_mul_D ..

lemma replay_B (F : Motion) (t : ℝ) : (replay F).B t = F.symm.B t := rfl

lemma replay_C (F : Motion) (t : ℝ) : (replay F).C t = F.symm.D t := by
  funext y
  simp only [replay, Motion.B, F.apply_symm_apply]

lemma replay_B_apply (F : Motion) (t : ℝ) (x : R3) :
    (replay F).B t (F t x) = F.D t x := by rw [replay_B, F.B_symm_apply]

lemma replay_C_apply (F : Motion) (t : ℝ) (x : R3) :
    (replay F).C t (F t x) = F.B t x := by rw [replay_C, F.D_symm_apply]

private lemma replay_jet (h : F.Warp t x P l n) :
    JetBoundAt 1 1 1 ((replay F).B t) (F t x) (P * n * (P * l)) ∧
      JetBoundAt 1 1 1 ((replay F).C t) (F t x) (P * n * (P * n)) := by
  have h₁ := inv_pos.mpr h.symm.pos_mul
  have h₂ := (inv_le_one₀ h.symm.pos_mul).mpr h.symm.one_le_mul
  rw [replay_B, replay_C]
  simpa only [inv_inv] using And.intro
    (jet_unit (h.symm.jetNorm_B 1) h₁ h₂) (jet_unit (h.symm.jetNorm_D 1) h₁ h₂)

lemma replay_good {p : TierBudgets} {r : Arena} {s : Segment}
    (hp : F.Per r.L) (hv : EqOn F.velocity r.H s.I)
    (h : ∀ t ∈ s.I, ∀ x, ∃ P l n, F.Warp t x P l n ∧
      P ≤ p.tierBudget 290000 ∧ l * n ≤ p.tierBudget 290000) :
    (replay F).Good p r s := by
  have hj (t : ℝ) (ht : t ∈ s.I) (y : R3) :
      JetBoundAt 1 1 1 ((replay F).B t) y (p.bond 155000) ∧
      JetBoundAt 1 1 1 ((replay F).C t) y (p.bond 155000) := by
    obtain ⟨x, rfl⟩ := (F.bijective t).surjective y
    obtain ⟨P, l, n, w, hp, hl⟩ := h t ht x
    obtain ⟨b, c⟩ := replay_jet w
    refine ⟨b.weaken ?_, c.weaken ?_⟩ <;>
      payfund [hp, hl, w.one_le, w.one_le_l, w.one_le_n]
  refine Reed.good_of_thread hv
    ((CxPer.compMotion hp.cxPer_D hp.symm le_rfl).of_le (by simp))
    ((CxPer.compMotion hp.cxPer_B hp.symm le_rfl).of_le (by simp))
    continuousOn_const ?_ (fun _ ht y => (hj _ ht y).1) (fun _ ht y => (hj _ ht y).2) ?_
  · intro t ht x
    have : (replay F).ρ t = 0 := rfl
    simp only [← hv ht, this, replay_B_apply, replay_C_apply, map_zero, jacobian_eq_fderiv,
      Thread, mul_zero, zero_mul, sub_zero, zero_sub]
    exact ⟨(F.hasDerivAt_D ..).hasDerivWithinAt, (F.hasDerivAt_B ..).hasDerivWithinAt⟩
  · intro t ht
    simpa [replay] using (p.pos (300000 + 155000)).le

/-- Change both frame and Hessian direction to get the product of rates,
not a higher power. -/
lemma replay_rel (h : F.Warp t x P l n) (i : Fin 3) :
    ‖(replay F).C t (F t x) * partialDeriv i ((replay F).B t) (F t x)‖ ≤ (P * n) * (P * l) := by
  let y := F t x
  let C := (replay F).C t
  let B := (replay F).B t
  have bc : C * B = Function.const _ 1 := funext (replay_dual F t)
  obtain ⟨jb, jc⟩ := replay_jet h
  have dc : DifferentiableAt ℝ C y := jc.smooth.differentiableAt (by simp)
  have db : DifferentiableAt ℝ B y := jb.smooth.differentiableAt (by simp)
  have hid : C y * partialDeriv i B y = -(partialDeriv i C y * B y) := by
    rw [eq_neg_iff_add_eq_zero]
    have he := fderiv_mul' dc db
    rw [bc, fderiv_const] at he
    exact DFunLike.congr_fun he.symm (unitVec i)
  have hsym (v w : R3) : fderiv ℝ C y v w = fderiv ℝ C y w v := by
    rw [show C = _ from replay_C F t]
    exact ((F.symm.smooth_at t).contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
  have hc : C ∘ F t = F.B t := funext (replay_C_apply F t)
  have hd : fderiv ℝ (F.B t) x = (fderiv ℝ C y).comp (B y) := by
    rw [← hc, fderiv_comp _ dc (F.diff t x), show B y = _ from replay_B_apply F t x]
    rfl
  change ‖C y * partialDeriv i B y‖ ≤ _
  rw [hid, norm_neg]
  refine le_trans ?_ h.fderiv_B
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖fderiv ℝ C y (unitVec i) (B y v)‖ ≤ _
  rw [hsym, ← ContinuousLinearMap.comp_apply, ← hd]
  simpa using (fderiv ℝ (F.B t) x).le_opNorm₂ v (unitVec i)

/-! ## Ground: frames on short sight lines -/

/-- Short-watch frame by replaying the globe from the current time. -/
lemma restingGround {d : Rigging} (h : d.Coarse) {s : Segment}
    (ha : release ≤ s.a) (hb : s.b ≤ d.f) :
    Ground d.p (arena d) s d.Θ := by
  have hs : s.I ⊆ Icc release d.f := Icc_subset_Icc ha hb
  refine ⟨fun t ht => h.theta_range t (hs ht), h.theta_mono.mono hs, h.theta_cont.mono hs, ?_⟩
  intro a b ha hab hb hratio
  have ia := hs ⟨ha, hab.trans hb⟩
  have ib := hs ⟨ha.trans hab, hb⟩
  let P := (d.p.tierBudget 117000) ^ (0.2 : ℝ)
  let F := (d.globe.symm.freeze a).trans d.globe
  have per : F.Per d.L := Motion.Per.trans (fun _ => h.per.symm a) h.per
  have vel : EqOn F.velocity (arena d).H (Icc a b) :=
    fun t _ => (Motion.velocity_freeze_trans ..).trans (congrFun h.velocity t)
  have warp (t) (ht : t ∈ Icc a b) : F.Tame t P := by
    have it := hs ⟨ha.trans ht.1, ht.2.trans hb⟩
    refine Motion.Tame.mono
      (((h.change a t ia.1 ht.1 it.2).tame t).congr (show _ = F t from rfl)) ?_
    payfund [hratio, (h.theta_range a ia).1, (h.theta_range t it).1, h.theta_mono it ib ht.2]
  refine ⟨replay F, rfl, replay_good per vel ?_, ?_⟩
  · exact fun t ht x => ⟨P, 1, 1, warp t ht x, by payfund [], by payfund []⟩
  · intro t ht y
    obtain ⟨x, rfl⟩ := (F.bijective t).surjective y
    obtain ⟨jb, jc⟩ := replay_jet (warp t ht x)
    have hP : P * 1 * (P * 1) ≤ d.p.tierBudget 117000 := by payfund []
    exact ⟨replay_dual .., jb.norm_le.trans hP, jc.norm_le.trans hP,
      fun i => (jet_pd jb i).trans hP⟩

/-! ## Axis stretching -/

open VortexLayer

lemma rate_cont {R : ℝ → ℝ} {G : ℝ} {I : Set ℝ} (h : Clocked R G I) :
    ContinuousOn (rate R) I :=
  (((h.smooth.continuous_deriv le_rfl).continuousOn.div h.smooth.continuous.continuousOn
    (fun _ ht => (zero_lt_one.trans_le (h.one _ ht)).ne')).smul continuousOn_const)

lemma rate_norm {R : ℝ → ℝ} {G : ℝ} {I : Set ℝ} (h : Clocked R G I) (ht : t ∈ I) :
    ‖rate R t‖ ≤ G * 4 := by
  have hp := zero_lt_one.trans_le (h.one _ ht)
  have hd : |deriv R t| / R t ≤ G := (div_le_iff₀ hp).mpr (h.rate _ ht)
  rw [rate, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hp]
  refine mul_le_mul_of_nonneg hd ((norm_le_sum_coord _).trans ?_) (by positivity) (by norm_num)
  rw [Fin.sum_univ_three]
  change ‖(-1 : ℝ)‖ + ‖(-1 : ℝ)‖ + ‖(2 : ℝ)‖ ≤ 4
  norm_num

lemma diagonal_rate (R : ℝ → ℝ) (t : ℝ) :
    diagonal (rate R t) = (-(deriv R t / R t)) • vertScale (-2) := by
  let w : R3 := !₂[1, 1, -2]
  have e : rate R t = (-(deriv R t / R t)) • w := by
    rw [rate, neg_smul, ← smul_neg]
    congr 1
    ext i
    fin_cases i <;> simp [w]
  rw [e, map_smul, vertScale_eq_matDiag]
  rfl

lemma thread_ax {c : Chart} {G : ℝ} {I : Set ℝ} (h : Clocked c.R G I) (ht : t ∈ I) :
    Thread I t 0 (diagonal (rate c.R t)) c.ax := by
  rw [diagonal_rate]
  have hd := (h.smooth.differentiable (by simp) t).hasDerivAt
  have hp := zero_lt_one.trans_le (h.one _ ht)
  exact Chart.thread_ax hp.ne' (hd.congr_deriv (by field_simp))

end

open VortexLayer

/-! ## Winding -/

/-- A transported mask with good frames in the hot zone:

* `moving`: cheap, with winding rates.
* `raw`: Jacobian times any fixed basis S (within crude costs).
  No rates. B priced essentially by ‖ax⁻¹ S‖, C by ‖S⁻¹ ax‖. -/
structure Torch (d : Rigging) (b : Flat) (c : Chart) (s : Segment) : Prop where
  mask : Mask (arena d) s (d.fire b c)
  grad : ∀ t ∈ s.I, ∀ x,
    ‖fderiv ℝ (d.fire b c t) x‖ ≤ d.p.tierBudget 116000 * c.R t / b.r
  norm : ∀ t ∈ s.I, bcNorm 1 (d.fire b c t) ≤ d.p.tierBudget 116000 * c.R t / b.r
  push : ∀ t ∈ s.I, ∀ {x y}, c.LabelAt d.L t y x → d.fire b c t y = b.hot x
  label : ∀ t ∈ s.I, ∀ {y}, 0 < d.fire b c t y → ∃ x, c.LabelAt d.L t y x
  moving : ∃ w : Reed, w.Good d.p (arena d) s ∧ w.ρ = rate c.R ∧
    ∀ t ∈ s.I, ∀ x, 0.02 ≤ d.fire b c t x → w.TameAt d.p t x
  raw (S : Mat 3 3) (hi : S.inverse * S = 1)
      (h : ‖S‖ ≤ d.p.tierBudget 252000) (h' : ‖S.inverse‖ ≤ d.p.tierBudget 252000) :
    let M := fun t => (c.ax t).inverse * S
    ∃ w : Reed, w.Good d.p (arena d) s ∧ w.ρ = 0 ∧
      ∀ t ∈ s.I, ∀ y, 0.02 ≤ d.fire b c t y →
        w.C t y * w.B t y = 1 ∧
        ‖w.B t y‖ ≤ d.p.tierBudget 116000 * ‖M t‖ ∧
        ‖w.C t y‖ ≤ d.p.tierBudget 116000 * ‖(M t).inverse‖ ∧
        (∀ x, c.LabelAt d.L t y x → w.B t y = fderiv ℝ (c.F t) x * S) ∧
        ∀ i, ‖w.C t y * partialDeriv i (w.B t) y‖ ≤
          d.p.tierBudget 116000 * ‖(M t).inverse‖ * ‖M t‖

namespace Wick
variable {d : Rigging} {b : Flat} {c : Chart} {I : Set ℝ} {t u : ℝ} {x y : R3}

/-- Data for the masked frame construction (wick, ready to burn). -/
structure Dry (d : Rigging) (b : Flat) (c : Chart) (I : Set ℝ) : Prop where
  deck : d.Deck b c I
  coarse : d.Coarse
  interval : Convex ℝ I
  cap : ∀ t ∈ I, c.R t ≤ d.p.tierBudget 251000

namespace Dry

variable (h : Dry d b c I)
include h

lemma vel : EqOn d.globe.velocity d.H I := fun _ _ => congrFun h.coarse.velocity _

lemma label (ht : t ∈ I) (hu : u ∈ I) (hx : c.LabelAt d.L t (d.globe t y) x) :
    c.LabelAt d.L u (d.globe u y) x := by
  obtain ⟨hm, k, he⟩ := hx
  refine ⟨hm, k, ?_⟩
  rw [h.deck.transport t u ht hu x hm, ← h.coarse.per.perShift,
    ← h.coarse.per.symm.perShift, ← he, Motion.symm_apply_apply]

lemma detour {E : Type} [Zero E] (ht : t ∈ I) (hu : u ∈ I)
    (hno : ¬ ∃ z, c.LabelAt d.L t (d.globe t y) z) (f : R3 → E) :
    c.push d.L u f (d.globe u y) = 0 := by
  rw [Chart.push, dite_eq_right]
  rintro ⟨z, hz⟩
  exact hno ⟨z, h.label hu ht hz⟩

lemma hot_cx : SpatialContDiffOn ∞ (fun _ => b.hot) (I ×ˢ c.dom) := by
  refine cxOn_space fun t x hx => ?_
  have hj : ContDiffAt ℝ ∞ (d.fire b c t) (c.F t x) :=
    contDiffAt_infty.mpr fun k => (h.deck.fire_jet hx.1 k _ trivial).smooth
  refine (hj.comp x (h.deck.fits.smooth.smooth hx)).congr_of_eventuallyEq ?_
  exact (h.deck.fits.dom_open.eventually_mem hx.2).mono fun _ hm =>
    (h.deck.fire_F hx.1 hm).symm

lemma fire_reg : CxPer ∞ d.L (d.fire b c) I :=
  ⟨h.deck.fits.cx_push h.deck.interior le_rfl h.hot_cx
    (fun _ _ => h.deck.hot_per.descends)
    (fun _ _ _ _ hx => image_eq_zero_of_notMem_tsupport hx),
   fun _ ht => h.deck.fire_per ht⟩

lemma transport (ht : t ∈ I) (hu : u ∈ I) (y : R3) :
    d.fire b c t (d.globe t y) = d.fire b c u (d.globe u y) := by
  by_cases hy : ∃ z, c.LabelAt d.L t (d.globe t y) z
  · obtain ⟨z, hz⟩ := hy
    exact (h.deck.fire_eq ht hz).trans (h.deck.fire_eq hu (h.label ht hu hz)).symm
  · exact (h.detour ht ht hy _).trans (h.detour ht hu hy _).symm

lemma fire_mask {s : Segment} (hs : s.I ⊆ I) : Mask (arena d) s (d.fire b c) := by
  refine ⟨h.fire_reg.mono hs, ?_, fun t _ y => h.deck.fire_range t y⟩
  refine (material (g := 0) (h.fire_reg.toSpatialContDiffOn.of_le (by simp)) h.vel ?_).mono hs
  intro t ht y
  exact (hasDerivWithinAt_const _ _ (d.fire b c t (d.globe t y))).congr
    (fun _ hu => h.transport hu ht y) rfl

end Dry

/-- Auxiliary cutoff, on label temperature, transitioning from .005 to .01. -/
def clip (a : ℝ) := Real.smoothTransition (200 * a - 1)

/-- Admissible matrix field on label chart, controlled in the ax metric. -/
structure Oil (d : Rigging) (c : Chart) (I : Set ℝ) (f : Field 𝕋) : Prop where
  reg : SpatialContDiffOn 1 f (I ×ˢ c.dom)
  desc (t : ℝ) : t ∈ I → c.Descends (f t)
  jet (t : ℝ) : t ∈ I → ∀ x ∈ c.dom,
    JetBoundAt 1 2 ((4 * d.p.geo)⁻¹) (fun z => f t (x + c.ax t z)) 0 (160 * d.p.geo ^ 4)

/-- Push oil to the torus, with cutoff. -/
def flame (d : Rigging) (b : Flat) (c : Chart) (f : Field 𝕋) : Field 𝕋 :=
  fun t => c.push d.L t (fun x => clip (b.hot x) • f t x)

lemma flame_eq (f : Field 𝕋) :
    flame d b c f t y = clip (d.fire b c t y) • c.push d.L t (f t) y := by
  unfold flame Rigging.fire Chart.push
  split
  · rfl
  · rw [smul_zero]

namespace Dry

variable (h : Dry d b c I) {f : Field 𝕋}
include h

lemma reg (hf : Oil d c I f) : CxPer 1 d.L (flame d b c f) I := by
  have desc (t : ℝ) (ht : t ∈ I) : c.Descends (fun x => clip (b.hot x) • f t x) :=
    (h.deck.hot_per.descends.pair (hf.desc t ht)).post (fun p => clip p.1 • p.2)
  refine ⟨h.deck.fits.cx_push h.deck.interior (by simp) ?_ desc ?_,
    fun t ht => h.deck.fits.per_push ht (desc t ht)⟩
  · exact ((h.hot_cx.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).postcomp clip
      (by unfold clip; fun_prop)).smul hf.reg
  · intro t _ x _ hx
    dsimp only [clip]
    rw [image_eq_zero_of_notMem_tsupport hx,
      Real.smoothTransition.zero_of_nonpos (by norm_num), zero_smul]

lemma atLabel (hf : Oil d c I f) (ht : t ∈ I) (hx : c.LabelAt d.L t y x) :
    flame d b c f t y = clip (b.hot x) • f t x := by
  rw [flame_eq, Rigging.fire, h.deck.fire_eq ht hx,
    h.deck.fits.push_labelAt ht (hf.desc t ht) hx]

lemma clip_one (ht : t ∈ I) (hot : 0.02 ≤ d.fire b c t y) :
    (fun z => clip (d.fire b c t z)) =ᶠ[𝓝 y] 1 :=
  h.deck.fire_cut_one ht (by unfold Rigging.fire at hot; linarith only [hot])

lemma atHot (hf : Oil d c I f) (ht : t ∈ I) (hx : c.LabelAt d.L t y x)
    (hot : 0.02 ≤ d.fire b c t y) :
    flame d b c f t y = f t x := by
  have he : clip (d.fire b c t y) = 1 := (h.clip_one ht hot).eq_of_nhds
  rw [flame_eq, he, one_smul]
  exact h.deck.fits.push_labelAt ht (hf.desc t ht) hx

/-- Cheap physical derivatives for the uncut flame on-chart. -/
lemma jet_free (hf : Oil d c I f) (ht : t ∈ I) (hx : c.LabelAt d.L t y x) :
    JetBoundAt 1 1 1 (c.push d.L t (f t)) y (d.p.tierBudget 114000) := by
  refine (jet_unit (h.deck.fits.jet_push h.deck.chart ht (hf.desc t ht) hx le_rfl ?_ ?_
    (hf.jet t ht x hx.1)) ?_ ?_).weaken ?_
  all_goals payfund []

/-- Cheap derivatives in hot zone: cutoff has fallen away. -/
lemma jet_hot (hf : Oil d c I f) (ht : t ∈ I) (hot : 0.02 ≤ d.fire b c t y) :
    JetBoundAt 1 1 1 (flame d b c f t) y (d.p.tierBudget 114000) := by
  obtain ⟨x, hx⟩ := h.deck.fire_label ((by norm_num : (0 : ℝ) < 0.02).trans_le hot)
  refine (h.jet_free hf ht hx).congr ?_
  filter_upwards [h.clip_one ht hot] with z (hz : clip _ = 1)
  rw [flame_eq, hz, one_smul]

/-- Globally, pay also for differentiating the cutoff. -/
lemma jet (hf : Oil d c I f) (ht : t ∈ I) (y : R3) :
    JetBoundAt 1 1 1 (flame d b c f t) y (d.p.tierBudget 252000) := by
  by_cases hy : 0 < d.fire b c t y
  · obtain ⟨x, hx⟩ := h.deck.fire_label hy
    rw [show flame d b c f t = _ from funext (fun _ => flame_eq f)]
    refine ((jet_unit (h.deck.fire_cut_jet ht 1 ?_ ?_ y trivial) ?_ ?_).smul
      (h.jet_free hf ht hx)).weaken ?_
    all_goals payfund [h.cap t ht, h.deck.one, h.deck.depth t ht]
  refine (JetBoundAt.zero.weaken (by payfund [])).congr ?_
  have cold : (fun z => clip (d.fire b c t z)) =ᶠ[𝓝 y] 0 :=
    h.deck.fire_cut_zero ht (by unfold Rigging.fire at hy; linarith only [hy])
  filter_upwards [cold] with z (hz : clip _ = 0)
  rw [flame_eq, hz, zero_smul]

lemma axisOil : Oil d c I c.L where
  reg := h.deck.chart.cx_L.of_le (by simp)
  desc _ ht := h.deck.chart.descends_L ht
  jet _ ht _ hx := (h.deck.chart.jet_L ht hx 1).weaken (by payfund [])

lemma dualOil : Oil d c I (fun t x => (c.L t x).inverse) where
  reg := h.deck.chart.cx_inverse_L.of_le (by simp)
  desc _ ht := (h.deck.chart.descends_L ht).post _
  jet _ ht _ hx := h.deck.chart.jet_inverse_L ht hx 1

/-- Thread in labels becomes global: along trajectories, cutoff constant. -/
lemma thread (hf : Oil d c I f) (ht : t ∈ I) {P Q : 𝕋}
    (hd : ∀ z, c.LabelAt d.L t (d.globe t y) z → Thread I t P Q (fun u => f u z)) :
    Thread I t P Q (fun u => flame d b c f u (d.globe u y)) := by
  by_cases hy : ∃ z, c.LabelAt d.L t (d.globe t y) z
  · obtain ⟨z, hz⟩ := hy
    exact ((hd z hz).smul (clip (b.hot z))).congr ht
      (fun _ hu => h.atLabel hf hu (h.label ht hu hz))
  · exact Thread.zero.congr ht (fun _ hu => h.detour ht hu hy _)

lemma dt (ht : t ∈ I) (hx : x ∈ c.dom) :
    HasDerivWithinAt (fun u => c.F u x)
      (d.globe.velocity t (c.F t x)) I t := by
  have hd := d.globe.hasDerivAt t (d.globe.symm t (c.F t x))
  rw [Motion.apply_symm_apply] at hd
  exact hd.hasDerivWithinAt.congr (fun _ hu => h.deck.transport t _ ht hu _ hx)
    (h.deck.transport t _ ht ht _ hx)

lemma threadJac (ht : t ∈ I) (hx : c.LabelAt d.L t y x) :
    Thread I t (jacobian (d.H t) y) 0 (fun u => fderiv ℝ (c.F u) x) := by
  obtain ⟨xm, k, rfl⟩ := hx
  rw [← h.vel ht, jacobian_eq_fderiv, (h.coarse.per.velocity t).fderiv.perShift]
  rw [Thread, mul_zero, sub_zero]
  exact h.deck.chart.dt_fderiv h.interval
    ((cxOn_of_contDiff d.globe.smooth_velocity).of_le (by simp))
    (fun _ ht' _ hz => h.dt ht' hz) ht xm

/-- An extended label covector solves the impulse equation. -/
lemma drifts {m : Field R3} (u : R3 → R3)
    (reg : SpatialContDiffOn 1 m (I ×ˢ univ))
    (row : ∀ t ∈ I, ∀ {x y}, c.LabelAt d.L t y x →
      m t y = transp (fderiv ℝ (c.F t) x).inverse (u x))
    (off : ∀ t ∈ I, ∀ y, (¬ ∃ x, c.LabelAt d.L t y x) → m t y = 0) :
    Impulses 0 d.H 0 m I := by
  simp only [Impulses, TransportEquation, Pi.zero_apply,
    zero_smul, lieOne, add_zero, zero_sub, neg_add_rev,
    ← sub_eq_add_neg]
  refine material (g := fun t y => -transp (jacobian (d.H t) y) (m t y)) reg h.vel ?_
  intro t ht z
  by_cases l : ∃ x, c.LabelAt d.L t (d.globe t z) x
  · obtain ⟨x, hx⟩ := l
    have j := (h.threadJac ht hx).inverse (h.deck.fits.inv_fderiv ht hx.1)
    have f := ((transpCLM ℝ).hasFDerivAt.comp_hasDerivWithinAt _ j).clm_apply
      (hasDerivWithinAt_const _ _ (u x))
    refine (f.congr (fun s hs => row s hs (h.label ht hs hx)) (row t ht hx)).congr_deriv ?_
    rw [zero_mul, zero_sub, map_neg]
    simp [row t ht hx]
  · have e s (hs : s ∈ I) : m s (d.globe s z) = 0 :=
      off s hs _ (fun ⟨x, hx⟩ => l ⟨x, h.label hs ht hx⟩)
    rw [e _ ht, map_zero, neg_zero]
    exact (hasDerivWithinAt_const _ _ 0).congr e (e _ ht)

lemma threadAxis (ht : t ∈ I) (hx : c.LabelAt d.L t y x) :
    Thread I t (jacobian (d.H t) y) (diagonal (rate c.R t)) (fun u => c.L u x) :=
  (h.threadJac ht hx).mul (thread_ax h.deck.clock ht)

end Dry

/-- Allow a further time-dependent change of basis on the right. -/
structure Filtered (d : Rigging) (c : Chart) (I : Set ℝ) (ρ : ℝ → R3) (M : ℝ → 𝕋) : Prop where
  reg : ContinuousOn ρ I
  small : ∀ t ∈ I, ‖ρ t‖ ≤ d.p.bond 155000
  iso : ∀ t ∈ I, (M t).IsInvertible
  thread : ∀ t ∈ I, Thread I t (diagonal (rate c.R t)) (diagonal (ρ t)) M
  norm : ∀ t ∈ I, ‖M t‖ ≤ d.p.tierBudget 253000
  inverse : ∀ t ∈ I, ‖(M t).inverse‖ ≤ d.p.tierBudget 253000

/-- Winding frame and dual, optionally with right change M. -/
def mast (d : Rigging) (b : Flat) (c : Chart) (ρ : ℝ → R3) (M : ℝ → 𝕋) : Reed where
  B t y := flame d b c c.L t y * M t
  C t y := (M t).inverse * flame d b c (fun u x => (c.L u x).inverse) t y
  ρ := ρ

namespace Dry
variable (h : Dry d b c I)
include h

section
variable {ρ : ℝ → R3} {M : ℝ → 𝕋} (hp : Filtered d c I ρ M)
include hp

lemma good {s : Segment} (hs : s.I ⊆ I) :
    (mast d b c ρ M).Good d.p (arena d) s := by
  have rb := h.reg h.axisOil
  have rc := h.reg h.dualOil
  have di := fun t ht => (hp.thread t ht).inverse (hp.iso t ht)
  have cm : ContinuousOn M I := fun t ht =>
    HasDerivWithinAt.continuousWithinAt (hp.thread t ht)
  have ci : ContinuousOn (fun t => (M t).inverse) I := fun t ht =>
    HasDerivWithinAt.continuousWithinAt (di t ht)
  refine Reed.good_of_thread (h.vel.mono hs) ?_ ?_ (hp.reg.mono hs) ?_ ?_ ?_
    (fun _ ht => hp.small _ (hs ht))
  · refine CxPer.mono ⟨rb.toSpatialContDiffOn.mul (cxOn_param (cm.comp continuousOn_fst
      (fun _ hz => hz.1))), fun t ht => (rb.per _ ht).comp (· * M t)⟩ hs
  · refine CxPer.mono ⟨(cxOn_param (ci.comp continuousOn_fst (fun _ hz => hz.1))).mul
      rc.toSpatialContDiffOn, fun t ht => (rc.per _ ht).comp ((M t).inverse * ·)⟩ hs
  · intro t ht y
    constructor
    · exact HasDerivWithinAt.mono ((h.thread h.axisOil (hs ht)
        (fun _ hx => h.threadAxis (hs ht) hx)).mul (hp.thread t (hs ht))) hs
    · exact HasDerivWithinAt.mono ((di t (hs ht)).mul (h.thread h.dualOil (hs ht)
        fun _ hx => (h.threadAxis (hs ht) hx).inverse (h.deck.chart.inv_L (hs ht) hx.1))) hs
  · exact fun t ht y => ((h.jet h.axisOil (hs ht) y).mul (JetBoundAt.const (M t))).weaken
      (by payfund [hp.norm t (hs ht)])
  · exact fun t ht y => ((JetBoundAt.const (M t).inverse).mul (h.jet h.dualOil (hs ht) y)).weaken
      (by payfund [hp.inverse t (hs ht)])

lemma hot (ht : t ∈ I) (hot : 0.02 ≤ d.fire b c t y) :
    let w := mast d b c ρ M
    w.C t y * w.B t y = 1 ∧
    JetBoundAt 1 1 1 (w.B t) y (d.p.tierBudget 114000 * ‖M t‖) ∧
    JetBoundAt 1 1 1 (w.C t) y (‖(M t).inverse‖ * d.p.tierBudget 114000) ∧
    (∀ x, c.LabelAt d.L t y x → w.B t y = c.L t x * M t) := by
  dsimp only [mast]
  refine ⟨?_, (h.jet_hot h.axisOil ht hot).mul (JetBoundAt.const _),
    (JetBoundAt.const _).mul (h.jet_hot h.dualOil ht hot),
    fun x hx => by rw [h.atHot h.axisOil ht hx hot]⟩
  obtain ⟨x, hx⟩ := h.deck.fire_label ((by norm_num : (0 : ℝ) < 0.02).trans_le hot)
  have hi : (c.L t x).inverse * c.L t x = 1 :=
    (h.deck.chart.inv_L ht hx.1).inverse_comp_self
  rw [h.atHot h.axisOil ht hx hot, h.atHot h.dualOil ht hx hot, mul_assoc,
    ← mul_assoc _ (c.L t x), hi, one_mul]
  exact (hp.iso t ht).inverse_comp_self

end

omit h in
lemma inverse_one : (1 : 𝕋).inverse = 1 := ContinuousLinearMap.inverse_id

/-- Trivial right change. -/
lemma moving : Filtered d c I (rate c.R) (fun _ => 1) where
  reg := rate_cont h.deck.clock
  small _ ht := (rate_norm h.deck.clock ht).trans (by payfund [])
  iso _ _ := ⟨ContinuousLinearEquiv.refl ℝ R3, rfl⟩
  thread t ht := by
    rw [Thread, mul_one, one_mul, sub_self]
    exact hasDerivWithinAt_const ..
  norm _ _ := by rw [norm_one]; payfund []
  inverse _ _ := by rw [inverse_one, norm_one]; payfund []

/-- Right change undoing axes, giving Jacobian times a fixed basis S. -/
lemma fixed (S : 𝕋) (hi : S.inverse * S = 1) (hs : ‖S‖ ≤ d.p.tierBudget 252000)
    (hs' : ‖S.inverse‖ ≤ d.p.tierBudget 252000) :
    Filtered d c I 0 (fun t => (c.ax t).inverse * S) := by
  have hS : S.IsInvertible := by
    by_contra hn
    rw [ContinuousLinearMap.inverse, dite_eq_right hn, zero_mul] at hi
    exact zero_ne_one hi
  have iso t (ht : t ∈ I) : ((c.ax t).inverse * S).IsInvertible :=
    (h.deck.chart.inv_ax ht).inverse.comp hS
  refine ⟨continuousOn_const, ?_, iso, ?_, ?_, ?_⟩
  · intro t _
    rw [Pi.zero_apply, norm_zero]
    payfund []
  · intro t ht
    rw [Pi.zero_apply, map_zero]
    exact ((thread_ax h.deck.clock ht).inverse (h.deck.chart.inv_ax ht)).mul (Thread.const _)
  · intro t ht
    exact (norm_mul_le ..).trans
      (by payfund [hs, h.deck.chart.norm_inverse_ax ht, h.deck.clock.one t ht, h.cap t ht])
  · intro t ht
    have ha : c.ax t * (c.ax t).inverse = 1 :=
      (h.deck.chart.inv_ax ht).self_comp_inverse
    have hc : S.inverse * c.ax t * ((c.ax t).inverse * S) = 1 := by
      rw [mul_assoc, ← mul_assoc (c.ax t), ha, one_mul, hi]
    have hd : S.inverse * c.ax t = ((c.ax t).inverse * S).inverse :=
      left_inv_eq_right_inv hc (iso t ht).self_comp_inverse
    rw [← hd]
    exact (norm_mul_le ..).trans (by payfund [hs', h.deck.chart.norm_ax ht, h.cap t ht])

lemma torch {s : Segment} (hs : s.I ⊆ I) : Torch d b c s where
  mask := h.fire_mask hs
  grad t ht y := (h.deck.fire_grad (hs ht) y).trans
    (by payfund [h.deck.one, h.deck.clock.one t (hs ht)])
  norm t ht := by
    refine JetBoundOn.sup_le (fun y _ => (jet_unit (h.deck.fire_jet (hs ht) 1 y trivial)
      ?_ ?_).weaken ?_) univ_nonempty
    all_goals payfund [h.deck.one, h.deck.depth t (hs ht)]
  push _ ht := h.deck.fire_eq (hs ht)
  label _ _ := h.deck.fire_label
  moving := by
    refine ⟨_, h.good h.moving hs, rfl, ?_⟩
    intro t ht y hy
    obtain ⟨dual, jb, jc, _⟩ := h.hot h.moving (hs ht) hy
    rw [norm_one, mul_one] at jb
    rw [inverse_one, norm_one, one_mul] at jc
    have le : d.p.tierBudget 114000 ≤ d.p.tierBudget 117000 := by payfund []
    exact ⟨dual, jb.norm_le.trans le, jc.norm_le.trans le, fun i => (jet_pd jb i).trans le⟩
  raw S hi hb hc := by
    intro M
    have hm : Filtered d c I 0 M := h.fixed S hi hb hc
    refine ⟨_, h.good hm hs, rfl, ?_⟩
    intro t ht y hy
    obtain ⟨dual, jb, jc, val⟩ := h.hot hm (hs ht) hy
    refine ⟨dual, jb.norm_le.trans (by payfund []), jc.norm_le.trans (by payfund []), ?_,
      fun i => (norm_mul_le ..).trans (by payfund [jc.norm_le, jet_pd jb i])⟩
    intro x hx
    rw [val x hx, h.deck.chart.fderiv_eq (hs ht)]
    exact (mul_assoc _ _ _).symm

end Dry
end Wick

/-! ## Rigging -/

variable {d : Rigging}

lemma r_cap (h : d.OK) (t : ℝ) (ht : t ∈ Icc release d.f) :
    d.R t ≤ d.p.tierBudget 251000 := by
  rcases le_total t d.g with htg | hgt
  · exact (h.r_fast ⟨ht.1, htg⟩).2.trans (by payfund [h.pitch.1])
  · exact (h.r_slow ⟨hgt, ht.2⟩).2.trans (by payfund [])

lemma w_cap (h : d.OK) (t : ℝ) (ht : t ∈ Icc release d.f) :
    d.Rw t ≤ d.p.tierBudget 251000 := by
  rcases le_total t d.s with hts | hst
  · rw [h.timing.wing_R t hts]
    exact r_cap h t ht
  · rw [h.timing.wing_park t hst, ← h.timing.s_depth]
    exact r_cap h d.s ⟨h.rs, h.sf⟩

lemma spec_cap (h : d.OK) (t : ℝ) : d.W t ≤ d.p.tierBudget 251000 :=
  (h.timing.cap_storage t).trans <| h.timing.tune_storage.1.trans (by payfund [])

section
variable {b b' : Flat} {c c' : Chart} {I I' : Set ℝ} (h : d.Deck b c I) (h' : d.Deck b' c' I')
  {t s : ℝ} {y : R3}

include h h'

/-- Disjointness of charts at one time implies separation of masks at all times. -/
lemma dark (ht : t ∈ I) (ht' : t ∈ I') (hs : s ∈ I) (hs' : s ∈ I')
    (hne : ∀ x ∈ c.dom, ∀ z ∈ c'.dom, c.F s x ≠ c'.F s z)
    (hy : 0 < d.fire b c t y) : d.fire b' c' t y = 0 := by
  refine le_antisymm (le_of_not_gt fun hy' => ?_) (h'.fire_range t y).1
  obtain ⟨x, xm, k, hx⟩ := h.fire_label hy
  obtain ⟨z, zm, l, hz⟩ := h'.fire_label hy'
  have hz' : c'.LabelAt d.L t (c.F t x) z :=
    ⟨zm, l - k, by rw [perShift_sub, ← add_sub_assoc, ← hz, hx, add_sub_cancel_right]⟩
  have he := ((h'.fits.labelAt_of_mem ht' (h.fits.mem_box_F ht xm)).mp hz').2
  apply hne x xm z zm
  rw [h.transport t s ht hs x xm, h'.transport t s ht' hs' z zm, he]

lemma dark_gap (ht : t ∈ I) (ht' : t ∈ I') (hs : s ∈ I) (hs' : s ∈ I')
    {r : ℝ} (hg : Rigging.Gap c c' s r) (hr : 0 < r) :
    0 < d.fire b c t y → d.fire b' c' t y = 0 :=
  dark h h' ht ht' hs hs' fun x xm z zm =>
    dist_pos.mp (hr.trans_le (hg x xm z zm))

end

end VorticityPreparation.LayerGeneration.Phys.LP

namespace VorticityPreparation.LayerGeneration.Rigging.OK
open Set VortexLayer Phys Phys.LP
open scoped FastVector
variable {d : Rigging} (h : d.OK)
include h

lemma arena (s : Segment) : (LP.arena d).Good d.p s where
  lo := show 1 ≤ d.L by payfund [h.length_lower]
  hi := h.length
  reg := (h.cx_H _).cxRPer h.length_pos isCompact_Icc
  bound t _ := JetBoundOn.sup_le (fun y _ =>
    (jet_unit (h.jet_H 1 t y trivial) (by payfund []) (by payfund [])).weaken
      (by payfund [])) univ_nonempty

lemma torchT {s : Segment} : release ≤ s.a → s.b ≤ d.f → Torch d d.n.T d.T s :=
  fun ha hb => Wick.Dry.torch ⟨h.chartT, h.coarse, convex_Icc .., r_cap h⟩ (Icc_subset_Icc ha hb)

lemma torchU {s : Segment} : release ≤ s.a → s.b ≤ d.s → Torch d d.n.U d.U s :=
  fun ha hb => Wick.Dry.torch ⟨h.chartU, h.coarse, convex_Icc .., fun t ht =>
    r_cap h t ⟨ht.1, ht.2.trans h.sf⟩⟩ (Icc_subset_Icc ha hb)

lemma torchWing {s : Segment} : release ≤ s.a → s.b ≤ d.f → Torch d d.wingBase d.wing s :=
  fun ha hb => Wick.Dry.torch ⟨h.chartWing, h.coarse, convex_Icc .., w_cap h⟩ (Icc_subset_Icc ha hb)

lemma torchSpec {s : Segment} : start ≤ s.a → s.b ≤ d.f → Torch d d.specBase d.spec s :=
  fun ha hb => Wick.Dry.torch ⟨h.chartSpec, h.coarse, convex_Icc .., fun t _ => spec_cap h t⟩
    (Icc_subset_Icc ha hb)

lemma torchPilot {s : Segment} : release ≤ s.a → s.b ≤ d.f → Torch d d.pilotBase d.pilot s :=
  fun ha hb => Wick.Dry.torch ⟨h.chartPilot, h.coarse, convex_Icc ..,
    fun _ _ => show 1 ≤ _ by payfund []⟩ (Icc_subset_Icc ha hb)

/-- U contains T and wing (in temperature). -/
lemma fire_nest : ∀ t ∈ Icc release d.s, ∀ x,
    (0 < d.tfire t x ∨ 0 < d.wfire t x) → d.ufire t x = 1 := by
  intro t ht y
  have key (z : R3) (he : d.n.U.hot z = 1) (h' : ∃ k, y = d.U.F t z + perShift d.L k) :
      d.ufire t y = 1 :=
    (h.chartU.fire_eq ht ⟨h.chartU.hot z (he.symm ▸ zero_lt_one), h'⟩).trans he
  rintro (hy | hy)
  · obtain ⟨x, xm, hx⟩ := h.chartT.fire_label hy
    exact key _ (h.insertion.bind x xm) hx
  · obtain ⟨x, xm, hx⟩ := h.chartWing.fire_label hy
    exact key _ (h.insertion.wing x xm) hx

/-- T and wing disjoint. -/
lemma fire_split : ∀ t ∈ Icc release d.f, ∀ x, 0 < d.tfire t x → d.wfire t x = 0 := by
  intro t ht y
  refine dark h.chartT h.chartWing ht ht ⟨le_rfl, h.rf⟩ ⟨le_rfl, h.rf⟩ fun x xm z zm he => ?_
  have xx := h.chartU.hot (d.bind x) (by rw [h.insertion.bind x xm]; exact zero_lt_one)
  have zz := h.chartU.hot z (by rw [h.insertion.wing z zm]; exact zero_lt_one)
  have hr : d.wing.Rel (d.bind x) z := (h.chartU.chart.rel_iff ⟨le_rfl, h.rs⟩ xx zz).mpr he
  exact h.safe.wing x xm ((hr.mem_iff h.chartWing.chart.dom_periodic).mpr zm)

/-- U, spectator, pilot pairwise disjoint on U times. -/
lemma fire_gap : ∀ t ∈ Icc release d.s, ∀ x,
    (0 < d.ufire t x → d.sfire t x = 0 ∧ d.pfire t x = 0) ∧
    (0 < d.sfire t x → d.pfire t x = 0) := by
  intro t ht y
  have le : start ≤ release := by norm_num [start, release]
  have ht' : t ∈ Icc release d.f := ⟨ht.1, ht.2.trans h.sf⟩
  have ht'' : t ∈ Icc start d.f := ⟨le.trans ht.1, ht'.2⟩
  have gs := h.safe.spectator release ⟨le_rfl, h.rg⟩
  obtain ⟨gp, gsp⟩ := h.safe.pilot release ⟨le_rfl, h.rg⟩
  refine ⟨fun hy => ⟨?_, ?_⟩, ?_⟩
  · exact dark_gap h.chartU h.chartSpec ht ht'' ⟨le_rfl, h.rs⟩ ⟨le, h.rf⟩ gs
      (by payfund [h.q.1]) hy
  · exact dark_gap h.chartU h.chartPilot ht ht' ⟨le_rfl, h.rs⟩ ⟨le_rfl, h.rf⟩ gp
      (by payfund []) hy
  · exact dark_gap h.chartSpec h.chartPilot ht'' ht' ⟨le, h.rf⟩ ⟨le_rfl, h.rf⟩ gsp
      (by payfund [])

end VorticityPreparation.LayerGeneration.Rigging.OK

end

end OAI.MathematicalPhysics.NavierStokes
