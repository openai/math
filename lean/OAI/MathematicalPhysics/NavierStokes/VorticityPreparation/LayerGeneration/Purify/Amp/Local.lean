module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PacketAmplitudeRecordsAndPrices
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.FrozenKernel
import OAI.Analysis.VectorCalculus.Complex
import OAI.Analysis.Calculus.JetBounds.VectorCalculus


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.Amp

variable {p : TierBudgets}

section
variable {x y z : R3} {n : ℕ} {C e : ℝ} {A : Set R3} {f f' g : Packet}

/-! ## Shear actions -/

section
variable (s : Setting p) [OK s] (l : Shear) (b : Bool)

lemma plates : Plates s p.hard := OK.plates

lemma mat_jet :
    JetBoundOn 1 2 (l.pitch p / p.hard) (l.mat s b) univ (p.hard * l.surge s) :=
  fun y _ => (plates s).mat l b 1 y

@[local trop_rule]
lemma mat_le (y : R3) :
    ‖ofRealMat ℂ (l.mat s b y)‖ ≤ p.hard * l.surge s := by
  rw [norm_ofRealMat]
  exact (mat_jet s l b y (mem_univ y)).norm_le

lemma back_D : fderiv ℝ (l.back s) = transpCLM ℝ ∘ l.mat s false := by
  funext w
  rw [((plates s).bwd l w).fderiv]
  exact (transp_transp _).symm

lemma back : ContDiff ℝ 1 (l.back s) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun w => ((plates s).bwd l w).differentiableAt, ?_⟩
  rw [back_D]
  exact (transpCLM ℝ).continuous.comp (mat_jet s l false).contDiff.continuous

lemma back_bound (y) : ‖fderiv ℝ (l.back s) y‖ ≤ p.hard * l.surge s := by
  rw [back_D, Function.comp_apply, transpCLM_apply, norm_transp]
  exact (mat_jet s l false y (mem_univ y)).norm_le

lemma cont_relabel (hf : Continuous f) : Continuous (s.relabel l b f) :=
  ((ofRealMatCLM ℂ).continuous.comp (mat_jet s l b).contDiff.continuous).clm_apply
    (hf.comp (back s l).continuous)

variable {l} (hl : l ≠ .slide)
include hl

lemma surge_le : l.surge s ≤ p.κ := by
  cases l <;> simp only [Shear.surge]
  case slide => contradiction
  all_goals payfund []

lemma back_mem (hy : y ∈ box p x n) :
    l.back s y ∈ box p x (n + 1) := by
  refine box_next hy ?_ ?_
  · simpa [Shear.back] using (plates s).short hl y
  have preserve : |l.back s y l.coord - y l.coord| ≤ 1 := by simp
  cases l
  case amplify odd =>
    refine (PiLp.dist_apply_le _ y 1).trans ?_
    rw [Shear.back, dist_eq_norm_sub, sub_sub_cancel_left, norm_neg]
    payfund [(plates s).tiny odd y]
  all_goals exact preserve

lemma Shape.relabel (h : Shape (box p x (n + 1)) f C) :
    Shape (box p x n) (s.relabel l b f) (p.tierBudget 227000 * C) where
  cont := cont_relabel _ _ _ h.cont
  small y hy := by
    unfold Setting.relabel
    payfund [h.small _ (back_mem s hl hy), surge_le s hl]
  lip y hy z hz := by
    have hb := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (back s l).differentiable one_ne_zero w)
      (fun w _ => back_bound s l w) (mem_univ z) (mem_univ y)
    have hp := ((plates s).pitch l).1
    have hm := (mat_jet s l b).norm_sub_le (by payfund [hp]) le_rfl convex_univ
      (mem_univ y) (mem_univ z)
    unfold Setting.relabel
    apply err_via (ofRealMat ℂ (l.mat s b y) (f (l.back s z)))
    rw [← map_sub, ← sub_apply, ← ofRealMat_sub]
    payfund [h.small _ (back_mem s hl hz), h.lip _ (back_mem s hl hy) _ (back_mem s hl hz),
      hb, hp, hm, surge_le s hl, norm_ofRealMat (𝕜 := ℂ) (l.mat s b y - l.mat s b z)]

variable {s b}

lemma Match.relabel (h : Match p A x (n + 1) f g C e)
    (hr : ∀ y ∈ A, f' y = s.relabel l b f y) :
    Match p A x n f' (s.relabel l b g) (p.tierBudget 227000 * C) (p.hard * l.surge s * e) := by
  have hs := (box_mono (Nat.le_succ _)).trans h.room
  refine ⟨hs, h.shape.relabel s b hl, ?_⟩
  intro y hy
  rw [hr _ (hs hy)]
  unfold Setting.relabel
  rw [← map_sub]
  payfund [h.close _ (back_mem s hl hy)]

/-- Through a whole shear on the actual packet: regularity cost goes up,
but the inherited closeness error only loses a mild factor times the surge. -/
lemma Match.shear (h : Match p A x (n + 3) f g C e)
    (hr : RawShear s A l b f f') (hC : C ≤ p.D ^ (-0.01 : ℝ)) :
    Match p A x n f' (s.relabel l b g) (p.tierBudget 227000 * C)
      (p.hard ^ 10 * l.surge s * (e + p.D ^ 5)) := by
  obtain ⟨_, _, hi, hm, ho⟩ := hr
  have h₂ := (h.keep hi (by payfund [hC])).relabel hl hm
  refine (h₂.keep ho (by payfund [hC])).relax le_rfl ?_
  payfund [(plates s).surge l, h.nonneg]

end

/-! ## y heat -/

open Brush _root_.MeasureTheory

lemma drift_mem (hy : y ∈ box p x n) {w : R3} (hw : w ∈ tsupport p.snow) :
    y + p.mistY w ∈ box p x (n + 1) :=
  box_step hy (by simpa using (p.mistY_small hw).le.trans (show p.mist ≤ 1 by payfund []))

lemma cont_heat (hf : Continuous f) : Continuous (p.heatY f) :=
  continuousOn_univ.mp <| p.snow_wash.continuousOn_integral
    (φ := fun y w => f (y + p.mistY w)) <|
      (hf.comp (continuous_fst.add (p.mistY.continuous.comp continuous_snd))).continuousOn

lemma Shape.heat (h : Shape (box p x (n + 1)) f C) : Shape (box p x n) (p.heatY f) C where
  cont := cont_heat h.cont
  small y hy := by
    apply le_trans _ (one_mul C).le
    exact p.snow_wash.norm_integral h.nonneg fun _ hw => h.small _ (drift_mem hy hw)
  lip y hy z hz := by
    have hs := p.snow_wash
    have hi (y : R3) := hs.integrable_smul
      (h.cont.comp (continuous_const (y := y) |>.add p.mistY.continuous)).continuousOn
    change ‖(∫ w, p.snow w • f (y + p.mistY w)) - (∫ w, p.snow w • f (z + p.mistY w))‖ ≤ _
    simp only [Function.comp_apply, Pi.add_apply] at hi
    rw [← integral_sub (hi y) (hi z)]
    simp_rw [← smul_sub]
    apply le_trans _ (one_mul _).le
    refine hs.norm_integral (mul_nonneg h.nonneg (norm_nonneg _)) (fun w hw => ?_)
    simpa only [add_sub_add_right_eq_sub] using h.lip _ (drift_mem hy hw) _ (drift_mem hz hw)

lemma Match.heat (h : Match p A x (n + 1) f g C e)
    (ht : Transmits p A p.heatY f f') (hC : C ≤ p.D ^ (-0.02 : ℝ)) :
    Match p A x n f' (p.heatY g) C (p.hard * e + p.D ^ 5) :=
  h.transmit ht hC h.shape.heat

/-! ## Full scrub -/

lemma wash (p : TierBudgets) : Wash p.washK 1 1 :=
  p.scrub_wash.mono (by payfund []) le_rfl

lemma scrub_norm (hf : ∀ y ∈ closedBall x 1, ‖f y‖ ≤ C) :
    ‖p.scrub f x‖ ≤ C := by
  have hC := (norm_nonneg _).trans (hf x (mem_closedBall_self zero_le_one))
  exact ((wash p).norm_act hC (fun y hy => hf y (ball_subset_closedBall hy))).trans (one_mul C).le

lemma scrub_sub (hf : Continuous f) (hg : Continuous g) :
    p.scrub (f - g) = p.scrub f - p.scrub g :=
  funext fun _ => (wash p).act_sub hf.continuousOn hg.continuousOn

lemma scrub_diff (hf : Continuous f) (hg : Continuous g)
    (h : Close (closedBall x 1) f g C) :
    ‖p.scrub f x - p.scrub g x‖ ≤ C := by
  rw [← Pi.sub_apply, ← scrub_sub hf hg]
  exact scrub_norm h

lemma scrub_smooth (hf : Continuous f) : ContDiff ℝ ∞ (p.scrub f) :=
  contDiff_iff_contDiffAt.mpr fun _ => (wash p).contDiffAt_act hf.continuousOn

/-- Ideal output of the scrub (impulse or vorticity). -/
def lead (p : TierBudgets) (v : Bool) (f : Packet) : Packet :=
  (if v then curl else id) (p.scrub f)

lemma shape_lead (v : Bool) (hf : Continuous f)
    (hs : ∀ y ∈ box p x (n + 1), ‖f y‖ ≤ p.D ^ (-0.002 : ℝ)) :
    Shape (box p x n) (lead p v f) (p.D ^ (-0.003 : ℝ)) := by
  have hp : 0 < (p.tierBudget 196000)⁻¹ := by payfund []
  have hj : JetBoundOn 1 2 (p.tierBudget 196000)⁻¹ (lead p v f)
      (box p x n) (p.D ^ (-0.0025 : ℝ)) := by
    intro y hy
    have hb := (ball_subset_ball (by payfund [] : p.mist ≤ 1)).trans
      (ball_subset_closedBall.trans (box_step hy))
    have hg k := p.scrub_fine.smooths k hf.continuousOn (fun z hz => hs z (hb hz))
    cases v
    · exact (hg 1).weaken (by payfund [])
    · apply ((hg 2).curl hp).weaken
      norm_num [pdCost]
      payfund []
  have hc : ContDiff ℝ ∞ (lead p v f) := by
    cases v
    · exact scrub_smooth hf
    · exact contDiff_diffOp (hf := (scrub_smooth (p := p) hf)) curl_op (by decide)
  refine ⟨hc.continuous, fun y hy => (hj y hy).norm_le.trans (by payfund []), ?_⟩
  intro y hy z hz
  exact (hj.norm_sub_le hp le_rfl box_convex hy hz).trans (by payfund [])

lemma scrub_pd (i : Fin 3) (hf : Continuous f)
    (h : ∀ y ∈ closedBall x 1, ‖f y‖ ≤ C) :
    ‖partialDeriv i (p.scrub f) x‖ ≤ p.tierBudget 158000 * p.scrubRate i * C := by
  have hC := (norm_nonneg _).trans (h x (mem_closedBall_self zero_le_one))
  change ‖partialDeriv i (act _ f) x‖ ≤ _
  rw [(wash p).pd_act_left i hf.continuousOn, norm_neg]
  exact ((p.scrub_fine.wash_pd i).mono (r' := 1) (by payfund []) le_rfl).norm_act hC
    (fun y hy => h y (ball_subset_closedBall hy))

lemma scrub_comm (i : Fin 3) (hf : ContDiff ℝ 1 f) :
    partialDeriv i (p.scrub f) = p.scrub (partialDeriv i f) :=
  funext fun _ => (wash p).pd_act i hf.contDiffOn

end

section

/-! ## Taking one extra derivative

The incoming packet error in the cases of interest has the form
`f = P_k m - M`. By reproduction it differs negligibly
from `P_k (m-M)`, so the latter's x derivative can be estimated
in terms of the amplitude of the error, via local Bernstein (LP rebound).
After scrubbing, derivative cost on the reproduction discrepancy, and
the y,z derivative costs, are acceptable as well.
-/

variable {n : ℕ} {x y : R3} {A : Set R3} {z z' : Pair} {f M N : Packet}

namespace Note

def rate (w : Note p) := p.κ ^ (1.05 : ℝ) + w.K

/-- Approximation by a narrow projection on an input with a local crude bound. -/
def NarrowErr (w : Note p) (A : Set R3) (f : Packet) : Prop :=
  ∃ F : Packet, ContDiff ℝ 1 F ∧ (∀ x ∈ A, ‖F x‖ ≤ p.V) ∧
    ∀ x, ‖p.px w.k F x - f x‖ ≤ p.D ^ 4

end Note

attribute [scoped trop_rule] Note.rate.eq_1

variable [LPGood p] {w : Note p}

lemma narrow_err (hz : Entrance p A z) (hg : Regular p M) (hm : Narrow p w.k M) :
    w.NarrowErr A (proj p w.k 1 z.m - M) := by
  have hc : ContDiff ℝ 1 (ofRealVec ℂ ∘ z.m) := (ofRealVec ℂ).contDiff.comp hz.smooth
  refine ⟨_, hc.sub hg.smooth, ?_, ?_⟩
  · intro x hx
    dsimp
    payfund [norm_ofRealVec (𝕜 := ℂ) (z.m x), hz.crude _ hx, hg.bound x]
  intro x
  rw [Pi.sub_apply, proj_one]
  have he : p.px w.k (fun y => (ofRealVec ℂ ∘ z.m) y - M y) x =
      p.px w.k (ofRealVec ℂ ∘ z.m) x - p.px w.k M x :=
    p.band_sub 0 w.k hc.continuous hg.smooth.continuous _
  rw [he, sub_sub_sub_cancel_left, norm_sub_rev]
  exact hm x

namespace Note

lemma pd_px {F : Packet} (hc : ContDiff ℝ 1 F) {d : ℝ}
    (hb : ∀ z ∈ closedBall y 1, ‖F z‖ ≤ p.V)
    (hd : ∀ z ∈ closedBall y 1, ‖p.px w.k F z‖ ≤ d)
    (hd₀ : p.D ^ 4 ≤ d) :
    ‖partialDeriv 0 (p.px w.k F) y‖ ≤ p.hard ^ 4 * w.rate * d := by
  have ht (t : ℝ) (h : |t| ≤ 1) : y + t • unitVec 0 ∈ closedBall y 1 := by
    simpa [norm_smul] using h
  have h := LPGood.rebound hc w.k (d := d)
    (show ‖(0 : C3)‖ ≤ p.V by rw [norm_zero]; payfund [])
    (fun t h => hb _ (ht t h)) (fun t h => by rw [smul_zero, sub_zero]; exact hd _ (ht t h))
  apply norm_via ((Complex.I * w.k) • p.px w.k F y)
  payfund [h, hd₀, hd y (mem_closedBall_self zero_le_one),
    Complex.norm_I, Complex.norm_real w.k]

lemma NarrowErr.scrub_deriv (hnar : w.NarrowErr A f) (hf : Continuous f)
    (hb : ∀ y ∈ box p x (n + 2), ‖f y‖ ≤ 2 * w.tol x / w.K)
    (ha : box p x (n + 2) ⊆ A) (i : Fin 3) (hy : y ∈ box p x n) :
    ‖partialDeriv i (p.scrub f) y‖ ≤ p.hard ^ 10 * w.rate * w.tol x / w.K := by
  by_cases hi : i ≠ 0
  · refine (scrub_pd i hf (fun z hz =>
      hb _ (box_mono (Nat.le_succ _) (box_step hy hz)))).trans ?_
    rw [TierBudgets.scrubRate, ite_eq_right hi]
    payfund []
  rw [not_ne_iff.mp hi]
  obtain ⟨F, hF, hFa, he⟩ := hnar
  let g := p.px w.k F
  have hg : ContDiff ℝ 1 g := p.contDiff_band _ _ (by decide) hF
  have hg' (z) (hz : z ∈ box p x (n + 2)) : ‖g z‖ ≤ 4 * w.tol x / w.K :=
    norm_chain (he z) (hb _ hz) (by payfund [])
  have main : ‖partialDeriv 0 (p.scrub g) y‖ ≤ p.hard ^ 4 * w.rate * (4 * w.tol x / w.K) := by
    rw [scrub_comm 0 hg]
    refine scrub_norm fun z hz => pd_px hF ?_ ?_ (by payfund [])
    · exact fun z' hz' => hFa z' (ha (box_step (box_step hy hz) hz'))
    · exact fun z' hz' => hg' z' (box_step (box_step hy hz) hz')
  have error : ‖partialDeriv 0 (p.scrub g) y - partialDeriv 0 (p.scrub f) y‖ ≤ p.D ^ 3 := by
    rw [← partialDeriv_sub_pi _ ((scrub_smooth hg.continuous).differentiable (by decide) _)
      ((scrub_smooth hf).differentiable (by decide) _), ← scrub_sub hg.continuous hf]
    refine (scrub_pd 0 (hg.continuous.sub hf) (fun z _ => he z)).trans ?_
    rw [TierBudgets.scrubRate, ite_eq_left rfl]
    payfund []
  rw [norm_sub_rev] at error
  exact norm_chain error main (by payfund [])

/-! ## First scrub and switches -/

variable {v : Bool} {g : Packet}

omit [LPGood p] in
lemma Tracks.first (ht : w.Tracks A f M) (hx : Room p A x)
    (hr : RawScrub p A v f g) :
    Match p A x 40 g (lead p v f) (p.D ^ (-0.003 : ℝ)) (p.D ^ 5) where
  room := hx.box_all (by decide)
  shape := shape_lead v hr.cont (fun _ hy => ht.bound (hx.box_all (by decide) hy))
  close y hy := hr.output _ (hx.box_all (by decide) hy) (fun _ hz =>
    (ht.bound (hx.box_all (by decide) (box_step hy hz))).trans (by payfund []))

lemma Tracks.lead_close (ht : w.Tracks A f M) (hx : Room p A x) (hf : Continuous f)
    (hv : v = true → w.High ∧ w.NarrowErr A (f - M)) :
    Close (box p x 40) (lead p v f) (lead p v M) (p.hard ^ 16 * w.tol x) := by
  have hM := ht.reg.smooth.continuous
  intro y hy
  cases v
  · refine (scrub_diff hf hM (fun z hz => ht.near hx (by decide) _ (box_step hy hz))).trans ?_
    payfund []
  obtain ⟨⟨_, hk⟩, hn⟩ := hv rfl
  change ‖curl (p.scrub f) y - curl (p.scrub M) y‖ ≤ _
  rw [← curl_op.sub_pi ((scrub_smooth hf).differentiable (by decide) _)
    ((scrub_smooth hM).differentiable (by decide) _), ← scrub_sub hf hM]
  apply (curl_op.norm_le ..).trans
  rw [Fin.sum_univ_three]
  have hd i := hn.scrub_deriv (hf.sub hM) (ht.near hx (by decide))
    (hx.box_all (by decide)) i hy
  payfund [hk, hd 0, hd 1, hd 2]

lemma Tracks.first_nominal (ht : w.Tracks A f M) (hx : Room p A x)
    (hr : RawScrub p A v f g) (hv : v = true → w.High ∧ w.NarrowErr A (f - M)) :
    Match p A x 40 g (lead p v M) (p.D ^ (-0.003 : ℝ)) (p.hard ^ 17 * w.tol x) := by
  have h := ht.first hx hr
  refine ⟨h.room, shape_lead v ht.reg.smooth.continuous (fun y _ =>
    (ht.reg.bound y).trans (by payfund [])), ?_⟩
  intro y hy
  exact err_chain (h.close y hy) (ht.lead_close hx hr.cont hv y hy) (by payfund [])

variable {s : Setting p} [OK s] {odd : Bool}

/-- Nominal field at communication entrance. In the vorticity case
this is `recv`; in the impulse case another y heat gives `zeroLead`. -/
def upTo (s : Setting p) (odd v : Bool) (M : Packet) : Packet :=
  s.relabel (.tilt odd) v (p.heatY (s.relabel .mask v (lead p v M)))

lemma Tracks.prepare (ht : w.Tracks A f M) (hx : Room p A x)
    (hr : RawStart s A odd v f g) (hv : v = true → w.High ∧ w.NarrowErr A (f - M)) :
    Match p A x 33 g (upTo s odd v M) (p.D ^ (-0.004 : ℝ)) (p.hard ^ 60 * w.tol x) := by
  obtain ⟨_, _, _, hi, hm, hy, he⟩ := hr
  have h₁ := (ht.first_nominal hx hi hv).shear (by decide) hm (by payfund [])
  have h₂ := h₁.heat hy (by payfund [])
  refine (h₂.shear (by simp) he (by payfund [])).relax (by payfund []) ?_
  simp only [Shear.surge]
  payfund []

/-! ## The constant carrier through a sort -/

theorem Tracks.sort_zero (h : w.Tracks A (proj p w.k 1 z.m) M)
    (hk : w.k = 0) (story : StorySort s odd w.k M N)
    (raw : RawSort s A odd w.k z z') (hx : Near p A x) :
    TracksAt p (2 * w.k) (signal s (2 * w.k) 0) (w.i + 1) z' N x := by
  obtain ⟨_, _, hi, ht, hy⟩ := raw.zero hk
  have hp := h.prepare hx.room hi (by simp)
  have hh := ((hp.keep ht (by payfund [])).heat hy (by payfund [])).center
  change ‖_ - zeroLead s odd M x‖ ≤ _ at hh
  unfold TracksAt
  rw [show 2 * w.k = w.k by rw [hk, mul_zero], signal, ite_eq_left hk, tol_next,
    show max 1 |w.k| = 1 by simp [hk], div_one]
  exact err_chain hh (story.zero hk x) (by payfund [])

end Note

end

/-! ## Cancellation at low carrier

Integration by parts in the shear longitude. Put B=back, Δ=x-B(x),
i the longitude axis. Then ∂ᵢΔ=orbit slope, so the large term in

`(DB)^T g(B) = g(B) − (eᵢ ⊗ ∂ᵢΔ) g(B)`

has a cheap primitive `fixup` modulo an error depending on a derivative
of g(B). Here we use `shift` = -Δ.
-/

variable {x y : R3} {f g : Packet}

namespace Cancel

variable (s : Setting p) [OK s]

section
variable (l : Shear)

def shift (y : R3) := ofRealVec ℂ (l.back s y - y)

lemma shift_smooth : ContDiff ℝ 1 (shift s l) :=
  (ofRealVec ℂ).contDiff.comp ((back s l).sub contDiff_id)

lemma shift_pd :
    partialDeriv l.coord (shift s l) y = -ofRealVec ℂ (l.slope s y) := by
  unfold shift
  rw [partialDeriv_ofRealVec,
    partialDeriv_sub (g := fun y => y) _
      ((back s l).differentiable one_ne_zero y) differentiableAt_id,
    partialDeriv_id, partialDeriv_eq_of_hasFDerivAt ((plates s).bwd l y), Shear.jac_apply]
  simp

def fixup (g : Packet) : Packet :=
  fun y => dot (shift s l y) ((g ∘ l.back s) y) • unitVec l.coord

lemma fixup_smooth (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (fixup s l g) :=
  (contDiff_dot (shift_smooth s l) (hg.comp (back s l))).smul contDiff_const

lemma cancel (hg : ContDiff ℝ 1 g) :
    s.relabel l false g y - partialDeriv l.coord (fixup s l g) y =
      g (l.back s y) -
        dot (shift s l y) (partialDeriv l.coord (g ∘ l.back s) y) • unitVec l.coord := by
  have h := (shift_smooth s l).differentiable one_ne_zero y
  have hb := (hg.comp (back s l)).differentiable one_ne_zero y
  unfold fixup
  rw [Setting.relabel, mat_impulse, sub_apply, outer_apply,
    partialDeriv_smul _ (differentiableAt_dot h hb) (differentiableAt_const _), partialDeriv_const,
    smul_zero, add_zero, partialDeriv_dot _ h hb, shift_pd, dot_neg_left]
  rw [add_smul, neg_smul, ← sub_sub, Function.comp_apply, sub_neg_eq_add, sub_add_cancel]
  rfl

end

variable (odd : Bool)

attribute [local trop_rule] norm_dot_le norm_unitVec norm_partialDeriv_le

/-- Cost through amplifier shear and its final scrub
on any field with low derivative rate after the initial scrub. -/
lemma low {C : ℝ} (hg : ContDiff ℝ 1 g)
    (hb : ∀ z ∈ box p x 2, ‖g z‖ ≤ C)
    (hd : ∀ z ∈ box p x 2, ∀ i, ‖partialDeriv i g z‖ ≤ p.κ ^ (1.1 : ℝ) * C) :
    ‖p.scrub (s.relabel (.amplify odd) false g) x‖ ≤ 4 * C := by
  let l := Shear.amplify odd
  have hb' (y) (hy : y ∈ closedBall x 1) : l.back s y ∈ box p x 2 :=
    back_mem s (by simp [l]) (box_step box_self hy)
  have hs (y) : ‖shift s l y‖ ≤ p.κ ^ (-1.5 : ℝ) := by
    rw [shift, norm_ofRealVec, Shear.back, sub_sub_cancel_left, norm_neg]
    exact (plates s).tiny odd y
  -- The primitive is small, as is the leftover.
  have hf := fixup_smooth s l hg
  have hfix (y) (hy : y ∈ closedBall x 1) : ‖fixup s l g y‖ ≤ p.κ ^ (-1.5 : ℝ) * C := by
    unfold fixup
    rw [Function.comp_apply]
    payfund [hs y, hb _ (hb' y hy)]
  have h : Close (closedBall x 1) (s.relabel l false g)
      (partialDeriv l.coord (fixup s l g)) (2 * C) := by
    intro y hy
    have hD : ‖fderiv ℝ g (l.back s y)‖ ≤ _ := norm_clm_le (hd _ (hb' y hy))
    norm_num only [Nat.cast_ofNat] at hD
    rw [cancel s l hg, Function.comp_def,
      partialDeriv_comp _ (hg.differentiable one_ne_zero _) ((back s l).differentiable one_ne_zero y)]
    payfund [hs y, hb _ (hb' y hy), hD, back_bound s l y, show l.surge s = s.A from rfl]
  -- Put the derivative onto the final scrub.
  have small := scrub_pd (p := p) l.coord hf.continuous hfix
  rw [scrub_comm _ hf, TierBudgets.scrubRate, ite_eq_right l.coord_ne] at small
  exact norm_chain (scrub_diff (cont_relabel s l false hg.continuous)
    (continuous_partialDeriv_of_contDiff hf _) h)
    small (by payfund [hb _ box_self])

end Cancel

/-! ## Amplifier gain -/

namespace Note

variable {w : Note p} {A : Set R3} {M N : Packet} {z z' : Pair}

variable (s : Setting p) [OK s] (odd : Bool)

lemma module_sub (hf : Continuous f) (hg : Continuous g) :
    moduleLead s odd (f - g) = moduleLead s odd f - moduleLead s odd g := by
  let l := Shear.amplify odd
  have hs : s.relabel l false (p.scrub f - p.scrub g) =
      s.relabel l false (p.scrub f) - s.relabel l false (p.scrub g) :=
    funext fun _ => map_sub (ofRealMat ℂ _) _ _
  unfold moduleLead
  rw [scrub_sub hf hg, hs]
  exact scrub_sub (cont_relabel s l false (scrub_smooth hf).continuous)
    (cont_relabel s l false (scrub_smooth hg).continuous)

def normFactor (w : Note p) (s : Setting p) : ℝ :=
  if w.k = 0 then 1 else s.A⁻¹

/-- The sandwich gain on inherited deviations, including signal adjustment. -/
lemma Tracks.modDiff [LPGood p] (h : w.Tracks A f M) (hx : Room p A x) (hf : Continuous f)
    (he : w.k = 0 → w.NarrowErr A (f - M)) :
    ‖w.normFactor s • moduleLead s odd f x - w.normFactor s • moduleLead s odd M x‖ ≤
      p.hard ^ 4 * w.tol x / w.K := by
  rw [← smul_sub, ← Pi.sub_apply, ← module_sub s odd hf h.reg.smooth.continuous]
  let C := 2 * w.tol x / w.K
  have hb (y) (hy : y ∈ box p x 2) : ‖p.scrub (f - M) y‖ ≤ C :=
    scrub_norm (fun z hz => h.near hx (by decide) _ (box_step hy hz))
  unfold normFactor
  split
  · rename_i hk  -- zero carrier: pay by cancellation
    have hc : Continuous (f - M) := hf.sub h.reg.smooth.continuous
    have hm : ‖moduleLead s odd (f - M) x‖ ≤ 4 * C := by
      refine Cancel.low s odd ((scrub_smooth hc).of_le (by decide)) hb ?_
      intro y hy i
      refine ((he hk).scrub_deriv hc (h.near hx (by decide)) (hx.box_all (by decide)) i hy).trans ?_
      payfund [show w.K = 1 by simp [K, hk]]
    payfund [hm]
  -- high: pay by rescaling
  have hm : ‖moduleLead s odd (f - M) x‖ ≤ p.hard * s.A * C := by
    let l := Shear.amplify odd
    apply scrub_norm
    intro y hy
    have hz : l.back s y ∈ box p x 2 :=
      back_mem s (by simp [l]) (box_step box_self hy)
    unfold Setting.relabel
    payfund [hb _ hz, mat_le s l false y, show l.surge s = s.A from rfl]
  payfund [hm]

/-! ## Raw amplifier, and closing the invariant -/

variable {s odd}

lemma finish {g' : Packet}
    (hm : Match p A x 37 f g (p.D ^ (-0.004 : ℝ)) (p.D ^ (4.5 : ℝ)))
    (hr : RawScrub p A false f g') :
    ‖g' x - p.scrub g x‖ ≤ p.D ^ 4 := by
  have hc : closedBall x 1 ⊆ box p x 37 := box_step box_self
  have h₁ : ‖g' x - p.scrub f x‖ ≤ p.D ^ 5 :=
    hr.output _ (hm.room box_self) fun y hy =>
      norm_chain (hm.close _ (hc hy)) (hm.shape.small _ (hc hy)) (by payfund [])
  exact err_chain h₁ (scrub_diff hr.cont hm.shape.cont (fun _ hy => hm.close _ (hc hy)))
    (by payfund [])

lemma Tracks.amp_raw {a : ℝ} (h : w.Tracks A (proj p w.k a z.m) M)
    (hr : RawAmp s A odd w.k a z z') (hx : Room p A x) :
    ‖proj p w.k a z'.m x - moduleLead s odd (proj p w.k a z.m) x‖ ≤ p.D ^ 4 := by
  obtain ⟨_, _, hi, hm, he⟩ := hr.runs
  have hm' := (h.first hx hi).shear (by simp) hm (by payfund [])
  refine finish (hm'.relax (by payfund []) ?_) he
  rw [Shear.surge]
  payfund []

omit [OK s] in
lemma proj_normFactor (f : R3 → R3) (j : ℕ) :
    proj p w.k (signal s w.k (j + 1)) f x =
      w.normFactor s • proj p w.k (signal s w.k j) f x := by
  unfold proj signal normFactor
  split
  · exact (one_smul ℝ _).symm
  · rw [Setting.level, Setting.level, pow_succ, ← mul_assoc, mul_inv_rev,
      mul_smul, Pi.smul_apply]

theorem Tracks.amp [LPGood p] {j : ℕ}
    (h : w.Tracks A (proj p w.k (signal s w.k j) z.m) M)
    (story : StoryAmp s odd w.k M N)
    (raw : RawAmp s A odd w.k (signal s w.k j) z z') (hx : Near p A x) :
    TracksAt p w.k (signal s w.k (j + 1)) (w.i + 1) z' N x := by
  let f := proj p w.k (signal s w.k j) z.m
  let g := proj p w.k (signal s w.k j) z'.m
  have hf : Continuous f := by
    obtain ⟨_, _, hi, _⟩ := raw.runs
    exact hi.cont
  have main := h.modDiff s odd hx.room hf (fun hk => by
    rw [signal, ite_eq_left hk]
    exact narrow_err raw.entrance story.regular (story.zero hk))
  have cost : ‖w.normFactor s • g x - w.normFactor s • moduleLead s odd f x‖ ≤ p.D ^ 4 := by
    have ht : |w.normFactor s| ≤ 1 := by unfold normFactor; split <;> payfund []
    rw [← smul_sub]
    payfund [ht, h.amp_raw raw hx.room]
  rw [TracksAt, proj_normFactor, tol_next]
  change ‖_ - N x‖ ≤ _ / w.K
  exact err_chain cost (err_link main (story.transfer x)) (by payfund [])

end Note

end VorticityPreparation.LayerGeneration.Purify.Amp

end

end OAI.MathematicalPhysics.NavierStokes
