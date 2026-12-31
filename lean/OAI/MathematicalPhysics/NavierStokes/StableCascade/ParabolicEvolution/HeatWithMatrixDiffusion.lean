module

public import OAI.Analysis.HeatKernel.KernelOperators.Anisotropic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ParabolicEvolution
import OAI.Analysis.Calculus.JointSpatial.Calculus

/-!
# Heat with matrix diffusion on smooth fields

Lift anisotropic heat to smooth fields for arbitrary matrix, use
positive-semidefinite paths for its propagation and differentiation, and
strict positivity for its smoothing estimate (with the minimum covariance).
-/

open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ParabolicEvolution

open Set _root_.MeasureTheory
open scoped Topology FastNormed FastVector FastSheet FastMatOrder

section

lemma gaussian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} (hf : BoundedContDiff 0 f) (A : Mat3) (p : R3) :
    Integrable (fun y => gaussianKernel (1 : ℝ) y • f (p - A y)) :=
  (integrable_gaussianKernel (show 0 < (1 : ℝ) from zero_lt_one)).smul_bdd _
    (hf.contDiff.continuous.comp
    (continuous_const.sub A.continuous)).aestronglyMeasurable
      (.of_forall fun _ => (hf.bound _ trivial).norm_le)

/-- Spatially constant-matrix heat. -/
def H (A : Mat3) : Op where
  toFun x := Sm.mk _ fun k => bc_anisoHeat (x.bc k) A
  map_add' x y := Sm.ext fun p => by
    simp only [Sm.coe_mk, Sm.add_apply, anisoHeat, smul_add]
    exact integral_add (gaussian (x.bc 0) _ _) (gaussian (y.bc 0) _ _)
  map_smul' c x := Sm.ext fun p => by
    simp only [Sm.coe_mk, RingHom.id_apply, Sm.smul_apply, anisoHeat]
    rw [← integral_smul]
    exact integral_congr_ae (.of_forall fun _ => smul_comm _ c _)

variable (A : Mat3) (x : Sheet)

lemma coe_H : ⇑(H A x) = anisoHeat A x := rfl

lemma contract_H : Contract (H A) :=
  fun k x => (mass_iff _ _).mpr (anisoHeat_jetOn (x.bc k) (mass_jet x k) A)

@[simp] lemma H_zero : H 0 x = x :=
  DFunLike.coe_injective (anisoHeat_zero x)

lemma H_add {A B : Mat3} (ha : 0 ≤ A) (hb : 0 ≤ B) (x : Sheet) :
    H (A + B) x = H A (H B x) :=
  DFunLike.coe_injective (anisoHeat_add (x.bc 0) ha hb)

lemma shift_H (p) : shift p (H A x) = H A (shift p x) :=
  Sm.ext fun z => by simp only [shift_apply, coe_H, anisoHeat, add_sub_assoc]

lemma cc_H : ConstantCoeff (H A) :=
  cc_of_shift _ ((contract_H A).bounded) fun p x => shift_H A x p

lemma Sol.diffused {x} (hx : Sol x) (A) : Sol (H A x) := by
  rw [Sol, coe_H, coordDivergence_anisoHeat (x.bc 1), hx]
  funext p
  simp [anisoHeat]

/-! Translation-orbit trick: apply the heat theory with Banach-valued data
equal to the translation orbit in one grade. This gives strong, not just
pointwise, continuity and regularization bounds. -/

variable (k : ℕ)

def orbit (k : ℕ) (x : Sheet) (p : R3) : Tower k :=
  Sm.buc (pr k (shift p x))

lemma orbit_cont : Continuous (orbit k x) :=
  Sm.buc.continuous.comp (continuous_shift x k)

lemma orbit_bound (p) : ‖orbit k x p‖ ≤ mass k x :=
  contract_shift p k x

lemma orbit_bc : BoundedContDiff 0 (orbit k x) :=
  KernelOperators.bc_zero (orbit_cont x k) (orbit_bound x k)

lemma pd_orbit (hd : DifferentiableAt ℝ (orbit k x) 0) (i) :
    partialDeriv i (orbit k x) 0 = Sm.buc (pr k (D i x)) := by
  refine DFunLike.ext _ _ fun z => ?_
  exact (partialDeriv_clm i (BUC.evalCLM ℝ z) hd).symm.trans
    ((partialDeriv_comp_add_right i x z 0).trans (congrArg (partialDeriv i x) (zero_add z)))

lemma orbit_H : orbit k (H A x) = anisoHeat A (orbit k x) := by
  funext p
  refine DFunLike.ext _ _ fun z => ?_
  change H A x (p + z) = BUC.evalCLM ℝ z (anisoHeat A (orbit k x) p)
  simp only [coe_H, anisoHeat]
  rw [← ContinuousLinearMap.integral_comp_comm _ (gaussian (orbit_bc x k) _ p)]
  exact integral_congr_ae (.of_forall fun y => by
    dsimp only
    rw [map_smul, add_sub_right_comm p z]
    rfl)

lemma continuous_H {X : Type} [TopologicalSpace X] {s : Set X} {A : X → Mat3}
    (hc : ContinuousOn A s) (ha : ∀ t ∈ s, 0 ≤ A t) (x : Sheet) (k) :
    ContinuousOn (fun t => pr k (H (A t) x)) s := by
  have h := (cx_anisoHeat (orbit_bc x k) hc ha).continuousOn
  simp_rw [← orbit_H] at h
  apply Sm.buc.isometry.isEmbedding.continuousOn_iff.mpr
  exact (h.comp (continuousOn_id.prodMk (continuousOn_const (c := (0 : R3))))
    (fun _ ht => ⟨ht, trivial⟩)).congr fun t _ => by
      simp only [Function.comp_apply, id_eq, orbit, shift_zero]

/-- A fixed small share of the diffusion. -/
def share (r : ℝ) : Mat3 := (r / 3) ^ 2 • 1

/-- Seminorm with one share of smoothing. -/
def blur (k : ℕ) (r : ℝ) (x : Sheet) : ℝ :=
  mass k (H (share r) x)

lemma smoothing :
    ∃ C, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ i x,
      blur k r (D i x) ≤ C / r * mass k x := by
  obtain ⟨C, pos, c⟩ := iteratedFDeriv_anisoHeat_le (d := 3) (E := Tower k) 1
  refine ⟨3 * C, by positivity, fun r hr i y => ?_⟩
  have hsq : 0 < (r / 3)^2 := by positivity
  have hs : (r / 3)^2 • 1 ≤ share r := le_rfl
  have hd := contDiff_anisoHeat (orbit_bc y k) hsq hs
  have h := c (orbit_cont y k) (orbit_bound y k) hsq hs 0
  rw [norm_iteratedFDeriv_one, pow_one, Real.sqrt_sq (by positivity), ← orbit_H] at h
  rw [← orbit_H] at hd
  have d := (norm_partialDeriv_le i).trans h
  rw [pd_orbit _ _ (hd.differentiable (by decide) _), cc_H _ _ _, inv_div] at d
  exact d.trans_eq (by ring)

def relief (k : ℕ) : ℝ := (smoothing k).choose

lemma relief_pos : 0 < relief k := (smoothing k).choose_spec.1

/-! ### Moving along the cone -/

lemma moves_H {a b} {S G : ℝ → Mat3}
    (ab : a ≤ b) (hd : HasDerivR S G (Icc a b)) (hs : ∀ t ∈ Icc a b, 0 ≤ S t)
    (hg : Stage a b G) (x) :
    Moves a b (fun t => H (S t) x) (fun t => K (G t) (H (S t) x)) := by
  have hc : Steady a b (fun t => H (S t) x) := continuous_H hd.cont hs x
  refine .of_eval ab (hc.calm.diffuse hg) fun p =>
    ⟨(Sm.eval p).continuous.comp_continuousOn (hc grade), fun t ht => ?_⟩
  rw [coe_K, coe_H]
  exact hasDeriv_anisoHeat (I := Icc a b ∩ Ici t) (x.bc 2) ⟨ht, le_refl t⟩
    (hd.deriv _ ht) (fun _ h => hs _ h.1) _

lemma Moves.diffused {a b} {f u} (hf : Moves a b f u) {S G : ℝ → Mat3}
    (ab : a ≤ b) (hd : HasDerivR S G (Icc a b)) (hs : ∀ t ∈ Icc a b, 0 ≤ S t)
    (hg : Stage a b G) :
    Moves a b (fun t => H (S t) (f t)) (fun t => H (S t) (u t + K (G t) (f t))) :=
  (hf.run (fun _ => contract_H _) (moves_H ab hd hs hg)).vel fun _ _ => by
    rw [map_add, (cc_H _).K_comm]

/-! ### Reserving heat -/

variable {A} {B : Mat3} {r τ δ : ℝ}

lemma blur_le (r) : blur k r x ≤ mass k x :=
  contract_H _ _ _

lemma blur_D (hr : 0 < r) (i) :
    blur k r (D i x) ≤ relief k / r * mass k x :=
  (smoothing k).choose_spec.2 r hr i x

lemma blur_nonneg (r x) : 0 ≤ blur k r x := mass_nonneg ..

lemma blur_flux (hr : 0 < r) {F : Fin 3 → Sheet} {M : ℝ}
    (h : ∀ i, mass k (F i) ≤ M) :
    blur k r (∑ i, D i (F i)) ≤ 3 * (relief k / r * M) := by
  rw [blur, map_sum]
  exact mass_triple _ fun i => (blur_D _ _ hr i).trans
    (mul_le_mul_of_nonneg_left (h i) (div_nonneg (relief_pos k).le hr.le))

def driftFactor (k) := 3 * relief k

lemma driftFactor_pos : 0 < driftFactor k :=
  mul_pos (by norm_num) (relief_pos _)

/-- Curl blows up no worse than inverse-square-root in time, with coefficient
proportional to drift/diffusion. -/
lemma blur_eddy {σ h : ℝ} (hs : 0 < σ) (hh : 0 < h) (x y : Sheet) :
    blur k (σ * h) (eddy x y) ≤
      driftFactor k * (mass k x / σ) * mass k y / h := by
  rw [eddy_eq]
  exact (blur_flux k (mul_pos hs hh) (fun _ => mass_flux ..)).trans_eq (by
    unfold driftFactor; ring)

def loadFactor (k : ℕ) := 9 * (relief k)^2

lemma loadFactor_pos : 0 < loadFactor k := by
  unfold loadFactor; have := relief_pos k; positivity

lemma H_mono (ha : B ≤ A) (hb : 0 ≤ B) :
    mass k (H A x) ≤ mass k (H B x) := by
  obtain ⟨T, hT, rfl⟩ := exists_nonneg_add_of_le ha
  rw [add_comm, H_add hT hb]
  exact contract_H _ _ _

lemma share_psd (r) : 0 ≤ share r :=
  smul_nonneg (sq_nonneg _) KernelOperators.psd_one

lemma H_bound (ha : r ^ 2 • 1 ≤ A) : mass k (H A x) ≤ blur k r x :=
  H_mono _ _
    ((smul_le_smul_of_nonneg_right (by linarith only [sq_nonneg r]) KernelOperators.psd_one).trans ha)
    (share_psd r)

/-- Cost of one insertion of the diffusion perturbation, after peeling two shares. -/
structure Charge (k : ℕ) (r : ℝ) (B : Mat3) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  bound x : mass k (H (share r) (H (share r) (K B x))) ≤ δ * mass k x

lemma charge_of_pos (hd : 0 ≤ δ) (hr : 0 < r) (hb : ‖B‖ ≤ τ * r ^ 2)
    (hm : loadFactor k * τ ≤ δ) :
    Charge k r B δ := by
  have hc := div_nonneg (relief_pos k).le hr.le
  refine ⟨hd, fun x => ?_⟩
  rw [← (cc_H _).K_comm, ← (cc_H _).K_comm]
  have hx := mass_nonneg k x
  calc
    _ ≤ 9 * ‖B‖ * (relief k / r * (relief k / r * mass k x)) := by
      refine mass_K_basic _ _ _ fun i j => ?_
      rw [cc_H _ j, cc_H _ j, cc_H _ i]
      exact (blur_D _ _ hr i).trans (mul_le_mul_of_nonneg_left (blur_D _ _ hr j) hc)
    _ ≤ 9 * (τ * r ^ 2) * (relief k / r * (relief k / r * mass k x)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num))
        (mul_nonneg hc (mul_nonneg hc hx))
    _ = (loadFactor k * τ) * mass k x := by
      generalize mass k x = m
      unfold loadFactor
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hx

lemma Charge.peel {k} (h : Charge k r B δ) {R : Mat3} (hR : 0 ≤ R)
    (ha : share r + (share r + R) ≤ A) (x) :
    mass k (H A (K B x)) ≤ δ * mass k (H R x) := by
  have hs := share_psd r
  refine (H_mono _ _ ha (add_nonneg hs (add_nonneg hs hR))).trans ?_
  rw [H_add hs (add_nonneg hs hR), H_add hs hR, ← (cc_H R).K_comm]
  exact h.bound _

lemma Charge.slopes {k} (h : Charge k r B δ) (ha : r ^ 2 • 1 ≤ A) (x) :
    mass k (H A (K B x)) ≤ δ * blur k r x ∧
    mass k (H A (K B (K B x))) ≤ (δ * δ) * blur k r x := by
  let R := share r + (share r + share r)
  have hs := share_psd r
  have hr : share r ≤ R :=
    (le_add_of_nonneg_left hs).trans (le_add_of_nonneg_left hs)
  have w : share r + (share r + R) ≤ A := by
    apply le_trans _ ha
    simp only [R, share, ← add_smul]
    exact smul_le_smul_of_nonneg_right (by linarith only [sq_nonneg r]) KernelOperators.psd_one
  have p := h.peel (hs.trans hr) w
  rw [mul_assoc]
  exact ⟨(p x).trans (mul_le_mul_of_nonneg_left (H_mono _ _ hr hs) h.nonneg),
    (p _).trans (mul_le_mul_of_nonneg_left (h.peel hs le_rfl _) h.nonneg)⟩

lemma moves_line (x : Sheet) (a b : ℝ) :
    Moves a b (fun t => t • x) (fun _ => x) := by
  intro k
  simp only [map_smul]
  exact lineR ..

lemma Moves.second {f g h} (hf : Moves 0 1 f g) (hg : Moves 0 1 g h)
    {C : ℝ} (hc : 0 ≤ C) (hh : ∀ t ∈ Ico 0 1, mass k (h t) ≤ C) :
    mass k (f 1 - f 0 - g 0) ≤ C := by
  have h1 (t) (ht : t ∈ Ico 0 1) : mass k (g t - g 0) ≤ C :=
    ((hg.mono (Icc_subset_Icc_right ht.2.le)).linear ht.1
      (fun _ hs => hh _ ⟨hs.1, hs.2.trans ht.2⟩)).trans (by
        rw [sub_zero]; exact mul_le_of_le_one_right hc ht.2.le)
  have e := (hf.sub (moves_line (g 0) _ _)).linear zero_le_one h1
  simpa only [one_smul, zero_smul, sub_zero, mul_one, sub_right_comm _ (g 0) (f 0)] using e

/-- Taylor through the heat scale; one blur still available on the data. -/
lemma Charge.taylor {k} (h : Charge k r B δ) (ha : r ^ 2 • 1 ≤ A) (ha' : r ^ 2 • 1 ≤ A + B) (x) :
    mass k (H (A + B) x - H A x) ≤ δ * blur k r x ∧
    mass k (H (A + B) x - H A x - H A (K B x)) ≤ (δ * δ) * blur k r x := by
  let S (t : ℝ) := A + t • B
  have hs (t) (ht : t ∈ Icc 0 1) : r ^ 2 • 1 ≤ S t :=
    (convex_Ici (r ^ 2 • 1)).add_smul_mem (x := A) (y := B) ha ha' ht
  have hd : HasDerivR S (fun _ => B) (Icc 0 1) := by
    simpa using! (HasDerivR.const A _).add (lineR B (Icc 0 1))
  have m (x) : Moves 0 1 (fun t => H (S t) x) (fun t => H (S t) (K B x)) :=
    (moves_H zero_le_one hd
      (fun t g => (smul_nonneg (sq_nonneg _) KernelOperators.psd_one).trans (hs t g))
      (.const _) x).vel fun _ _ => (cc_H _).K_comm ..
  have c t (ht : t ∈ Ico 0 1) := h.slopes (hs t (Ico_subset_Icc_self ht)) x
  constructor
  · simpa [S] using (m x).linear zero_le_one (fun t g => (c t g).1)
  · simpa [S] using (m x).second k (m _)
      (mul_nonneg (mul_nonneg h.nonneg h.nonneg) (blur_nonneg ..))
      (fun t g => (c t g).2)

end

/-!
## Propagation along a wire

`matrixTime w s t` integrates the diffusion matrix. `U w s t` evolves by diffusion
from s to t. For sharp estimates we mostly use `sweep`, which also incorporates
a recentring drift. The basic calculus is along the *backward argument* s
of the propagator.
-/

open scoped Real

variable {a b σ : ℝ} {w : Wire}

lemma Elliptic.shorter (h : Elliptic a b w σ) {s t} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    Elliptic s t w σ :=
  ⟨⟨hst, (sub_le_sub ht hs).trans h.span.length⟩, h.pos,
    fun _ hm => h.lower _ ⟨hs.trans hm.1, hm.2.trans_le ht⟩⟩

lemma Elliptic.first (h : Elliptic a b w σ) {t} (ht : t ∈ Icc a b) :
    Elliptic a t w σ :=
  h.shorter le_rfl ht.1 ht.2

lemma Elliptic.last (h : Elliptic a b w σ) {s} (hs : s ∈ Icc a b) :
    Elliptic s b w σ :=
  h.shorter hs.1 hs.2 le_rfl

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
lemma cad_int {f : ℝ → E} (hf : IsCad f) : IntervalIntegrable f volume a b :=
  (Cad.mk f hf).intervalIntegrable ..

lemma back_int [CompleteSpace E] {f : ℝ → E} (hf : IsCad f) (ab : a ≤ b) :
    HasDerivR (fun s => ∫ t in s..b, f t) (fun s => -f s) (Icc a b) :=
  ((HasDerivR.const (∫ t in a..b, f t) _).sub ((Stage.cad hf).prim ab)).congr
    (fun _ _ => eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (cad_int hf) (cad_int hf))) (fun _ _ => (zero_sub _).symm)

end

/-- Matrix clock increment. -/
def matrixTime (w : Wire) (s t : ℝ) : Mat3 := ∫ u in s..t, G w u

@[simp] lemma matrixTime_self (w : Wire) (s) :
    matrixTime w s s = 0 :=
  intervalIntegral.integral_same

lemma matrixTime_add (w v : Wire) (s t) :
    matrixTime (w + v) s t = matrixTime w s t + matrixTime v s t := by
  simp only [matrixTime, G_add]
  exact intervalIntegral.integral_add (cad_int (cad_G _)) (cad_int (cad_G _))

lemma matrixTime_chain (w : Wire) (s t u) :
    matrixTime w t u + matrixTime w s t = matrixTime w s u :=
  (add_comm ..).trans (intervalIntegral.integral_add_adjacent_intervals
    (cad_int (cad_G w)) (cad_int (cad_G w)))

lemma matrixTime_right (w : Wire) (ab : a ≤ b) :
    HasDerivR (fun s => matrixTime w s b) (fun s => -G w s) (Icc a b) :=
  back_int (cad_G w) ab

lemma matrixTime_size (v : Wire) (ab : a ≤ b) (hs : 0 < σ) :
    ‖matrixTime v a b‖ ≤ ‖v.2‖ / σ^2 * (σ * √(b - a))^2 :=
  (intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => norm_G_le v _)).trans_eq (by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ab), abs_of_nonneg (sub_nonneg.mpr ab),
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')])

lemma Elliptic.width (h : Elliptic a b w σ) :
    (σ * √(b - a))^2 • 1 ≤ matrixTime w a b := by
  have hab := h.span.le
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab), mul_comm (σ^2), mul_smul,
    ← intervalIntegral.integral_const, intervalIntegral.integral_of_le hab,
    matrixTime, intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_on_ae intervalIntegrable_const.1 (cad_int (cad_G _)).1
    measurableSet_Ioc ((volume.ae_ne b).mono fun _ e ht => h.lower _ ⟨ht.1.le, ht.2.lt_of_ne e⟩)

lemma Elliptic.matrixTime_psd (h : Elliptic a b w σ) : 0 ≤ matrixTime w a b :=
  (smul_nonneg (sq_nonneg _) KernelOperators.psd_one).trans h.width

/-- Diffusion propagator. -/
def U (w : Wire) (s t : ℝ) : Op := H (matrixTime w s t)

variable (k : ℕ)

@[simp] lemma U_self (w : Wire) (s) (x) : U w s s x = x := by simp [U]

lemma contract_U (w : Wire) (s t) : Contract (U w s t) :=
  contract_H _

lemma Elliptic.chain (h : Elliptic a b w σ) {t} (ht : t ∈ Icc a b) (x) :
    U w a b x = U w t b (U w a t x) := by
  unfold U
  rw [← matrixTime_chain w a t b]
  exact H_add (h.last ht).matrixTime_psd (h.first ht).matrixTime_psd _

lemma Elliptic.U_bound (h : Elliptic a b w σ) (x) :
    mass k (U w a b x) ≤ blur k (σ * √(b - a)) x :=
  H_bound _ k h.width

variable {f d : ℝ → Sheet}

lemma Calm.propagate (hf : Calm a b f) (h : Elliptic a b w σ) :
    Calm a b (fun s => U w s b (f s)) :=
  hf.run (fun s => contract_U w s b) (fun x => continuous_H (matrixTime_right w h.span.le).cont
    (fun _ hs => (h.last hs).matrixTime_psd) x)

lemma Moves.propagate (hf : Moves a b f d) (h : Elliptic a b w σ) :
    Moves a b (fun s => U w s b (f s))
      (fun s => U w s b (d s - K (G w s) (f s))) :=
  (hf.diffused h.span.le (matrixTime_right w h.span.le) (fun _ hs => (h.last hs).matrixTime_psd)
    (.cad (cad_G w).neg)).vel fun s _ => by rw [map_neg, LinearMap.neg_apply, sub_eq_add_neg]; rfl

/-! ### Recentred propagation -/

def slide (c : Cad R3) (s t : ℝ) : R3 := -(∫ u in s..t, c u)

/-- Propagator centred on drift `c`. -/
def sweep (c : Cad R3) (w : Wire) (s t : ℝ) : Op :=
  shift (slide c s t) ∘ₗ U w s t

/-- Generator for `sweep`. -/
def coreGen (c : Cad R3) (w : Wire) (t : ℝ) : Op :=
  K (G w t) - T (c t)

variable (c : Cad R3)

@[simp] lemma sweep_self (w : Wire) (s) (x) : sweep c w s s x = x := by
  simp [sweep, slide]

lemma Elliptic.sweep_bound (h : Elliptic a b w σ) (x) :
    mass k (sweep c w a b x) ≤ blur k (σ * √(b - a)) x :=
  (contract_shift _ k (U w a b x)).trans (h.U_bound k x)

lemma slide_right (ab : a ≤ b) :
    HasDerivR (fun s => slide c s b) c (Icc a b) :=
  (back_int c.isCad ab).neg.congr (fun _ _ => rfl) (fun _ _ => (neg_neg _).symm)

lemma Moves.swept (hf : Moves a b f d) (h : Elliptic a b w σ) :
    Moves a b (fun s => sweep c w s b (f s))
      (fun s => sweep c w s b (d s - coreGen c w s (f s))) := by
  refine ((hf.propagate h).shifted h.span.le (slide_right c h.span.le)
    (.cad c.isCad)).vel fun s _ => ?_
  have ht : ConstantCoeff (U w s b) := cc_H _
  rw [ht.T_comm, ← map_add, sweep, coreGen, LinearMap.sub_apply, sub_sub_eq_add_sub,
    add_sub_right_comm]
  rfl

/-- First variation of the sweep with centre held fixed. -/
def rake (c : Cad R3) (w v : Wire) (s t : ℝ) : Op :=
  sweep c w s t ∘ₗ K (matrixTime v s t)

@[simp] lemma rake_self (w v : Wire) (s) (x) : rake c w v s s x = 0 := by
  simp [rake]

lemma coreGen_K (w : Wire) (s B x) :
    coreGen c w s (K B x) = K B (coreGen c w s x) := by
  simp only [coreGen, LinearMap.sub_apply, map_sub]
  rw [(cc_K B).K_comm, (cc_K B).T_comm]

lemma Moves.raked (hf : Moves a b f d) (h : Elliptic a b w σ) (v : Wire) :
    Moves a b (fun s => rake c w v s b (f s))
      (fun s => rake c w v s b (d s - coreGen c w s (f s)) -
        sweep c w s b (K (G v s) (f s))) := by
  refine ((hf.family bounded_K (matrixTime_right v h.span.le)).swept c h).vel fun s _ => ?_
  rw [coreGen_K, rake, LinearMap.comp_apply, ← map_sub, map_neg, LinearMap.neg_apply,
    map_sub (K _), add_sub_assoc, neg_add_eq_sub]

/-- An operator gains a blur with stated amplification. -/
structure Gain (k : ℕ) (r : ℝ) (L : Op) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  bound x : mass k (L x) ≤ A * blur k r x

lemma Elliptic.sweep_gain (h : Elliptic a b w σ) :
    Gain k (σ * √(b - a)) (sweep c w a b) 1 :=
  ⟨zero_le_one, fun x => by rw [one_mul]; exact h.sweep_bound k c x⟩

lemma charge_matrixTime (hab : a ≤ b) (hs : 0 < σ) {v : Wire} {δ : ℝ}
    (hd : loadFactor k * (‖v.2‖ / σ^2) ≤ δ) :
    Charge k (σ * √(b - a)) (matrixTime v a b) δ := by
  have d := le_trans
    (mul_nonneg (loadFactor_pos k).le (div_nonneg (norm_nonneg _) (sq_nonneg _))) hd
  rcases hab.eq_or_lt with rfl | lt
  · exact ⟨d, fun x => by simpa using mul_nonneg d (mass_nonneg k x)⟩
  exact charge_of_pos _ d (mul_pos hs (Real.sqrt_pos.mpr (sub_pos.mpr lt)))
    (matrixTime_size v hab hs) hd

lemma Elliptic.rake_gain (h : Elliptic a b w σ) {v : Wire} {δ : ℝ}
    (hd : loadFactor k * (‖v.2‖ / σ^2) ≤ δ) :
    Gain k (σ * √(b - a)) (rake c w v a b) δ :=
  have p := charge_matrixTime k h.span.le h.pos hd
  ⟨p.nonneg, fun x => (contract_shift _ k _).trans (p.slopes h.width x).1⟩

lemma Elliptic.taylor_gain (h : Elliptic a b w σ) {v : Wire} {δ : ℝ}
    (h' : Elliptic a b (w + v) σ) (hd : loadFactor k * (‖v.2‖ / σ^2) ≤ δ) :
    Gain k (σ * √(b - a)) (sweep c (w + v) a b - sweep c w a b) δ ∧
    Gain k (σ * √(b - a)) (sweep c (w + v) a b - sweep c w a b - rake c w v a b) (δ * δ) := by
  have e := h'.width
  rw [matrixTime_add] at e
  have p := charge_matrixTime k h.span.le h.pos hd
  have ht := p.taylor h.width e
  refine ⟨⟨p.nonneg, fun x => ?_⟩, ⟨mul_nonneg p.nonneg p.nonneg, fun x => ?_⟩⟩
  · simp only [sweep, U, matrixTime_add, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [← map_sub]
    exact (contract_shift _ k _).trans (ht x).1
  · simp only [rake, sweep, U, matrixTime_add, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [← map_sub, ← map_sub]
    exact (contract_shift _ k _).trans (ht x).2

variable {k} {r h A : ℝ} {L : Op}

lemma Gain.plain (hl : Gain k r L A) {x X} (hx : mass k x ≤ X) : mass k (L x) ≤ A * X :=
  (hl.bound x).trans (mul_le_mul_of_nonneg_left ((blur_le x k r).trans hx) hl.nonneg)

lemma Gain.drift (hl : Gain k (σ * h) L A) (hs : 0 < σ) (hh : 0 < h)
    {x X y Y} (hx : driftFactor k * (mass k x / σ) ≤ X) (hy : mass k y ≤ Y) :
    mass k (L (eddy x y)) ≤ A * (X * Y) / h := by
  have hp := (mul_nonneg (driftFactor_pos k).le (div_nonneg (mass_nonneg ..) hs.le)).trans hx
  rw [mul_div_assoc]
  exact (hl.bound _).trans (mul_le_mul_of_nonneg_left ((blur_eddy k hs hh _ _).trans
    (div_le_div_of_nonneg_right (mul_le_mul hx hy (mass_nonneg ..) hp) hh.le)) hl.nonneg)

end StableCascade.ParabolicEvolution

end

end OAI.MathematicalPhysics.NavierStokes
