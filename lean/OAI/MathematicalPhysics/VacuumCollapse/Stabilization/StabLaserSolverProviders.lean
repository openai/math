module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabLaserSolverDual
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

/-!
# Solver implementations

Echo and resolvent from seam results.
-/

noncomputable section
set_option autoImplicit false

namespace Branching.Stab.Laser.Solving
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable [Tracks] [StateAPI] {θ : Turf}

omit [StateAPI] in
lemma rough_eq (t : Take θ) (z : ℂ) (H : Module.End ℝ (State θ)) (x : Booth θ) :
    rough t z ((Cx.map (t.A - H)).restrictScalars ℝ) x = z • x - Cx.map H x := by
  change z • x - Cx.map t.A x + (Cx.map t.A x - Cx.map H x) = _
  abel

lemma thaw [Green.Fast] : ThawAPI := by
  constructor
  rintro θ P t z ht ⟨D, hr, hz⟩
  obtain ⟨H, M, hm, hi⟩ := ht.ice
  refine ⟨(Cx.map (t.A-H)).restrictScalars ℝ, (ray H z).restrictScalars ℝ, ?_⟩
  constructor
  · refine ⟨M, hi.mono (fun hi => ?_), hm⟩
    refine ⟨hi.smooth.1, fun x r hx => ⟨mul_nonneg hi.smooth.1 hx.1, fun w rw hw => ?_⟩⟩
    rw [mul_assoc]
    exact hi.smooth.2 (hx.2 hw)
  intro j hj
  obtain ⟨r, d, rd, zz, hcost⟩ : ∃ r d : ℝ, r < d ∧ Ev (Real.exp (d*P) ≤ ‖z‖) ∧
      Ev (Green.Decay (stGauge θ j) (stGauge θ (j-0.01)) H (r*P) M) := by
    rcases hj.cases with ⟨lo, n, rfl⟩ | ⟨rfl, tz⟩
    · refine ⟨_, _, hr, hz, ?_⟩
      filter_upwards [hi, ht.period] with i hi e
      rw [← e]
      exact hi.decay n (by exact_mod_cast θ.S_le_mid.trans lo) (by exact_mod_cast hj.ok.2)
    · refine ⟨1.2, _, by norm_num, tz, ?_⟩
      filter_upwards [hi, ht.period] with i hi e
      rw [← e]
      exact hi.tropical
  have le : j-1 ≤ j-0.01 := sub_le_sub_left (by norm_num) _
  have hl := mul_lt_mul_of_pos_right rd ht.pos
  have h : Ev (Ray H z (ray H z) j (j-0.01)
      (Real.exp (-(d*P)) * Green.bill (r*P) (d*P) M)) := by
    filter_upwards [hi, ht.venue, hcost, zz] with i hi v hc zz
    exact v.ray (hi.h_bound v v.bottom) (hj.below.1.trans le) hc hl zz
  constructor
  · refine ⟨Real.exp (-(d*P)) * Green.bill (r*P) (d*P) M, h.mono (fun g => ?_), ?_⟩
    · exact ⟨g.bound.1, fun _ _ hx => st_down_cx (g.bound.2 hx) le⟩
    · simpa only [Green.bill, div_eq_mul_inv, mul_one] using
        (Budget.Bound.const (Real.exp (-(d*P)))).mul
          (hm.mul (.const (1 - Real.exp (r*P - d*P))⁻¹))
  · filter_upwards [h] with i g x hx
    rw [rough_eq, rough_eq]
    exact ⟨g.left hx, g.right hx⟩

end Branching.Stab.Laser.Solving

namespace SBAssembly

open Branching Branching.Stab Branching.Stab.Laser.Solving

public scoped instance [Tracks] [StateAPI] [SmoothBranching.Green.Fast] : ThawAPI := thaw

public scoped instance [Tracks] [StateAPI] : EmitAPI where
  emit ht _ hj hz pitch admit hx fault := by
    obtain ⟨v, d, shift, flows, hx⟩ :=
      ht.echo_at hj hz (by simpa only [zpow_one] using pitch 1) admit hx fault
    exact ⟨v, ⟨flows, shift⟩, d, hx⟩

end SBAssembly
end

/-!
# Chord existence

In Hm3–4 the control is infinitary in its testing range; nonetheless a
single internal linear bucket suffices to negligible error, with input
in a Hilbert space (useful later for linear selection). We use a finite
net within a fixed support box, at infinitesimal mesh. To control *linear
combinations* uniformly without dimension dependence we build the net
after choosing an intermediate Hilbert structure: a weighted Fourier
$L^2$ norm inserted between smooth test norms. The encoder sends the
Hilbert unit ball onto the Hilbert unit ball of the span of the net.
-/

set_option genSizeOf false
set_option genInjectivity false

noncomputable section
set_option autoImplicit false

namespace Branching.Stab.Laser
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

namespace ChordHilbert

open SchwartzMap FourierTransform MeasureTheory
open scoped SmoothBranching.FastInstances

/-- A map into a Hilbert space (we don't track completeness here). -/
structure Image (E : Type) [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] where
  H : Type
  [grp : NormedAddCommGroup H]
  [ip : InnerProductSpace ℝ H]
  map : E →L[ℝ] H

attribute [local instance] Image.grp Image.ip

variable {E : Type}

section

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem hilbert_sup :
    ∃ s : Image 𝓢(E, F), ∀ (f : 𝓢(E, F)) x, ‖f x‖ ≤ ‖s.map f‖ := by
  obtain ⟨r, hr⟩ := exists_gt (Module.finrank ℝ E : ℝ)
  let u (x : E) := (1 + ‖x‖^2) ^ (-r / 4)
  have hu : MemLp u 2 MeasureTheory.volume := by
    rw [memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by unfold u; fun_prop))]
    refine (integrable_rpow_neg_one_add_norm_sq hr).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp [u]; rw [← Real.rpow_mul_natCast (by positivity), show -r/4*(2:ℕ) = -r/2 by ring]
  let w (x : E) := (1 + ‖x‖^2) ^ (r / 4)
  let C := (∫ x, u x ^ (2:ℝ)) ^ (1 / (2:ℝ))
  have hC : 0 ≤ C := Real.rpow_nonneg (integral_nonneg fun _ =>
    Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _) _
  let S : 𝓢(E, F) →L[ℝ] Lp F 2 MeasureTheory.volume :=
    (toLpCLM ℝ F 2 MeasureTheory.volume) ∘L smulLeftCLM F w ∘L fourierInvCLM ℝ _
  suffices main : ∀ (f : 𝓢(E, F)) x, ‖f x‖ ≤ ‖C • S f‖ by
    let : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
    exact ⟨{ H := Lp F 2 (MeasureTheory.volume (α := E)), map := C • S }, main⟩
  intro f x
  let g := 𝓕⁻ f
  let h := smulLeftCLM F w g
  unfold S
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, toLpCLM_apply]
  rw [fourierInvCLM_apply, show smulLeftCLM F w (𝓕⁻ f) = h from rfl]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
  have hx : ‖f x‖ ≤ ‖g.toLp 1‖ := by
    rw [← show 𝓕 g = f from fourier_fourierInv_eq f]
    exact norm_fourier_apply_le_toLp_one _ _
  apply hx.trans
  rw [norm_toLp_one, norm_toLp' (by simp) (by simp)]
  have he (x : E) : ‖g x‖ = u x * ‖h x‖ := by
    unfold h
    rw [smulLeftCLM_apply_apply (by unfold w; fun_prop), norm_smul, Real.norm_eq_abs]
    unfold u w
    rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), ← mul_assoc,
      ← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero, one_mul]
  simp_rw [he, ENNReal.toReal_ofNat, ← one_div]
  apply integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
  · exact Filter.Eventually.of_forall fun x => Real.rpow_nonneg (by positivity) _
  · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
  · simpa using hu
  · exact (h.memLp _ _).norm

end

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem fd_sup :
    ∃ s : Image 𝓢(E, F), ∀ (f : 𝓢(E, F)) x, ‖f x‖ ≤ ‖s.map f‖ := by
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let W := EuclideanSpace ℂ (Fin (Module.finrank ℝ F))
  let e : V ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [V])
  let d : (F × F) ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, ← Module.finrank_mul_finrank ℝ ℂ W]
    simp [W, Complex.finrank_real_complex, two_mul])
  let i : F →L[ℝ] W := d.toContinuousLinearMap ∘L .inl ℝ F F
  let j : W →L[ℝ] F := (ContinuousLinearMap.fst ℝ F F) ∘L d.symm.toContinuousLinearMap
  have ji (x : F) : j (i x) = x := congrArg Prod.fst (d.symm_apply_apply (x, 0))
  let L : 𝓢(E, F) →L[ℝ] 𝓢(V, W) :=
    (postcompCLM i) ∘L compCLMOfContinuousLinearEquiv ℝ e
  have eval (f : 𝓢(E, F)) (x : E) : j (L f (e.symm x)) = f x := by
    change j (i (f (e (e.symm x)))) = _
    rw [ji, e.apply_symm_apply]
  obtain ⟨s, hs⟩ := hilbert_sup (E := V) (F := W)
  refine ⟨{ H := s.H, map := ‖j‖ • (s.map ∘L L) }, fun f x => ?_⟩
  change ‖_‖ ≤ ‖‖j‖ • s.map (L f)‖
  rw [← eval f x, norm_smul, norm_norm]
  exact j.le_of_opNorm_le_of_le le_rfl (hs _ _)

theorem jet_sup (m : ℕ) :
    ∃ s : Image 𝓢(E, F), ∀ (f : 𝓢(E, F)), ∀ j ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ j f x‖ ≤ ‖s.map f‖ := by
  induction m generalizing F with
  | zero => simpa using fd_sup (E := E) (F := F)
  | succ m ih =>
    obtain ⟨s, hs⟩ := fd_sup (E := E) (F := F)
    obtain ⟨t, ht⟩ := ih (F := E →L[ℝ] F)
    let h := WithLp.prodContinuousLinearEquiv 2 ℝ s.H t.H
    let b : Image 𝓢(E, F) :=
      { H := WithLp 2 (s.H × t.H)
        map := h.symm.toContinuousLinearMap ∘L s.map.prod (t.map ∘L fderivCLM ℝ E F) }
    refine ⟨b, fun f j hj x => ?_⟩
    cases j with
    | zero =>
      simpa using (hs f x).trans (WithLp.norm_fst_le _ (b.map f))
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv]
      exact (ht (fderivCLM ℝ E F f) j (Nat.le_of_succ_le_succ hj) x).trans
        (WithLp.norm_snd_le _ (b.map f))

end

end ChordHilbert

namespace ChordHilbert

attribute [local instance] Image.grp Image.ip

/-! ## Finite resolution

Fix a continuous map to an inner product space controlling jets through
$k+1$. Inside a support box the resulting Hilbert norm controls the test
norm of order $k$, and its ball is totally bounded in that weaker norm.
-/

open Set
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

theorem net {Ω X Z : Type} [PseudoMetricSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {K : Set X} (hK : IsCompact K)
    (f : Ω → X → Z) (hb : ∀ i x, ‖f i x‖ ≤ 1)
    (hl : ∀ i x y, dist (f i x) (f i y) ≤ dist x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Set Ω, s.Finite ∧ ∀ i, ∃ j ∈ s, ∀ x ∈ K, dist (f i x) (f j x) ≤ ε := by
  have := FiniteDimensional.proper_real Z
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨L, _, hL, hcov⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded _ hd
  let := hL.fintype
  let g : Ω → L → Z := fun i y => f i y
  have hg : TotallyBounded (range g) := by
    apply (isCompact_closedBall 0 1).totallyBounded.subset
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun y => hb i y
  obtain ⟨s, hs, hsfin, hs'⟩ := Metric.finite_approx_of_totallyBounded hg _ hd
  choose a ha using show ∀ y : s, ∃ i, g i = y from fun y => hs y.property
  let := hsfin.fintype
  refine ⟨range a, finite_range _, fun i => ?_⟩
  obtain ⟨y, hy, hi⟩ := mem_iUnion₂.mp (hs' (mem_range_self i))
  let j := a ⟨y, hy⟩
  have hij : dist (g i) (g j) < ε / 3 := by unfold j; rw [ha]; exact hi
  refine ⟨j, mem_range_self _, fun x hx => ?_⟩
  obtain ⟨l, hlL, hxl⟩ := mem_iUnion₂.mp (hcov hx)
  have hxl := (Metric.mem_ball.mp hxl).le
  apply (dist_triangle4 _ (f i l) (f j l) _).trans
  have near := (dist_le_pi_dist (g i) (g j) ⟨l, hlL⟩).trans hij.le
  exact (add_le_add (add_le_add ((hl i x l).trans hxl) near)
    ((hl j l x).trans (dist_comm l x ▸ hxl))).trans (by linarith only)

variable {k : ℕ} {R : ℝ}

local notation "stage" => Page.supported (Page.box R)

theorem compact_size {p : Page} {c : ℝ} (hp : p ∈ stage) (hc : 0 ≤ c)
    (h : ∀ x ∈ Page.box R, ∀ j ≤ k, ‖iteratedFDeriv ℝ j p x‖ ≤ c) :
    Weyl.size k p ≤ (max 1 R) ^ k * c := by
  have hb := le_max_left (1 : ℝ) R
  have hn : 0 ≤ max 1 R := zero_le_one.trans hb
  refine Weyl.size_le (by positivity) fun i hi j hj x => ?_
  by_cases hx : x ∈ Page.box R
  · refine mul_le_mul ?_ (h x hx j hj) (norm_nonneg _) (by positivity)
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ _).trans (pow_le_pow_right₀ hb hi)
    exact (Page.norm_le_of_mem_box hx).trans (le_max_right ..)
  · have hz : iteratedFDeriv ℝ j p x = 0 := by
      by_contra hne
      have hs : x ∈ tsupport p := tsupport_iteratedFDeriv_subset j (subset_closure hne)
      exact hx (closure_minimal hp (Page.isClosed_box _) hs)
    rw [hz, norm_zero, mul_zero]
    positivity

structure Coat (k : ℕ) extends Image Page where
  jet (p : Page) : ∀ j ≤ k+1, ∀ x, ‖iteratedFDeriv ℝ j p x‖ ≤ ‖map p‖

namespace Coat
open scoped SmoothBranching.Ultra.Grow

theorem exists_coat (k : ℕ) : Nonempty (Coat k) :=
  let ⟨s, h⟩ := jet_sup (E := V 3) (F := Fin 2 → ℝ) (k+1)
  ⟨s, h⟩

variable (m : Coat k)

theorem cost {p : Page} (hp : p ∈ stage) :
    Weyl.size k p ≤ (max 1 R)^k * ‖m.map p‖ :=
  compact_size hp (norm_nonneg _) (fun x _ j hj => m.jet p j (Nat.le_succ_of_le hj) x)

def tests (R : ℝ) : Set Page := {p ∈ Page.supported (Page.box R) | ‖m.map p‖ ≤ 1}

theorem tests_net {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Set (m.tests R), s.Finite ∧
      ∀ p : m.tests R, ∃ q ∈ s, Weyl.size k (p.val - q.val) ≤ ε := by
  let f (p : m.tests R) (x : V 3) (j : Fin (k+1)) := iteratedFDeriv ℝ j p.val x
  have hb (p : m.tests R) (x : V 3) : ‖f p x‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j =>
      (m.jet p.val _ j.isLt.le x).trans p.property.2
  have hl (p : m.tests R) (x y : V 3) : dist (f p x) (f p y) ≤ dist x y := by
    refine (dist_pi_le_iff dist_nonneg).mpr fun j => ?_
    have h : LipschitzWith 1 (iteratedFDeriv ℝ j p.val) := by
      refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) ?_ fun z => ?_
      · exact (p.val.smooth ⊤).differentiable_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _))
      · change ‖_‖ ≤ (1:ℝ)
        rw [norm_fderiv_iteratedFDeriv]
        exact (m.jet p.val _ j.isLt z).trans p.property.2
    simpa only [NNReal.coe_one, one_mul] using h.dist_le_mul x y
  have hc : 0 < (max 1 R)^k := by positivity
  have (j : ℕ) : FiniteDimensional ℝ (V 3 [×j]→L[ℝ] (Fin 2 → ℝ)) := by
    induction j with
    | zero => exact (continuousMultilinearCurryFin0 ℝ _ _).symm.toLinearEquiv.finiteDimensional
    | succ i ih =>
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ => V 3) _).symm.toLinearEquiv
        |>.finiteDimensional
  obtain ⟨s, hs, h⟩ := net (Page.isCompact_box R) f hb hl (div_pos hε hc)
  refine ⟨s, hs, fun p => ?_⟩
  obtain ⟨q, hq, hpq⟩ := h p
  refine ⟨q, hq, ?_⟩
  rw [← mul_div_cancel₀ ε hc.ne']
  refine compact_size ((stage).sub_mem p.property.1 q.property.1) (div_pos hε hc).le ?_
  intro x hx j hj
  change ‖iteratedFDeriv ℝ j (⇑p.val - ⇑q.val) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (p.val.smooth j).contDiffAt
    (q.val.smooth j).contDiffAt, ← dist_eq_norm]
  exact (dist_le_pi_dist (f p x) (f q x) ⟨j, Nat.lt_succ_of_le hj⟩).trans (hpq x hx)

/-! ## Encoder

The Hilbert unit ball in the span of **any** finite net is a linear
image of the input unit ball. Apply this with a fine net in test norm.
-/

open SmoothBranching.Stab.Codec

theorem codec_indep (n : ℕ) : ∃ v : Fin n → X, LinearIndependent ℝ v := by
  let e : Fin n ↪ Codec.Wave := (Fin.valEmbedding).trans (Infinite.natEmbedding _)
  let w (i : Fin n) (p : Wire) : ℂ := if e i = p.2 then 1 else 0
  have hw (i) : wire (pack (w i)) = w i := by
    refine wire_pack (r := 1) (fun a s => ?_)
    unfold w
    by_cases h : e i ∈ s <;> simp [apply_ite, h]
  refine ⟨fun i => pack (w i), Fintype.linearIndependent_iff.mpr fun g h j => ?_⟩
  have hh := congrFun (congrArg wire h) (0, e j)
  simpa [Finset.sum_apply, hw, w] using hh

theorem encoder (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ g : X →ₗ[ℝ] E, (∀ x, ‖g x‖ ≤ ‖x‖) ∧ ∀ y, ∃ x, g x = y ∧ ‖x‖ = ‖y‖ := by
  obtain ⟨v, hv⟩ := codec_indep (Module.finrank ℝ E)
  let F := Submodule.span ℝ (range v)
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (finite_range _)
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin _)
  let b := (stdOrthonormalBasis ℝ F).reindex (finCongr hdim)
  let e := b.repr.trans (stdOrthonormalBasis ℝ E).repr.symm
  refine ⟨e.toLinearEquiv.toLinearMap.comp F.orthogonalProjectionOnto.toLinearMap,
    fun x => ?_, fun y => ⟨e.symm y, ?_, e.symm.norm_map y⟩⟩
  · exact (e.norm_map _).trans_le (F.norm_orthogonalProjectionOnto_apply_le x)
  · change e (F.orthogonalProjectionOnto (e.symm y)) = y
    simp

theorem injective : Function.Injective m.map := by
  refine (injective_iff_map_eq_zero m.map).mpr fun p hp => ?_
  ext x : 1
  have h := m.jet p 0 (Nat.zero_le _) x
  simpa [hp] using h

theorem encoder_page (F : Submodule ℝ Page) [FiniteDimensional ℝ F] :
    ∃ c : Cord,
      (∀ x, c x ∈ F ∧ ‖m.map (c x)‖ ≤ ‖x‖) ∧
      ∀ p ∈ F, ∃ x, c x = p ∧ ‖x‖ = ‖m.map p‖ := by
  let L := m.map.toLinearMap.comp F.subtype
  let e := LinearEquiv.ofInjective L (m.injective.comp Subtype.val_injective)
  obtain ⟨g, hg, hs⟩ := encoder L.range
  refine ⟨F.subtype ∘ₗ e.symm.toLinearMap ∘ₗ g, fun x => ⟨(e.symm (g x)).property, ?_⟩,
    fun p hp => ?_⟩
  · exact (congrArg (‖·‖) (e.apply_symm_apply (g x))).trans_le (hg x)
  · obtain ⟨x, hx, hx'⟩ := hs (e ⟨p, hp⟩)
    exact ⟨x, congrArg Subtype.val (e.symm_apply_eq.mpr hx), hx'⟩

theorem cord {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Cord,
      (∀ x, c x ∈ stage ∧ Weyl.size k (c x) ≤ (max 1 R)^k * ‖x‖) ∧
      ∀ p ∈ stage, ∃ x, ‖x‖ ≤ 1 + ‖m.map p‖ ∧
        Weyl.size k (p - c x) ≤ (1 + ‖m.map p‖) * ε := by
  obtain ⟨s, hs, hnet⟩ := m.tests_net (R := R) hε
  let F := Submodule.span ℝ (Subtype.val '' s)
  have hF : F ≤ stage := Submodule.span_le.mpr (by rintro _ ⟨p, _, rfl⟩; exact p.property.1)
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (hs.image _)
  obtain ⟨c, hc, hsurj⟩ := m.encoder_page F
  refine ⟨c, fun x => ⟨hF (hc x).1, ?_⟩, fun p hp => ?_⟩
  · exact (m.cost (hF (hc x).1)).trans (mul_le_mul_of_nonneg_left (hc x).2 (by positivity))
  · let a := 1 + ‖m.map p‖
    have ha : 0 < a := by unfold a; positivity
    have hu : a⁻¹ • p ∈ m.tests R := by
      refine ⟨(stage).smul_mem _ hp, ?_⟩
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
        inv_mul_le_iff₀ ha, mul_one]
      exact le_add_of_nonneg_left zero_le_one
    obtain ⟨q, hq, hpq⟩ := hnet ⟨_, hu⟩
    obtain ⟨x, hx, hx'⟩ := hsurj q.val (Submodule.subset_span ⟨q, hq, rfl⟩)
    refine ⟨a • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ha.le, hx']
      exact mul_le_of_le_one_right ha.le q.property.2
    · have he : p - c (a • x) = a • (a⁻¹ • p - q.val) := by
        rw [map_smul, hx, smul_sub, smul_inv_smul₀ ha.ne']
      rw [he, map_smul_eq_mul, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left hpq ha.le

/-! ## Internal chord

Take resolution finer than any inverse polynomial. By continuity, the
intermediate Hilbert norm is polynomially bounded whenever all higher
norms are, so no further tuning of the resolution is needed.
-/

open SmoothBranching.Ultra Topology

local notation "b" => pulse.poly

theorem image_poly {p : Hy Page} (hp : ∀ n, p ≲g[b, Page.gauge n] 1) :
    ‖m.map p‖ ≲[b] 1 := by
  by_contra h
  replace h : 1 ≺[b] ‖m.map p‖ := h
  let q : Hy Page := ‖m.map p‖⁻¹ • p
  have hq : Near (𝓝 0) q := by
    refine ((Weyl.size_withSeminorms _ _).tendsto_nhds _ _).mpr ?_
    intro n ε hε
    obtain ⟨a, he, ha⟩ := hp n
    have hlt : Ev (‖m.map p‖⁻¹ * a < ε) := by ugrow [h, ha, hε]
    filter_upwards [he, hlt] with i he hlt
    rw [sub_zero]
    unfold q
    rw [map_smul_eq_mul, norm_inv, norm_norm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity)) hlt
  have hlt : Ev (‖m.map q‖ < 1) :=
    (hq.map (m.map.continuous.norm.tendsto _)) (gt_mem_nhds (by simp))
  apply ev_const.mp
  filter_upwards [hlt, h.nz] with i hlt hn
  unfold q at hlt
  rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn] at hlt
  exact lt_irrefl _ hlt

theorem exists_chord (θ : Turf) (hR : 0 < R) : ∃ c : Hy Cord, Chord θ R c := by
  obtain ⟨m⟩ := exists_coat (fret θ)
  obtain ⟨r, hr⟩ := pulse.poly.proper
  replace hr : 1 ≺[b] r := mt pulse.poly.bound_one.mp hr
  let ε : Hy ℝ := |r|⁻¹
  have hε : ε ≺[b] 1 := by unfold ε; ugrow [hr]
  have hpos : Ev (0 < ε) := by unfold ε; ugrow [hr]
  obtain ⟨c, hc⟩ := ev_exists.mp (hpos.mono (m.cord (R := R)))
  refine ⟨c, ?_, ?_, ?_⟩
  · exact hc.mono fun h x => (show Function.support (c x) ⊆ Page.box R from (h.1 x).1).trans
      (Page.box_mono hR (le_add_of_nonneg_right zero_le_one))
  · intro x hx
    refine ⟨_, hc.mono (fun h => (h.1 x).2), ?_⟩
    simpa only [mul_one] using (Budget.Bound.const ((max 1 R)^(fret θ))).mul hx
  · intro p hp hp'
    obtain ⟨x, hx⟩ := ev_exists.mp ((ev_and.mpr ⟨hc, hp⟩).mono fun h => h.1.2 p h.2)
    obtain ⟨hx, hx'⟩ := ev_and.mp hx
    refine ⟨x, ?_, _, hx', ?_⟩
    · ugrow [hx, m.image_poly hp']
    · ugrow [m.image_poly hp', hε]

end Coat
end ChordHilbert
end Branching.Stab.Laser

public section

namespace SBAssembly

open Branching.Stab.Laser

scoped instance : ChordAPI where
  exists_chord θ _ := ChordHilbert.Coat.exists_chord θ

end SBAssembly

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
