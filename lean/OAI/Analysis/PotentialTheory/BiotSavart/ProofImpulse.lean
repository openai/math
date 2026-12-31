module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.PotentialTheory.BiotSavart.ProofBiot
import OAI.Analysis.PotentialTheory.BiotSavart.ProofSingular
import OAI.Analysis.VectorCalculus.IntegrationByParts
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Directional estimates and compact impulses

Proof of `ImpulseTheory`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

noncomputable section

open Set Metric _root_.MeasureTheory Filter
open scoped Topology ContDiff

namespace BiotSavart.KernelProof
open scoped FastVector FastNormed

/-!
## Directional derivatives of tails

Exact commutator and Cartan formulas.
-/

section
variable {𝕜 : Type} [RCLike 𝕜]
  {m : R3 → V 3 𝕜} {Y : R3 → R3} {L r : ℝ}

-- Divergence theorem.
lemma transport_ibp (hm : ContDiff ℝ 1 m) (hc : HasCompactSupport m) (hY : ContDiff ℝ 1 Y) :
    IntEq volume (fun y => fderiv ℝ m y (Y y) + coordDivergence Y y • m y) 0 := by
  let B (i) : V 3 𝕜 →L[ℝ] R3 →L[ℝ] V 3 𝕜 :=
    ((ContinuousLinearMap.lsmul ℝ ℝ).comp (EuclideanSpace.proj i)).flip
  have hd : ∀ y ∈ tsupport m, ContDiffAt ℝ 1 Y y := fun _ _ => hY.contDiffAt
  have hp i : IntEq volume (fun y => B i (partialDeriv i m y)
    (Y y) + B i (m y) (partialDeriv i Y y)) 0 := by
    have h₁ := integrable_pair_partialDeriv_left (B i) hm hc hd i
    have h₂ := integrable_pair_partialDeriv_right (B i) hm hc hd i
    exact ⟨h₁.add h₂, by rw [integral_add h₁ h₂,
      integral_pair_partialDeriv _ hm hc hd, neg_add_cancel]⟩
  have h := IntEq.sum hp
  rw [Finset.sum_const_zero] at h
  exact h.congr fun y => by
    rw [Finset.sum_add_distrib, fderiv_eq_sum_partialDeriv, coordDivergence, Finset.sum_smul]; rfl

-- Compare Y at the source to v at the observer.
lemma direction_comm [RieszTheory] {κ : ℝ → R3 → V 3 𝕜 →L[ℝ] V 3 𝕜} {s C}
    (h : RieszBound s C κ) (hm : ContDiff ℝ 1 m) (hY : ContDiff ℝ 1 Y)
    (hc : 0 < L ∨ HasCompactSupport m) (hr : 0 < r) (x v) :
    let K := kernelTail κ L r
    IntEq volume (lerayComm K m (fun y => fderiv ℝ m y (Y y)) Y x v)
      (fderiv ℝ (kconv K m) x v) := by
  intro K
  have hs : ContDiff ℝ 1 K := (h.tail_smooth ..).of_le (by decide)
  have hd : IntEq volume (fun y => kd K (x - y) (m y)) (fderiv ℝ (kconv K m) x) := by
    rw [kd_tail h, (h.fderiv_tail_conv hm.continuous hc hr).2]
    exact ⟨h.kd.tail_int hm.continuous hc hr x, rfl⟩
  have hv : IntEq volume (fun y => fderiv ℝ K (x - y) v (m y)) (fderiv ℝ (kconv K m) x v) :=
    hd.map ((ContinuousLinearMap.apply ℝ _) v)
  -- Add zero by a divergence.
  let f y := (K ∘ (x - ·)) y (m y)
  have hf : ContDiff ℝ 1 f := (hs.comp (contDiff_const.sub contDiff_id)).clm_apply hm
  have ht : HasCompactSupport f := by
    rcases (kernel_tails h hm.continuous hc hr x).compact with hc | hc
    · exact (hc.comp_homeomorph (.subLeft x)).mono
        fun y hy (he : K (x - y) = 0) => hy (by simp [f, he])
    · exact hc.mono fun y hy he => hy (by simp [f, he])
  have hi := (transport_ibp hf ht hY).add hv
  rw [zero_add] at hi
  refine hi.congr fun y => ?_
  have hh := (hs.differentiable one_ne_zero _).hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_sub x)
  dsimp only [id] at hh
  unfold f
  rw [lerayComm,
    fderiv_clm_apply hh.differentiableAt (hm.differentiable one_ne_zero y), hh.fderiv]
  simp only [map_add, map_smul, map_sub, sub_apply, Function.comp_apply,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, neg_apply]
  abel

variable [KernelTheory]

lemma leray_grad {g : R3 → 𝕜} (hg : ContDiff ℝ 1 g)
    (hc : 0 < L ∨ HasCompactSupport g) (hr : 0 < r) (x) :
    IntEq volume (fun y => kernelTail lerayKernel L r (x - y) (grad g y)) 0 := by
  have hd := (contDiff_grad hg (show (0 : ℕ∞ω) + 1 ≤ 1 by simp)).continuous
  have hcg := hc.imp_right (hasCompactSupport_diffOp (hf := ·) grad_op)
  have he := bsKernel_bound.split_conv (K := bsKernel) zero_lt_one hd hcg hr
  rw [← biotSavart_eq_conv, ← biotSavart_eq_conv,
    biotSavart_grad hg hc, biotSavart_grad hg (.inl hr), zero_add] at he
  refine ⟨lerayKernel_bound.tail_int hd hcg hr x, ?_⟩
  change kconv _ _ _ = 0
  rw [← curl_biotSavart_tail hd hcg hr, ← he, curl_op.zero]
  rfl

lemma direction_cartan (hm : ContDiff ℝ 1 m) (hY : ContDiff ℝ 1 Y)
    (hc : 0 < L ∨ HasCompactSupport m) (hr : 0 < r) (x v) :
    let K := kernelTail (lerayKernel (𝕜 := 𝕜)) L r
    IntEq volume (lerayComm K m (cartanTerm m Y) Y x v)
      (fderiv ℝ (kconv K m) x v) := by
  let g y := dot (m y) (ofRealVec 𝕜 (Y y))
  have hz y (hy : m y = 0) : g y = 0 := by simp [g, hy]
  have hg : ContDiff ℝ 1 g := contDiff_dot hm ((ofRealVec 𝕜).contDiff.comp hY)
  have hcarta y : cartanTerm m Y y = fderiv ℝ m y (Y y) - grad g y := by
    have hv := hY.differentiable one_ne_zero y
    unfold g
    rw [cartanTerm, grad_dot (hm.differentiable one_ne_zero y)
        (show DifferentiableAt ℝ (fun z => ofRealVec 𝕜 (Y z)) y from
          (ofRealVec 𝕜).differentiableAt.comp y hv),
      cross_curl, jacobian_ofReal, ← sub_sub]
    congr 1
    ext i
    rw [transp_apply, jacobian_unitVec, partialDeriv_clm i _ hv]
  have hi := (direction_comm lerayKernel_bound hm hY hc hr x v).sub
    (leray_grad hg (hc.imp_right (·.mono (fun y => mt (hz y)))) hr x)
  rw [sub_zero] at hi
  exact hi.congr fun y => by
    rw [lerayComm, hcarta, lerayComm, sub_add_eq_add_sub, map_sub, sub_add_eq_add_sub]

lemma biotSavart_dv (hm : ContDiff ℝ 1 m) (hc : 0 < L ∨ HasCompactSupport m) (x v) :
    fderiv ℝ (biotSavart L m) x v = biotSavart L (fun y => fderiv ℝ m y v) x := by
  rw [biotSavart_eq_conv, biotSavart_eq_conv]
  exact pos_deriv (bsKernel_bound.locallyIntegrable zero_lt_one L) hm
    (hc.imp_left bsKernel_bound.hasCompactSupport) x v

lemma direction_cross (hm : ContDiff ℝ 1 m) (hd : coordDivergence m = 0)
    (hc : 0 < L ∨ HasCompactSupport m) (hr : 0 < r) (x v) :
    fderiv ℝ (biotSavart L m - biotSavart r m) x v =
      kconv (kernelTail lerayKernel L r) (fun y => cross (m y) (ofRealVec 𝕜 v)) x := by
  let f y := cross (m y) (ofRealVec 𝕜 v)
  have hf : ContDiff ℝ 1 f := contDiff_cross hm contDiff_const
  have ht : Function.support f ⊆ Function.support m :=
    fun y hy he => hy (by simp [f, he])
  have he : curl f = fun y => fderiv ℝ m y v := by
    funext y
    rw [curl_cross_const (hm.differentiable one_ne_zero y), jacobian_ofReal, hd,
      Pi.zero_apply, zero_smul, sub_zero]
  have hs {L} (h : 0 < L ∨ HasCompactSupport m) : DifferentiableAt ℝ (biotSavart L m) x :=
    (contDiff_biotSavart (k := 1) hm h).differentiable (by simp) x
  rw [fderiv_sub (hs hc) (hs (.inl hr)), sub_apply,
    biotSavart_dv hm hc, biotSavart_dv hm (.inl hr), ← he,
    biotSavart_tail_curl hf (hc.imp_right (·.mono ht)) hr, Pi.add_apply, add_sub_cancel_left]

end

/-!
## Directional estimates

Split at the smaller of the input length and the truncation length.

* The near piece is a positive-order potential, estimated using
  vorticity or its directional derivative.
* For the far piece we pass to the impulse with the Leray kernel.
  In the directional estimate, insertion of an auxiliary field supplies a
  commutator gain, canceling the derivative loss; see `comm_log`.
  We verify support in the expected annulus. We conclude
  with an order-zero integral and logarithmic cost.
-/

section Commutator
variable {𝕜 : Type} [RCLike 𝕜]
  {K : ℝ → R3 → V 3 𝕜 →L[ℝ] V 3 𝕜}
  {m a : R3 → V 3 𝕜} {Y : R3 → R3} {C L D r t A M N : ℝ} {x v : R3}

attribute [local instance] shell kernel

lemma comm_log (h : RieszBound 0 C K)
    (ht : Split L r t) (hsees : SeesAtMost L D m x) (hD : r ≤ D)
    (hz : ∀ y, y ∉ tsupport m → a y = 0)
    (hA0 : 0 ≤ A) (hN0 : 0 ≤ N)
    (hM : ∀ y ∈ closedBall x D, ‖m y‖ ≤ M)
    (hA : ∀ y ∈ closedBall x D ∩ tsupport m,
      ‖v - Y y‖ ≤ A * dist x y ∧ |coordDivergence Y y| ≤ A)
    (hN : ∀ y ∈ closedBall x D ∩ tsupport m, ‖a y‖ ≤ N) :
    ‖∫ y, lerayComm (kernelTail K L t) m a Y x v y‖ ≤
      singularC 3 C * ((1 + Real.log (D / r)) * (A * M + N)) := by
  have hm := (norm_nonneg _).trans (hM x (mem_closedBall_self (ht.rpos.le.trans hD)))
  have hw := (major_log ht.rpos hD x).mul (show 0 ≤ 256 * C ^ 2 * (A * M + N) by positivity)
  refine (hw.bound_on x ?_).trans ?_
  · intro y hne hcomm
    -- Interaction must be in both supports, hence in the annulus.
    have hy : y ∈ tsupport m := by
      by_contra he
      exact hcomm (by simp [lerayComm, image_eq_zero_of_notMem_tsupport he, hz y he])
    have hk : x - y ∈ tsupport (kernelTail K L t) := by
      by_contra he
      exact hcomm (by simp [lerayComm, image_eq_zero_of_notMem_tsupport he,
        fderiv_of_notMem_tsupport _ he])
    have ha := ht.annulus h hsees hy hk
    rw [weight_mem ha, lerayComm, fderiv_tail h]
    obtain ⟨hv, hdiv⟩ := hA y ⟨ha.1, hy⟩
    -- `hv` cancels the extra singularity from differentiating.
    pay [hv, hdiv, hM y ha.1, hN y ⟨ha.1, hy⟩, h.one_le, dist_pos.mpr hne,
      tail_size h L t (x - y), tail_size h.fderiv L t (x - y)]
  · unfold singularC
    pay [h.one_le, shellC_pos (d := 3), log_good ht.rpos hD, hm, hA0, hN0]

end Commutator

section
variable {𝕜 : Type} [RCLike 𝕜] {m : R3 → V 3 𝕜} {Y : R3 → R3}
  {L r t W : ℝ} {x : R3}

lemma cartan_zero {y} (hy : y ∉ tsupport m) : cartanTerm m Y y = 0 := by
  have hc : curl m y = 0 := image_eq_zero_of_notMem_tsupport
    fun h => hy (curl_op.tsupport_subset h)
  ext; simp [cartanTerm, hc, image_eq_zero_of_notMem_tsupport hy]

lemma biotSavart_close [KernelTheory] (ht : Split L r t)
    (hW : ∀ y ∈ closedBall x r, ‖m y‖ ≤ W) :
    ‖biotSavart t m x‖ ≤ directionC * (r * W) := by
  refine (norm_biotSavart_seen ht.rpos (.inl ⟨ht.pos, by linarith [ht.le, ht.pos]⟩) hW).trans ?_
  unfold directionC singularC
  pay [newtonKernel_bound.one_le, shellC_pos (d := 3), ht.rpos,
    hW x (mem_closedBall_self ht.rpos.le)]

end

/-!
## Constructing a compact impulse

Given a compact potential `u` of `f` from the Bogovskii theory, use

    bs b f + newtonErrorOp b u = u + grad (newton b (divg u)).

The right side gives the curl identity. On the left, both kernels
are supported in the ball of radius b; we have log derivative bounds
for the first term, Gevrey control for the second.
-/

section
variable {𝕜 : Type} [RCLike 𝕜]

lemma curl_grad_low {v : R3 → 𝕜} (hv : ContDiff ℝ 1 v) (hg : ContDiff ℝ 1 (grad v)) :
    curl (grad v) = 0 := by
  have h : ContDiff ℝ 2 v := by
    rw [← one_add_one_eq_two, contDiff_succ_iff_fderiv_apply]
    refine ⟨hv.differentiable one_ne_zero, by simp, fun x => ?_⟩
    simp_rw [← dot_grad]
    exact contDiff_dot hg contDiff_const
  exact funext fun _ => curl_grad h.contDiffAt

variable [KernelTheory] {u f : R3 → V 3 𝕜} {b : ℝ} {c : R3}

lemma field_curl (hb : 0 < b) (hu : ContDiff ℝ 1 u) (he : curl u = f)
    (hm : ContDiff ℝ 1 (biotSavart b f + newtonErrorOp b u)) :
    curl (biotSavart b f + newtonErrorOp b u) = f := by
  have eq : grad (newtonianPotential b (coordDivergence u)) =
    biotSavart b f + newtonErrorOp b u - u := by
    rw [← he, biotSavart_curl hu (.inl hb), curl_biotSavart hu
      (.inl hb), sub_add_cancel, add_sub_cancel_left]
  have hd := (contDiff_coordDivergence hu (k := 0) (by simp)).continuous
  have hc := curl_grad_low (newtonianPotential_gain hd (.inl hb)).1 (by rw [eq]; exact hm.sub hu)
  rw [eq] at hc
  refine Eq.trans ?_ he
  funext x
  rw [← sub_eq_zero, ← curl_op.sub (hm.differentiable one_ne_zero x)
    (hu.differentiable one_ne_zero x)]
  exact congrFun hc x

lemma field_support (hb : 0 < b) (hu : Continuous u)
    (hs : Function.support f ⊆ closedBall c b) (ht : Function.support u ⊆ closedBall c b) :
    tsupport (biotSavart b f + newtonErrorOp b u) ⊆ closedBall c (2 * b) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall]
  by_contra! he
  have hd : Disjoint (closedBall x (3 * b / 8)) (closedBall c b) :=
    closedBall_disjoint_closedBall (by linarith)
  apply hx
  rw [Pi.add_apply, biotSavart_vanish hb (fun _ hy =>
    not_ne_iff.mp (fun h => hd.notMem_of_mem_left hy (hs h))), zero_add]
  simpa using (newtonErrorOp_jetNorm hu hb x 0 (fun _ hy =>
    norm_le_zero_iff.mpr (not_ne_iff.mp (fun h => hd.notMem_of_mem_left hy (ht h))))).norm_le

end

lemma impulse [KernelTheory] : 0 < impulseC ∧ HasImpulse impulseC := by
  apply Classical.epsilon_spec (p := fun C => 0 < C ∧ HasImpulse C)
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop newtonC,
    eventually_ge_atTop (2 * newtonC ^ 2 * Bog.totalCost),
    eventually_ge_atTop (2 * shellC 3 * newtonC),
    eventually_ge_atTop (2 * singularC 3 newtonC)] with C hrad herr hbs hlog
  refine ⟨newtonC_pos.trans_le hrad, ?_⟩
  intro 𝕜 _ c b hb f hf hd hs A hA

  let u := bogCurl c b f
  have hbogo := Bog.bogCurl_est 𝕜 c hb
  have hu : ContDiff ℝ 1 u := hbogo.global (by decide) hf
  have he : curl u = f := Bog.curl_bogCurl_solution hb hf hs hd
  have hj x k : JetBoundAt k 2 (b / newtonC) (newtonErrorOp b u) x
      (newtonC * (Bog.totalCost * b * A)) :=
    newtonErrorOp_jetNorm hu.continuous hb x k fun y _ =>
      hbogo.norm_le hf.continuous.continuousOn (fun z _ => hA z) y trivial

  have h₁ : ContDiff ℝ 1 (biotSavart b f) := contDiff_biotSavart (k := 1) hf (.inl hb)
  have h₂ : ContDiff ℝ 1 (newtonErrorOp b u) :=
    (smooth_newtonErrorOp hu.continuous b).of_le (by decide)
  have hc := newtonKernel_bound.one_le
  have ha := (norm_nonneg _).trans (hA c)

  refine ⟨biotSavart b f + newtonErrorOp b u,
    field_support hb hu.continuous hs (Bog.support_bogCurl hb hs),
    h₁.add h₂, field_curl hb hu he (h₁.add h₂), ?_, ?_, ?_⟩
  · intro x
    rw [Pi.add_apply]
    pay [norm_biotSavart_local (x := x) hb (fun y _ => hA y), (hj x 0).norm_le, hc, ha, hb, hbs, herr,
      Bog.totalCost_pos]
  · intro r hr hrb B hB x
    rw [fderiv_add (h₁.differentiable one_ne_zero x) (h₂.differentiable one_ne_zero x)]
    pay [biotSavart_log_deriv (x := x) (hf.differentiable one_ne_zero) (.self hb) hr hrb hA hB,
      (hj x 1).fderiv_le (div_pos hb newtonC_pos) le_rfl,
      Real.log_nonneg ((one_le_div hr).mpr hrb), hr, hc, ha, hb, hB c, herr, hlog,
      Bog.totalCost_pos]
  · intro k x _
    rw [add_sub_cancel_left]
    exact ((hj x k).shrink (by pay [hb, hc, hrad])).weaken (by pay [hc, ha, hb, herr, hrad])

/-! ## Assembly -/

public theorem _root_.OAI.Analysis.PotentialTheory.BiotSavart.impulseTheory
    [KernelTheory] : ImpulseTheory where
  toKernelTheory := inferInstance
  impulseC_pos := impulse.1
  directionC_pos := singular_pos newtonC_pos
  exists_impulse := impulse.2
  fderiv_biotSavart_tail_cross hw hd _ hc _ hr := direction_cross hw hd hc hr
  fderiv_tail_cartan hm _ hY _ hc _ hr x v :=
    let h := direction_cartan hm hY hc hr x v
    ⟨h.int, h.eq.symm⟩
  biotSavart_curl_value hm L D r x hs hr hD M hM W hW := by
    obtain ⟨t, ht⟩ := exists_split L hr
    rw [biotSavart_tail_curl hm (sees_compact hs) ht.pos, Pi.add_apply, add_comm _ (r * W), mul_add]
    refine (norm_add_le ..).trans (add_le_add (biotSavart_close ht hW)
      ((log_tail lerayKernel_bound ht hm.continuous hD hs hM 0).norm_le.trans ?_))
    unfold directionC singularC
    pay [newtonKernel_bound.one_le, shellC_pos (d := 3), log_good hr hD,
      hM x (mem_closedBall_self (hr.le.trans hD))]
  biotSavart_curl_direction hm hw Y hY L D r x hsees hr hD M hM v W hW A N hA0 hN0 hA hN := by
    obtain ⟨t, ht⟩ := exists_split L hr
    have hc := sees_compact hsees
    have h₁ := (contDiff_biotSavart (k := 1) hw (.inl ht.pos)).differentiable (by simp) x
    have h₂ := (kernel_tails lerayKernel_bound hm.continuous hc ht.pos x).smooth_conv
    rw [biotSavart_tail_curl hm hc ht.pos, fderiv_add h₁ (h₂.differentiableAt (by simp)),
      add_apply, biotSavart_dv hw (.inl ht.pos), add_comm _ (r * W), mul_add]
    refine (norm_add_le ..).trans (add_le_add (biotSavart_close ht hW) ?_)
    rcases hN with hN | hN
    · rw [← (direction_comm lerayKernel_bound hm hY hc ht.pos x v).eq]
      exact comm_log lerayKernel_bound ht hsees hD
        (fun _ hy => by rw [fderiv_of_notMem_tsupport _ hy]; rfl) hA0 hN0 hM hA hN
    · rw [← (direction_cartan hm hY hc ht.pos x v).eq]
      exact comm_log lerayKernel_bound ht hsees hD (fun _ => cartan_zero) hA0 hN0 hM hA hN

end BiotSavart.KernelProof

end

end OAI.Analysis.PotentialTheory
