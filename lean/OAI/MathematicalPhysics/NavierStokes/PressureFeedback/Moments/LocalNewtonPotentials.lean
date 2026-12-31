module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentAndSupportConstructions
public import OAI.Analysis.AsymptoticField.JetScale
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
public import OAI.Analysis.AsymptoticField.Glue

/-!
# Local Newton potentials

Paper III RI.k2. Smooth tail `w` of the Newton kernel. Its gradient yields
the local inverse `grad N`. Its Laplacian doubles as our mean-value bump.
Arguments by testing on regular compact data; no spherical integrals.
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Moments
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

open Filter Metric
open scoped Topology

theorem kernelJet [NearlyInternal.ColKernelTheory] {s K}
    (h : NearlyInternal.IsCKernel s K) {x} (hx : x ≠ 0) :
    JetBound (steps ‖x‖) (NearlyInternal.cKernel K) x (‖x‖ ^ (s - 3)) := by
  have hx' : ({0} : Set AsymptoticVector3)ᶜ ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
  refine ⟨h.regOn.regAt hx', fun vs hvs => ?_⟩
  induction vs generalizing s K with
  | nil => exact h.bound hx
  | cons v vs ih =>
    rw [cds_cons, show s - 3 = 1 + ((s - 1) - 3) by ring,
      Real.rpow_add (norm_pos_iff.mpr hx), Real.rpow_one]
    refine (norm_dirDerivWithin_le_of_asymptoticUnitVec ?_ v).trans
      (mul_le_mul_of_nonneg_right (hvs v (by simp)) (by positivity))
    intro i
    have he : dirDerivWithin univ (asymptoticUnitVec i)
      (NearlyInternal.cKernel K) =ᶠ[𝓝 x] NearlyInternal.cKernel (partialDeriv i K) :=
      eventually_of_mem hx' fun _ => h.cd i
    change ‖cds univ ([asymptoticUnitVec i] ++ vs) (NearlyInternal.cKernel K) x‖ ≤ _
    rw [(h.regOn.regAt hx').cds_perm List.perm_append_comm, cds_append, cds_singleton,
      cds_congr_nhds he]
    exact ih (h.partialDeriv i) fun a ha => hvs a (List.mem_cons_of_mem _ ha)

omit [Scale] in
theorem steps_sub {X : Type} [Norm X] {A B : ℝ} (h : A ≤ B) :
    (steps A : Set X) ⊆ steps B := fun _ hx => le_trans hx h

theorem jet_partial {r A : ℝ} (hr : 0 < r) {w : AsymptoticVector3 → 𝓡} {x}
    (hw : JetBound (steps r) w x A) (i) : JetBound (steps r)
      (dirDerivWithin univ (asymptoticUnitVec i) w) x (A * r⁻¹) := by
  simpa only [norm_asymptoticUnitVec, one_mul,
    div_eq_mul_inv] using hw.map.dirDerivWithin_ball hr (asymptoticUnitVec i)

/-- Smooth extension of the *negative* kernel. -/
structure Tail (r : ℝ) (w : AsymptoticVector3 → 𝓡) : Prop where
  pos : 0 < r
  reg : Regular w
  jet (x) : JetBound (steps r) w x r⁻¹
  far {x} (hx : r < ‖x‖) : w x = -NearlyInternal.cKernel (newtonKernel 0) x

/-- Fill a puncture. On the exterior the fee passes through the mask. -/
private theorem fill {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {Y₀ : ℕ → Type} [Model Y Y₀] [ModelVectorSpace Y Y₀]
    {o : AsymptoticVector3} {f : AsymptoticVector3 → Y} (hf : RegularOn f {o}ᶜ) {r : ℝ} (hr : 0 < r) :
    ∃ w, Regular w ∧
      (∀ x, r < ‖x - o‖ → w =ᶠ[𝓝 x] f) ∧
      ∀ x {B}, 0 ≤ B → (r ≤ ‖x - o‖ → JetBound (steps r) f x B) → JetBound (steps r) w x B := by
  obtain ⟨χ, hc⟩ := exists_ballMask o hr
  let w x := (1 - χ x) • f x
  have hw : EqOn w (fun _ => 0) (ball o r) := fun x hx => by
    simp [w, hc.near (mem_ball_iff_norm.mp hx)]
  refine ⟨w, ?_, ?_, ?_⟩
  · have hu := ((RegularOn.const 1).sub (hc.reg.mono (subset_univ _))).smul hf
    change RegularOn w _ at hu
    apply (hu.union ((RegularOn.const 0).congr hw) (.compl_singleton _) (.ball ..)).mono
    intro x _
    rcases eq_or_ne x o with rfl | hx
    · exact Or.inr (mem_ball_self hr)
    · exact Or.inl hx
  · intro x hx
    filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
      (lt_mem_nhds hx)] with y hy
    simp [w, hc.zero y hy]
  · intro x B hb hi
    rcases lt_or_ge ‖x - o‖ r with hx | hx
    · exact ((JetBound.const 0).mono (by simpa using hb)).congr
        (hw.eventuallyEq_of_mem (isOpen_ball.mem_nhds (by simpa [dist_eq_norm])))
    · exact (((JetBound.const 1).sub (hc.jetNorm x)).smul (hi hx)).mono (by simp)

theorem fill_hole {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {Y₀ : ℕ → Type} [Model Y Y₀] [ModelVectorSpace Y Y₀]
    {o : AsymptoticVector3} {f : AsymptoticVector3 → Y} (hf : RegularOn f {o}ᶜ) {R : ℝ} (hR : 0 < R) :
    ∃ g, Regular g ∧ ∀ x, R ≤ ‖x - o‖ → g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hr'⟩ := exists_between hR
  obtain ⟨w, hw, he, -⟩ := fill hf hr
  exact ⟨w, hw, fun x hx => he x (hr'.trans_le hx)⟩

/-- Extend a kernel through a smooth cutoff at the origin. Only jets
already available at or beyond the cutoff radius are charged. -/
theorem cut_origin {r B : ℝ} (hr : 0 < r) (hb : 0 ≤ B) {f : AsymptoticVector3 → 𝓡}
    (hf : RegularOn f {0}ᶜ) (hj : ∀ x, r ≤ ‖x‖ → JetBound (steps r) f x B) :
    ∃ w, Regular w ∧ (∀ x, JetBound (steps r) w x B) ∧ (∀ x, r < ‖x‖ → w x = f x) := by
  obtain ⟨w, hw, he, hk⟩ := fill hf hr
  simp only [sub_zero] at he hk
  exact ⟨w, hw, fun x => hk x hb (hj x), fun x hx => (he x hx).self_of_nhds⟩

theorem tail_exists [NearlyInternal.ColKernelTheory] {r : ℝ} (hr : 0 < r) : ∃ w, Tail r w := by
  obtain ⟨w, hw, hj, hs⟩ := cut_origin hr
    (inv_nonneg.mpr hr.le) NearlyInternal.newtonianPotential_isCKernel.regOn.neg (by
    intro x hx
    have h := kernelJet NearlyInternal.newtonianPotential_isCKernel (norm_pos_iff.mp (hr.trans_le hx))
    rw [show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one] at h
    exact (h.neg.mono_set (steps_sub hx)).mono (inv_anti₀ hr hx))
  exact ⟨w, hr, hw, hj, fun {x} => hs x⟩

/-! Smooth parts of the solvers: applying a regular kernel. -/

structure Source {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] (f : AsymptoticVector3 → Y) : Prop where
  reg : Regular f
  bounded : BoundedSupport f

namespace Source

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] {f : AsymptoticVector3 → 𝓡} {g : AsymptoticVector3 → Y}

theorem space (hg : Source g) : Spaceable g := ⟨hg.reg.ni, hg.bounded⟩

theorem deriv [ModelVectorSpace Y Y₀] (hg : Source g) (v) : Source (dirDerivWithin univ v g) :=
  ⟨hg.reg.cd uniqueDiffOn_univ v, hg.bounded.cd v⟩

variable [ModelVectorSpace Y Y₀]
theorem smul (hf : Source f) (hg : Regular g) : Source (fun x => f x • g x) where
  reg := hf.reg.smul hg
  bounded := hf.bounded.of_support fun _ h => by rw [h, zero_smul]

theorem weight (hf : Source f) (hg : Regular g) : Spaceable (fun x => f x • g x) :=
  (hf.smul hg).space

variable {K : AsymptoticVector3 → AsymptoticVector3 → Y}

theorem apply_kernel (hf : Source f)
    (hk : Regular (fun p : AsymptoticVector3 × AsymptoticVector3 => K p.1 p.2)) :
    Regular (fun y => spaceIntegral (fun x => f x • K y x)) ∧
    ∀ y v, dirDerivWithin univ v (fun z => spaceIntegral (fun x => f x • K z x)) y =
      spaceIntegral (fun x => f x • dirDerivWithin univ v (fun z => K z x) y) := by
  have hm : RegularOn (fun p : AsymptoticVector3 ×
    AsymptoticVector3 => f p.2 • K p.1 p.2) (univ ×ˢ univ) :=
    (hf.reg.after (by fun_prop)).smul (hk.mono (subset_univ _))
  have hb : UniformSupportOn
    (fun p : AsymptoticVector3 × AsymptoticVector3 => f p.2 • K p.1 p.2) univ :=
    hf.bounded.imp fun _ h _ _ x hx => by simp only [h x hx, zero_smul]
  refine ⟨RegOn.spaceIntegral_open hm hb isOpen_univ, fun y v => ?_⟩
  refine (RegOn.cds_spaceIntegral_open (f := fun z x => f x • K z x)
    hm hb isOpen_univ (mem_univ y) [v]).trans ?_
  congr 1; funext x
  exact dirDerivWithin_smul_post ..

end Source

namespace Tail

variable {f w : AsymptoticVector3 → 𝓡}

def trim (w f : AsymptoticVector3 → 𝓡)
    (y : AsymptoticVector3) := spaceIntegral fun x => f x • w (y - x)

theorem trim_regular (hw : Regular w) (hf : Source f) : Regular (trim w f) :=
  (hf.apply_kernel (K := fun y x => w (y - x)) (hw.after (by fun_prop))).1

theorem trim_d (hw : Regular w) (hf : Source f) (v) :
    dirDerivWithin univ v (trim w f) = trim (dirDerivWithin univ v w) f := by
  funext y
  refine ((hf.apply_kernel (K := fun y x => w (y - x)) (hw.after (by fun_prop))).2 y v).trans ?_
  simp only [trim, sub_eq_add_neg, dirDerivWithin_comp_add_right]

theorem trim_flip (hw : Regular w) (hf : Source f) (v) :
    trim w (dirDerivWithin univ v f) = trim (dirDerivWithin univ v w) f := by
  funext y
  let g x := w (y - x)
  have hg : Regular g := hw.after (by fun_prop)
  change spaceIntegral (fun x => dirDerivWithin univ v f x • g x) = _
  rw [← neg_neg (spaceIntegral _), ← spaceIntegral_smul_dirDerivWithin hf.reg hg (.inl hf.bounded),
    ← spaceIntegral_neg (hf.weight (hg.cd uniqueDiffOn_univ v))]
  unfold trim
  congr 1; funext x
  rw [← smul_neg]
  congr 1
  rw [neg_eq_iff_eq_neg]
  simpa [g, sub_eq_add_neg] using dirDerivWithin_on_affine w y (-1) x v

theorem trim_clap (hw : Regular w) (hf : Source f) (y) :
    clap univ (trim w f) y = trim (clap univ w) f y := by
  have hd := hw.cd uniqueDiffOn_univ
  unfold clap
  simp_rw [trim_d hw hf, trim_d (hd _) hf, trim, Finset.smul_sum]
  exact (spaceIntegral_sum fun _ _ => hf.weight (((hd _).cd uniqueDiffOn_univ _).after
    (by fun_prop))).symm

theorem clap_trim (hw : Regular w) (hf : Source f) (y) :
    trim w (clap univ f) y = trim (clap univ w) f y := by
  rw [← trim_clap hw hf]
  unfold clap
  have this (v) : dirDerivWithin univ v (dirDerivWithin univ v (trim w f)) =
    trim w (dirDerivWithin univ v (dirDerivWithin univ v f)) := by
    rw [trim_d hw hf, ← trim_flip hw hf, trim_d hw (hf.deriv v), ← trim_flip hw (hf.deriv v)]
  simp_rw [this, trim, Finset.sum_smul]
  exact spaceIntegral_sum fun _ _ => ((hf.deriv _).deriv _).weight (hw.after (by fun_prop))

def potential (w f : AsymptoticVector3 → 𝓡) (y) := NearlyInternal.cNewton f y + trim w f y

def pair (w : AsymptoticVector3 → 𝓡) : GermPair where
  smooth := cgrad univ w
  bump := clap univ w

variable {r : ℝ} [NearlyInternal.ColKernelTheory]

theorem newton_regular (hf : Source f) : Regular (NearlyInternal.cNewton f) :=
    NearlyInternal.cNewton_op.reg hf.reg hf.bounded

theorem preg (h : Tail r w) (hf : Source f) : Regular (potential w f) :=
  (newton_regular hf).add (trim_regular h.reg hf)

theorem grad (h : Tail r w) (hf : Source f) :
    cgrad univ (potential w f) = (pair w).solve f := by
  funext y
  have hc := h.reg.cgrad uniqueDiffOn_univ
  unfold potential
  rw [((newton_regular hf).regAt univ_mem).cgrad_add ((trim_regular h.reg hf).regAt univ_mem)]
  refine congrArg₂ (· + ·) ?_ ?_
  · funext i
    exact congrFun (NearlyInternal.dirDerivWithin_cNewton hf.reg hf.bounded i) y
  · funext i
    unfold cgrad
    rw [trim_d h.reg hf]
    exact spaceIntegral_clm
      (hf.weight (hc.after (f := (y - ·)) (by fun_prop))) (ContinuousLinearMap.proj i)

theorem lap (h : Tail r w) (hf : Source f) (y) :
    clap univ (potential w f) y = -f y + trim (pair w).bump f y := by
  unfold potential
  rw [((newton_regular hf).regAt univ_mem).clap_add ((trim_regular h.reg hf).regAt univ_mem),
    NearlyInternal.clap_cNewton hf.reg hf.bounded, trim_clap h.reg hf]
  rfl

/-- Locality at the same radius as the cutoff. -/
theorem germ (h : Tail r w) (hf : Source f)
    {y : AsymptoticVector3} (hv : ∀ x, ‖y - x‖ ≤ r → f x = 0) :
    potential w f =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [closedBall_mem_nhds y h.pos] with z hz
  rw [mem_closedBall, dist_comm, dist_eq_norm] at hz
  have tri {x} (hx : ‖z - x‖ ≤ r) : f x = 0 := hv x (um_trans hz hx)
  have ho : z ∉ tsupport f :=
    notMem_tsupport_iff_eventuallyEq.mpr (eventually_of_mem (closedBall_mem_nhds z h.pos)
      fun x hx => tri (by rw [← dist_eq_norm, dist_comm]; exact hx))
  unfold potential NearlyInternal.cNewton trim
  rw [NearlyInternal.newtonianPotential_isCKernel.conv_off
    (by norm_num) hf.reg.ni hf.bounded ho, add_eq_zero_iff_eq_neg,
    ← spaceIntegral_neg (hf.weight (h.reg.after (by fun_prop)))]
  congr 1
  funext x
  rcases le_or_gt ‖z - x‖ r with hx | hx
  · rw [tri hx]
    simp
  · rw [h.far hx, smul_neg, neg_neg, smul_eq_mul, smul_eq_mul, mul_comm]

theorem action (h : Tail r w) (hf : Source f) {B : ℝ} (hr : r ≤ B⁻¹) :
    (pair w).Action B f := by
  have ha (y) := (h.preg hf).regAt (x := y) univ_mem
  constructor
  all_goals rw [← h.grad hf]
  · exact (h.preg hf).cgrad uniqueDiffOn_univ
  · intro y hv
    rw [cgrad_congr (h.germ hf (y := y) fun x hx => hv x (hx.trans hr)), cgrad_const]
  · intro y
    rw [(ha y).cdiv_cgrad, h.lap hf, neg_add, neg_neg]
    rfl
  · intro y
    ext i j
    simp only [Matrix.transpose_apply, jacobianWithin, Matrix.of_apply, (ha y).dirDerivWithin_cgrad]
    exact (ha y).dirDerivWithin_comm ..

omit [NearlyInternal.ColKernelTheory] in
theorem regular_bump (h : Tail r w) : Regular (pair w).bump := h.reg.clap uniqueDiffOn_univ

/-- Support proof by testing. -/
theorem far_bump (h : Tail r w) (y) (hy : r < ‖y‖) : (pair w).bump y = 0 := by
  let g x := (pair w).bump (y - x)
  have hg : Regular g := h.regular_bump.after (by fun_prop)
  obtain ⟨χ, hc⟩ := exists_ballMask (0 : AsymptoticVector3) h.pos
  let f x := χ x * g x
  have hv (x) (hx : r < ‖x‖) : f x = 0 := mul_eq_zero_of_left (hc.vanishes hx) _
  have hf : Source f := ⟨hc.reg.mul hg, r, hv⟩

  have hz (x) (hx : ‖y - x‖ ≤ r) : f x = 0 :=
    hv x (lt_of_not_ge fun hn => hy.not_ge (um_pass hx hn))
  have eq := clap_congr (h.germ hf hz)
  rw [h.lap hf, clap_const, hv y hy, neg_zero, zero_add] at eq
  by_contra hn
  have hpos : 0 < trim (pair w).bump f y := by
    refine spaceIntegral_pos (hf.weight hg) ?_ ⟨0, ?_⟩
    · intro x
      unfold f
      rw [smul_eq_mul, mul_assoc]
      exact mul_nonneg (hc.nonneg _) (mul_self_nonneg _)
    · simpa [smul_eq_mul, f, g, hc.one (y := 0) (by rw [norm_zero]; exact h.pos)] using
        mul_self_pos.mpr hn
  exact hpos.ne' eq

/-- Mean-value rule, local to any slightly larger ball. -/
theorem evaluate (h : Tail r w) {y : AsymptoticVector3} {s} (hs : r < s)
    (hf : RegularOn f (closedBall y s)) (hv : ∀ x ∈ ball y s, clap univ f x = 0) :
    Spaceable (fun x => f x • (pair w).bump (y - x)) ∧ trim (pair w).bump f y = f y := by
  -- Cut and clip to a compact extension.
  obtain ⟨z, hr, hm, hid⟩ := exists_ballClip y (h.pos.trans hs)
  obtain ⟨χ, hc, -, hh, h₁⟩ := exists_ballCut y (h.pos.trans hs)
  have hc' : Source χ :=
    ⟨hc, BoundedSupport.iff_isBounded.mpr (isBounded_closedBall.subset hh)⟩
  let F x := χ x • f (z x)
  have hf' : Source F := hc'.smul (hf.comp hr (fun x _ => hm x))
  have he : EqOn F f (ball y s) := fun x hx => by simp [F, h₁ x hx, hid x hx]
  have hz (x) (hx : ‖y - x‖ ≤ r) : x ∈ ball y s := by
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact hx.trans_lt hs
  have hv' (x) (hx : ‖y - x‖ ≤ r) : clap univ F x = 0 :=
    (clap_congr (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hz x hx)))).trans (hv x (hz x hx))
  have hs' : Source (clap univ F) := ⟨hf'.reg.clap uniqueDiffOn_univ, hf'.bounded.clap _⟩
  have eq := (h.germ hs' hv').self_of_nhds
  rw [potential, NearlyInternal.cNewton_clap hf'.reg hf'.bounded, Pi.neg_apply,
    clap_trim h.reg hf', neg_add_eq_zero, he (mem_ball_self (h.pos.trans hs))] at eq
  -- Bump tests inside the agreement region only.
  have heq x : f x • (pair w).bump (y - x) = F x • (pair w).bump (y - x) := by
    rcases le_or_gt ‖y - x‖ r with hx | hx
    · rw [he (hz x hx)]
    · rw [h.far_bump _ hx, smul_zero, smul_zero]
  simp only [trim, heq]
  exact ⟨hf'.weight (h.regular_bump.after (by fun_prop)), eq.symm⟩

omit [NearlyInternal.ColKernelTheory] in
theorem jet_smooth (h : Tail r w) (x) :
    JetBound (steps r) (pair w).smooth x (r⁻¹ ^ 2) := by
  rw [pow_two]
  refine JetBound.pi (mul_self_nonneg _) fun i => ?_
  exact jet_partial h.pos (h.jet x) i

omit [NearlyInternal.ColKernelTheory] in
theorem jet_bump (h : Tail r w) (x) :
    JetBound (steps r) (pair w).bump x (r⁻¹ ^ 3) := by
  have := h.pos
  rw [pow_succ, pow_two]
  change JetBound _ (clap univ w) _ _
  unfold clap
  exact JetBound.sum (by positivity) fun i _ => jet_partial h.pos (jet_partial h.pos (h.jet x) i) i

/-- For divergence solvers use radius exactly `B⁻¹`. -/
theorem good {B : ℝ} (h : Tail B⁻¹ w) (hb : 1 < B) : (pair w).Good B := by
  have sub : (bill B)⁻¹ ≤ B⁻¹ :=
    inv_anti₀ (one_pos.trans hb) ((pow_one B).symm.le.trans (pow_le_pow_right₀ hb.le (by decide)))
  have cheap (n : ℕ) (hn : n ≤ 1000000000000) : B⁻¹⁻¹ ^ n ≤ bill B := by
    rw [inv_inv]
    exact pow_le_pow_right₀ hb.le hn
  exact
    { reg := h.reg.cgrad uniqueDiffOn_univ
      jet := fun x => ((h.jet_smooth x).mono_set (steps_sub sub)).mono (cheap _ (by decide))
      regular_bump := h.regular_bump
      jet_bump := fun x => ((h.jet_bump x).mono_set (steps_sub sub)).mono (cheap _ (by decide))
      support_bump := h.far_bump
      action := fun _ hf hc => h.action ⟨hf, hc⟩ le_rfl }

end Tail

end PressureFeedback.Moments

end

end OAI.MathematicalPhysics.NavierStokes
