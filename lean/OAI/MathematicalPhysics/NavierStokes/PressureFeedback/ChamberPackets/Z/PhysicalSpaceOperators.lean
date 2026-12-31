module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.BasicCalculusOfQCBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Moves
public import OAI.Analysis.PotentialTheory.BiotSavart.Ball


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Function Filter Metric

namespace PressureFeedback.ChamberPackets.Z

open scoped FastNormed FastVector FastPacket ContDiff Topology

/-!
## Poisson operators and change of frame

Physical-space identities for the potential, its gradient, and the
projection. In particular a polynomial feedback formula when conjugating
by a diffeomorphism.
-/

section Operators

abbrev Op (E : Type) := (R3 → R3) → R3 → E

/-- Scalar potential, `(−Δ)⁻¹ div`. -/
def W : Op ℝ := newtonDiv 0

/-- Gradient of the potential. -/
def H (f : R3 → R3) := grad (W f)

/-- Leray projector. -/
def P : Op R3 := fun f => f + H f

/-- Apply an operator in configuration `X`. -/
def seen {E} (K : Op E) (X f : R3 → R3) : R3 → E := K (f ∘ invFun X) ∘ X

section Test

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Test (f : R3 → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

variable {f g : R3 → E}

theorem Test.diff (h : Test f) : Differentiable ℝ f := h.smooth.differentiable (by simp)
theorem Test.cts (h : Test f) : Continuous f := h.smooth.continuous
theorem Test.one (h : Test f) : ContDiff ℝ 1 f := h.smooth.of_le (by simp)
theorem Test.two (h : Test f) : ContDiff ℝ 2 f := h.smooth.of_le (by norm_cast)

theorem Test.zero : Test (0 : R3 → E) := ⟨contDiff_const, HasCompactSupport.zero⟩
theorem Test.add (hf : Test f) (hg : Test g) : Test (f + g) :=
  ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact⟩
theorem Test.sub (hf : Test f) (hg : Test g) : Test (f - g) :=
  ⟨hf.smooth.sub hg.smooth, hf.compact.sub hg.compact⟩
theorem Test.smul (hf : Test f) (c : ℝ) : Test (c • f) :=
  ⟨hf.smooth.const_smul c, hf.compact.smul_left⟩

theorem Test.ball (hs : ContDiff ℝ ∞ f) {r} (hc : support f ⊆ closedBall 0 r) : Test f :=
  ⟨hs, .of_support_subset_isCompact (isCompact_closedBall ..) hc⟩

theorem Test.push (hf : Test f) {X} (h : Moves X) (t) : Test (f ∘ invFun (X t)) := by
  let e : R3 ≃ₜ R3 := {
    toFun := invFun (X t)
    invFun := X t
    left_inv := h.right t
    right_inv := h.left t
    continuous_toFun := (h.good_inv.smooth t).continuous
    continuous_invFun := (h.good.smooth t).continuous
  }
  exact ⟨hf.smooth.comp (h.good_inv.smooth t), hf.compact.comp_homeomorph e⟩

/-- Properties on test functions. Full homogeneity, allowing a scalar to be
factored out before checking support. -/
structure Acts (K : Op E) : Prop where
  smooth {f : R3 → R3} (hf : Test f) : ContDiff ℝ ∞ (K f)
  add {f g : R3 → R3} (hf : Test f) (hg : Test g) : K (f + g) = K f + K g
  smul (f : R3 → R3) (r : ℝ) : K (r • f) = r • K f

theorem Acts.seen {K : Op E} (h : Acts K) {X} (hx : Moves X) (t) :
    Acts (seen K (X t)) where
  smooth hf := (h.smooth (hf.push hx t)).comp (hx.good.smooth t)
  add hf hg := funext fun x => congrFun (h.add (hf.push hx t) (hg.push hx t)) (X t x)
  smul f r := funext fun x => congrFun (h.smul (f ∘ _) r) (X t x)

variable {K : Op E} {ι : Type}

theorem Acts.zero (h : Acts K) : K 0 = 0 := by simpa using h.smul 0 0

theorem Acts.sub (h : Acts K) {f g : R3 → R3} (hf : Test f) (hg : Test g) :
    K (f - g) = K f - K g :=
  eq_sub_of_add_eq (by rw [← h.add (hf.sub hg) hg, sub_add_cancel])

theorem Acts.sum (h : Acts K) {f : ι → R3 → R3} (u : Finset ι) (hf : ∀ j, Test (f j)) :
    K (∑ j ∈ u, f j) = ∑ j ∈ u, K (f j) := by
  classical
  induction u using Finset.induction with
  | empty => simp [h.zero]
  | insert _ _ hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h.add (hf _) _, ih]
    exact Finset.sum_induction f Test (fun _ _ => Test.add) Test.zero (fun _ _ => hf _)

end Test

variable {f g : R3 → R3}

section

variable [KernelTheory]

theorem ndK : RieszBound 1 newtonC (newtonDivKernel (𝕜 := ℝ)) := newtonDivKernel_bound

theorem acts_W : Acts W where
  smooth h := ndK.contDiff_conv one_pos h.smooth (.inr h.compact)
  add hf hg := ndK.conv_add one_pos hf.cts hg.cts (.inr ⟨hf.compact, hg.compact⟩)
  smul f r := by
    funext x
    simp only [W, newtonDiv, kconv, Pi.smul_apply, map_smul, MeasureTheory.integral_smul]

theorem Test.diff_W (h : Test f) : Differentiable ℝ (W f) :=
  (acts_W.smooth h).differentiable (by simp)

theorem acts_H : Acts H where
  smooth h := contDiff_grad (acts_W.smooth h) (by simp)
  add hf hg := by
    rw [H, acts_W.add hf hg]
    exact funext fun x => grad_op.add (hf.diff_W x) (hg.diff_W x)
  smul f r := by
    rw [H, acts_W.smul]
    exact funext fun x => grad_op.const_smul r (W f) x

theorem acts_P : Acts P where
  smooth h := h.smooth.add (acts_H.smooth h)
  add hf hg := by unfold P; rw [acts_H.add hf hg, add_add_add_comm]
  smul f r := by unfold P; rw [acts_H.smul, smul_add]

theorem Test.newton_divg (h : Test f) : newtonianPotential 0 (coordDivergence f) = W f :=
  (newtonianPotential_coordDivergence h.one
    (.inr h.compact)).trans (coordDivergence_newtonianPotential h.cts (.inr h.compact))

theorem P_eq (h : Test f) : P f = biotSavart 0 (curl f) := by
  rw [biotSavart_curl h.one (.inr h.compact),
    curl_biotSavart_zero_radius h.one h.compact, h.newton_divg]
  rfl

end

theorem H_eq : H f = sharpCLM 3 ∘ fderiv ℝ (W f) := rfl

/-! ### Polynomial change of frame -/

abbrev M3 := Mat 3 3

def cofac (e : M3) : M3 := adjug (1 + e) - 1

def feed (e : M3) (a b : R3) : R3 := a + cofac e (a + b) - transp e b

theorem cofac_zero : cofac 0 = 0 := by simp [cofac]

theorem feed_zero (a b : R3) : feed 0 a b = a := by simp [feed, cofac_zero, transp_zero]

theorem feed_alt {B e : M3} (hb : 1 + e = B) (a b : R3) :
    feed e a b = adjug B (a + b) - transp B b := by
  rw [feed, cofac, ← hb, transp_add, transp_one]
  simp only [sub_apply, add_apply, one_apply_eq_self]
  abel

section

variable [KernelTheory]

/-- Compact solenoidal and potential perturbations. -/
theorem W_perturb (h : Test f) {v : R3 → R3} {u : R3 → ℝ}
    (hv : Test v) (hd : coordDivergence v = 0) (hu : Test u) :
    W (f - (v + grad u)) = W f + u := by
  have hk : Test (grad u) := ⟨contDiff_grad hu.smooth
    (by simp), hasCompactSupport_diffOp (hf := hu.compact) grad_op⟩
  have he : coordDivergence (v + grad u) = coordLaplacian u := by
    funext x
    rw [coordDivergence_op.add_pi (hv.diff _) (hk.diff _), hd, Pi.zero_apply, zero_add,
      coordDivergence_grad hu.two.contDiffAt]
  have err : newtonErrorOp 0 u = 0 := by
    funext x
    simp [newtonErrorOp, newtonError_zero le_rfl]
  rw [acts_W.sub h (hv.add hk), ← (hv.add hk).newton_divg, he,
    newtonianPotential_coordLaplacian hu.two (.inr hu.compact),
    err, add_zero, sub_neg_eq_add]

theorem divg_P (h : Test f) : coordDivergence (P f) = 0 := by
  rw [P_eq h]
  exact coordDivergence_biotSavart (contDiff_curl h.two le_rfl)
    (.inr (hasCompactSupport_diffOp (hf := h.compact) curl_op))

private theorem shifted (h : Test f) {φ : R3 → R3} (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport (φ - id)) :
    Test (P f - pullTwo φ (P f)) ∧ coordDivergence (P f - pullTwo φ (P f)) = 0 := by
  have hv := acts_P.smooth h
  have hp : ContDiff ℝ ∞ (pullTwo φ (P f)) := contDiff_pullTwo hs hv (by simp)
  refine ⟨⟨hv.sub hp, .of_support_subset_isCompact hc ?_⟩, ?_⟩
  · intro x hx
    by_contra e
    have he : φ =ᶠ[𝓝 x] id :=
      (notMem_tsupport_iff_eventuallyEq.mp e).mono fun _ => sub_eq_zero.mp
    have he' := eventuallyEq_pullTwo he hs.continuous.continuousAt (EventuallyEq.refl _ (P f))
    rw [pullTwo_id] at he'
    exact hx (sub_eq_zero.mpr he'.eq_of_nhds.symm)
  · have h2 : ContDiff ℝ 2 φ := hs.of_le (by norm_cast)
    have dv := hv.differentiable (by simp)
    funext x
    rw [coordDivergence_op.sub_pi (dv x) (hp.differentiable (by simp) x),
      coordDivergence_pullTwo h2.contDiffAt (dv _), divg_P h]
    simp

theorem grad_W_comp (h : Test f) {φ : R3 → R3} (hs : Differentiable ℝ φ) (x) :
    grad (W f ∘ φ) x = transp (fderiv ℝ φ x) (H f (φ x)) := by
  simpa only [ofRealMat_real, jacobian_eq_fderiv, H,
    Function.comp_def] using grad_comp (h.diff_W _) (hs x)

/-- Conjugating the potential through a compact perturbation `φ`.
The new source `g` is the transported old source plus polynomial
feedback (through `e = Dφ − 1`) of source and potential gradient. -/
theorem feedback (h : Test f) {φ : R3 → R3} (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport (φ - id))
    {e : R3 → M3} (hb : ∀ x, 1 + e x = fderiv ℝ φ x)
    (hg : ∀ x, g x = feed (e x) (f (φ x)) (H f (φ x))) :
    W f ∘ φ = W g ∧
    ∀ x, H f (φ x) = H g x - transp (e x) (H f (φ x)) := by
  have grad_eq := grad_W_comp h (hs.differentiable (by simp))
  have hw : W f ∘ φ = W g := by
    obtain ⟨hv, hd⟩ := shifted h hs hc
    have hu : Test (W f ∘ φ - W f) :=
      ⟨((acts_W.smooth h).comp hs).sub (acts_W.smooth h),
       hc.mono fun _ hx he => hx (sub_eq_zero.mpr (congrArg (W f) (sub_eq_zero.mp he)))⟩
    have dw := h.diff_W.comp (hs.differentiable (by simp))
    have eg : g = f - (P f - pullTwo φ (P f) + grad (W f ∘ φ - W f)) := by
      funext x
      rw [hg, feed_alt (hb x), Pi.sub_apply, Pi.add_apply, grad_op.sub_pi (dw _) (h.diff_W _),
        grad_eq, Pi.sub_apply, pullTwo, ofRealMat_real, jacobian_eq_fderiv]
      dsimp only [P, H, Pi.add_apply]
      abel
    rw [eg, W_perturb h hv hd hu]
    abel
  refine ⟨hw, fun x => ?_⟩
  specialize grad_eq x
  rw [hw, ← hb, transp_add, transp_one, add_apply, one_apply_eq_self] at grad_eq
  exact eq_sub_of_add_eq grad_eq.symm

variable {X Y : ℝ → R3 → R3}

/-- Change `X` to `Y` via the feedback formula at `φ = X ∘ Y⁻¹`. -/
theorem feedback_seen (h : Test f) (hx : Moves X) (hy : Moves Y) {t}
    {e : R3 → M3}
    (hb : ∀ x, 1 + e x = fderiv ℝ (X t) x * (fderiv ℝ (Y t) x).inverse)
    (hg : ∀ x, g x = feed (e x) (f x) (seen H (X t) f x)) :
    seen W (X t) f = seen W (Y t) g ∧
    ∀ x, seen H (X t) f x = seen H (Y t) g x - transp (e x) (seen H (X t) f x) := by
  let ψ := invFun (Y t)
  let φ := X t ∘ ψ
  have hv : ∀ x, ψ (Y t x) = x := hy.inv_apply t
  have hs : ContDiff ℝ ∞ φ := (hx.good.smooth t).comp (hy.good_inv.smooth t)
  have hc : HasCompactSupport (φ - id) := by
    obtain ⟨r, hr⟩ := hx.outer
    obtain ⟨s, hs'⟩ := hy.inv_outer
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max r s))
    intro y hy
    rw [mem_closedBall_zero_iff]
    by_contra! h
    rw [max_lt_iff] at h
    exact hy (sub_eq_zero.mpr ((congrArg (X t) (hs' t y h.2)).trans (hr t y h.1)))
  have hj (x) : fderiv ℝ φ x = fderiv ℝ (X t) (ψ x) * (fderiv ℝ (Y t) (ψ x)).inverse := by
    refine (fderiv_comp _ (hx.good.diff t _) (hy.good_inv.diff t x)).trans ?_
    rw [hy.fderiv_inv]
    rfl
  obtain ⟨hW, hH⟩ := feedback (g := g ∘ ψ) (e := e ∘ ψ) (h.push hx t) hs hc
    (fun x => (hb _).trans (hj x).symm) (by
      intro x
      simp only [φ, comp_apply, hx.inv_apply]
      exact hg _)
  constructor
  · funext x
    simpa only [seen, φ, comp_apply, hv, ψ] using congrFun hW (Y t x)
  · intro x
    simpa only [φ, comp_apply, hv, seen, ψ] using hH (Y t x)

theorem project_seen (h : Test f) (hx : Moves X) (t) :
    project (X t) f = seen P (X t) f := by
  rw [seen, P_eq (h.push hx t)]; rfl

omit [KernelTheory] in
theorem P_seen (hx : Moves X) (t) (x) :
    seen P (X t) f x = f x + seen H (X t) f x := by
  simp only [seen, comp_apply, P, Pi.add_apply, hx.inv_apply]

/-- Projection identity derived from the Poisson change of frame.
On the output: the divergence-free transformation law. -/
theorem feedback_proj (h : Test f) (hx : Moves X) (hy : Moves Y) {t}
    {e : R3 → M3}
    (hb : ∀ x, 1 + e x = fderiv ℝ (X t) x * (fderiv ℝ (Y t) x).inverse)
    (hg : ∀ x, g x = feed (e x) (f x) (seen H (X t) f x))
    (x) :
    seen P (Y t) g x = adjug (1 + e x) (seen P (X t) f x) := by
  rw [P_seen hy, P_seen hx, hg, feed_alt rfl, transp_add, transp_one, add_apply,
    one_apply_eq_self, ← (eq_sub_iff_add_eq.mp ((feedback_seen h hx hy hb hg).2 x)), sub_add_cancel]

end

/-! ### Commuting parameter derivatives -/

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

def applySlices {E} (K : Op E) (f : R3 × B → R3) (z : R3 × B) : E :=
  K (slice f z.2) z.1

/-- Lift generators of auxiliary parameters to purely parameter generators. -/
def extra {ι : Type} (g : ι → B) (i : ι) : R3 × B := (0, g i)

variable {r : ℝ} {u : R3 × B → R3}

/-- A smooth family supported at radius r. -/
structure Family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 × B → E) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp (b) : support (slice f b) ⊆ closedBall 0 r

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : R3 × B → E}

theorem Family.test (h : Family w r) (b) : Test (slice w b) :=
  .ball (smooth_slice h.smooth _) (h.supp b)

theorem Family.zero (h : Family w r) {x} (hx : x ∉ closedBall 0 r) (b) : w (x, b) = 0 :=
  by_contra fun he => hx (h.supp b he)

theorem Family.dirs (h : Family w r) {ι : Type} (g : ι → R3 × B) (l) :
    Family (gdirs g l w) r where
  smooth := smooth_gdirs _ _ h.smooth
  supp b := by
    by_cases hl : l = []
    · subst l; exact h.supp b
    intro x he
    by_contra hx
    have hv := (isClosed_closedBall.isOpen_compl.preimage continuous_fst).mem_nhds
      (x := (x, b)) hx
    have hh : w =ᶠ[𝓝 (x, b)] fun _ => 0 := (eventually_mem_set.mpr hv).mono fun y hy => h.zero hy _
    exact he ((gdirs_congr g l hh).self_of_nhds.trans (congrFun (gdirs_const g l hl 0) _))

theorem gdir_extra (h : ContDiff ℝ ∞ w) (v x b) :
    gdir (0, v) w (x, b) = fderiv ℝ (fun b => w (x, b)) b v := by
  have he := ((h.differentiable (by simp) (x, b)).hasFDerivAt.comp _ <|
    (hasFDerivAt_const x b).prodMk (hasFDerivAt_id b)).fderiv
  exact (DFunLike.congr_fun he v).symm

end

private theorem Family.swapped (h : Family u r) :
    ContDiff ℝ ∞ (uncurry (slice u)) :=
  h.smooth.comp (contDiff_snd.prodMk contDiff_fst)

private theorem smooth_apply {K : Op ℝ}
    (hs : ContDiff ℝ ∞ (fun z : B × R3 => K (slice u z.1) z.2)) :
    ContDiff ℝ ∞ (applySlices K u) :=
  hs.comp (contDiff_snd.prodMk contDiff_fst)

variable [KernelTheory]

theorem Family.smooth_W (h : Family u r) : ContDiff ℝ ∞ (applySlices W u) :=
  smooth_apply (K := kconv (newtonDivKernel 0)) (ndK.smooth_joint one_pos h.swapped
    (.inr ⟨_, isCompact_closedBall .., h.supp⟩))

private theorem gdir_W (h : Family u r) (v : B) :
    gdir (0, v) (applySlices W u) = applySlices W (gdir (0, v) u) := by
  funext ⟨x, b⟩
  rw [gdir_extra h.smooth_W]
  refine (ndK.fderiv_param one_pos (h.swapped.of_le (by simp))
    (.inr ⟨_, isCompact_closedBall .., h.supp⟩) b v x).trans ?_
  exact congrArg (fun f => W f x) (funext fun y => (gdir_extra h.smooth v y b).symm)

variable {ι : Type} (d : ι → B) (l : List ι)

theorem Family.dirs_W (h : Family u r) :
    gdirs (extra d) l (applySlices W u) = applySlices W (gdirs (extra d) l u) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [gdirs_cons, ih, gdirs_cons]
    exact gdir_W (h.dirs _ _) _

omit [KernelTheory] [NormedAddCommGroup B] [NormedSpace ℝ B] in
theorem applySlices_H (u : R3 × B → R3) :
    applySlices H u = fun z => sharpCLM 3 (jac (applySlices W u) z) := rfl

theorem Family.smooth_H (h : Family u r) : ContDiff ℝ ∞ (applySlices H u) := by
  rw [applySlices_H]
  exact (sharpCLM 3).contDiff.comp (smooth_jac h.smooth_W)

theorem Family.dirs_H (h : Family u r) :
    gdirs (extra d) l (applySlices H u) = applySlices H (gdirs (extra d) l u) := by
  rw [applySlices_H, gdirs_map _ _ _ (smooth_jac h.smooth_W),
    gdirs_jac _ _ h.smooth_W, h.dirs_W, applySlices_H]

end Operators

/-!
## Schauder and logarithmic kernel estimates

The physical space uses the same E norms as label space; the kernels
preserve them: W paying for radius, H and P paying only logarithms.
Here we also vary the unit of length.
-/

section Schauder

local notation "E" => HolderJetOn
local notation "α" => (1 / 2 : ℝ)

variable {r A : ℝ} {k : ℕ}

local notation "C₀" => kernelCost newtonC

class RatesCZ (p : CostBounds) : Prop where
  cost : C₀ ≤ p.L ^ (1 / 4 : ℝ)

theorem ratesCZ : Provided RatesCZ := by
  filter_upwards with e sc
  have h := Note.tendsto_cost (m := .L) rfl
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h).eventually
    (eventually_ge_atTop C₀)]
    with i h₁ using ⟨h₁⟩

/-- Valid scale for E norms. -/
structure ValidRadius (p : CostBounds) (r : ℝ) : Prop where
  lo : (p.V ^ 10)⁻¹ ≤ r
  hi : r ≤ 1

/-- Radius in physical space for sources, maps of the wall, etc. -/
abbrev reach (p : CostBounds) := p.a 880.1

variable {p : CostBounds} [p.Ready]

theorem ValidRadius.self : ValidRadius p p.V⁻¹ := ⟨by spend [], by spend []⟩
theorem ValidRadius.pos (h : ValidRadius p r) : 0 < r := by spend [h.lo]

section

variable [RatesCZ p] [KernelTheory] {f : R3 → R3}

local notation "R" => reach p

private theorem cz_d_aux (hr : ValidRadius p r) (h : Test f)
    (hc : support f ⊆ closedBall 0 R) {D : ℝ} (hk : 128 * ((k : ℝ) + 1) ≤ D)
    (hf : E k α r f univ A) :
    E k α r (fderiv ℝ (W f)) univ (D ^ k * p.L ^ (3 / 2 : ℝ) * A) := by
  refine (ndK.ball_cz h.smooth hc hr.pos (by spend [hr.hi]) hk hf).weaken ?_
  have hl : Real.log (R / r) ≤ 11 * p.L := by
    simpa [Real.log_pow, CostBounds.Ready.log_V] using Real.log_le_log (by spend [hr.lo])
      (show R / r ≤ p.V ^ 11 by spend [hr.lo])
  spend [hf.nonneg univ_nonempty, hl, kernelCost_pos (C := newtonC), RatesCZ.cost (p := p),
    pow_nonneg (show 0 ≤ D by linarith) k]

theorem cz_d (hr : ValidRadius p r) (h : Test f)
    (hc : support f ⊆ closedBall 0 R) (hk : k ≤ 400)
    (hf : E k α r f univ A) :
    E k α r (fderiv ℝ (W f)) univ (p.L ^ 2 / 2 * A) := by
  have hk' : (k : ℝ) ≤ 400 := by exact_mod_cast hk
  apply (cz_d_aux hr h hc (D := 2 ^ 16) (by linarith) hf).weaken
  spend [hf.nonneg univ_nonempty, pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2 ^ 16) hk,
    show (0 : ℝ) ≤ (2 ^ 16) ^ k by positivity]

theorem cz_H (hr : ValidRadius p r) (h : Test f)
    (hc : support f ⊆ closedBall 0 R) (hk : k ≤ 400)
    (hf : E k α r f univ A) :
    E k α r (H f) univ (p.L ^ 2 / 2 * A) := by
  rw [H_eq]
  refine ((cz_d hr h hc hk hf).map (sharpCLM 3)).weaken ?_
  spend [norm_sharpCLM_le 3, hf.nonneg univ_nonempty]

theorem cz_P (hr : ValidRadius p r) (h : Test f)
    (hc : support f ⊆ closedBall 0 R) (hk : k ≤ 400)
    (hf : E k α r f univ A) :
    E k α r (P f) univ (p.L ^ 2 * A) :=
  (hf.add (cz_H hr h hc hk hf)).weaken (by spend [hf.nonneg univ_nonempty])

theorem cz_P_all (hr : ValidRadius p r) (h : Test f)
    (hc : support f ⊆ closedBall 0 R) {D : ℝ} (hk : 128 * ((k : ℝ) + 1) ≤ D)
    (hf : E k α r f univ A) :
    E k α r (P f) univ (D ^ k * p.L ^ 2 * A) := by
  unfold P; rw [H_eq]
  refine (hf.add ((cz_d_aux hr h hc hk hf).map (sharpCLM 3))).weaken ?_
  spend [norm_sharpCLM_le 3, hf.nonneg univ_nonempty,
    one_le_pow₀ (n := k) (by linarith : 1 ≤ D)]

private theorem cz_value (h : Test f)
    (hc : support f ⊆ closedBall 0 R) (hf : E k α r f univ A) (x) :
    ‖W f x‖ ≤ p.a 880.15 * A := by
  refine (ndK.ball_norm h.cts hc (by spend []) (fun y => hf.norm_le (mem_univ y)) x).trans ?_
  spend [RatesCZ.cost (p := p), hf.nonneg univ_nonempty]

theorem cz_W (hr : ValidRadius p r) (h : Test f)
    (hc : support f ⊆ closedBall 0 R) (hk : k ≤ 400)
    (hf : E k α r f univ A) :
    E (k + 1) α r (W f) univ (p.a 880.2 * A) :=
  ((cz_d hr h hc hk hf).of_fderiv_value (fun x _ => cz_value h hc hf x)
    (acts_W.smooth h) convex_univ (by constructor <;> norm_num) hr.pos).weaken
    (by spend [hr.pos, hr.hi, hf.nonneg univ_nonempty])

/-- Supremum at logarithmic cost, despite worse E cost. -/
theorem cz_sup (h : Test f) (hc : support f ⊆ closedBall 0 R)
    (hf : Sharp p k f (p.V ^ 2 * A)) (ha : ∀ x, ‖f x‖ ≤ A) (x) :
    ‖P f x‖ ≤ p.L ^ 2 * A := by
  have hr : ValidRadius p (p.V ^ 10)⁻¹ := ⟨le_rfl, by spend []⟩
  apply (cz_P hr h hc (Nat.zero_le _) ?_).norm_le (mem_univ x)
  refine .orderZero (fun x _ => (h.smooth.of_le (by simp)).contDiffAt)
    (fun x _ => ha x) (fun x _ y _ => ?_)
  exact (hf.dist_le (by spend []) (mem_univ x) (mem_univ y)).trans (by spend [ha x])

end

/-! ### Microscopic scale -/

/-- Dummy bank for QC and E, changing their spatial unit. -/
@[implicit_reducible] def micro (p : CostBounds) : CostBounds := ⟨fun _ => p.V * p.a 880.8⟩

omit [p.Ready] in
theorem micro_eq : (micro p).V = p.V * p.a 880.8 := rfl

theorem valid_micro : ValidRadius p (micro p).V⁻¹ := by
  rw [micro_eq]
  exact ⟨by spend [], by spend []⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set R3} {m : R3 → F}

/-- A cheap E bound combined with a strong sup bound is strong
in E at the microscopic scale. -/
theorem micro_gain (h : EOn p k m s (p.a 880.79 * A))
    (hs : ∀ x ∈ s, ‖m x‖ ≤ A) :
    EOn (micro p) k m s (2 * A) := by
  unfold EOn; rw [micro_eq, mul_inv_rev]
  constructor
  · intro x hx
    exact ((h.jetOn x hx).tighten (by spend []) (by spend [])).weaken (by spend [hs x hx])
  · intro _ x hx y hy
    exact ((h.sub_le (by spend []) x hx y hy).shrink (by spend [])).weaken
      (by spend [hs x hx])

theorem to_micro (h : EOn p k m s A) : EOn (micro p) k m s A :=
  h.shrink (by norm_num) (by rw [micro_eq]; spend [])

theorem from_micro (hk : k ≤ 400) (h : EOn (micro p) k m s A) :
    EOn p k m s (p.a 880.801 * A) := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact .empty
  have h' := h.scale (by norm_num) (show 1 ≤ p.a 880.8 by spend [])
  rw [micro_eq, mul_inv_rev, mul_inv_cancel_left₀ (by spend [])] at h'
  exact h'.weaken (by
    spend [h.nonneg hn, pow_le_pow_right₀ (show 1 ≤ p.a 880.8 by spend []) hk,
      pow_nonneg (show 0 ≤ p.a 880.8 by spend []) k])

variable {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {n : ℕ} {g : ι → R3 × B} {u : R3 × B → F} {d : Set B}

theorem qc_micro (h : QC p k n g u s d A) : QC (micro p) k n g u s d A :=
  ⟨h.nonneg, h.smooth, fun l hl b hb => to_micro (h.bound l hl b hb)⟩

theorem qc_from_micro (hk : k ≤ 400) (h : QC (micro p) k n g u s d A) :
    QC p k n g u s d (p.a 880.801 * A) :=
  ⟨by spend [h.nonneg], h.smooth, fun l hl b hb => (from_micro hk (h.bound l hl b hb)).weaken
    (mul_left_comm ..).le⟩

end Schauder

end PressureFeedback.ChamberPackets.Z

end

end OAI.MathematicalPhysics.NavierStokes
