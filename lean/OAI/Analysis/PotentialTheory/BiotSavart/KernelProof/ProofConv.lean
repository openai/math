module

public import OAI.Analysis.Calculus.JetBounds.Integral
public import OAI.Analysis.PotentialTheory.BiotSavart.KernelProof.ProofBase

/-! # Convolution: smoothness, differentiation of tails, and jet estimates

We use two representations, both treated by integration of jets:

* `shift_jetNorm`: kernel locally integrable, jet on the source after
  translating with the observer.
* `KernelSide.ijet`: jet on the kernel — using smooth tails or
  estimating away from support.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

public noncomputable section

open Set Metric _root_.MeasureTheory Filter
open scoped Topology ContDiff

namespace BiotSavart.KernelProof

open scoped FastNormed FastVector

attribute [local instance] shell kernel

variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s C : ℝ} {K : ℝ → V d → E →L[ℝ] F} {f : V d → E} {L : ℝ}

theorem conv_shift (K : V d → E →L[ℝ] F) (f) (x) :
    kconv K f x = ∫ y, K y (f (x - y)) := by
  simpa only [kconv, sub_sub_cancel] using
    integral_sub_left_eq_self (fun y => K y (f (x - y))) volume x

/-!
Both for the shift representation (where we differentiate the input) and
for regular kernel convolutions (where we differentiate the kernel), the
integral is effectively on a compact set locally in the parameters. We
bundle the differentiation formulas using `IntegralJetAt`.
-/

open scoped Pointwise

/-- Localization hypothesis, with possible input parameter `T`. -/
private def Localizes (κ : V d → E →L[ℝ] F) {T : Type} (f : T → V d → E) : Prop :=
  HasCompactSupport κ ∨ ∃ B, IsCompact B ∧ ∀ t, Function.support (f t) ⊆ B

private theorem localizes_const {κ : V d → E →L[ℝ] F}
    (hc : HasCompactSupport κ ∨ HasCompactSupport f) {T : Type} :
    Localizes κ (fun _ : T => f) :=
  hc.imp_right fun h => ⟨_, h.isCompact, fun _ => subset_tsupport f⟩

/-- On each compact set of observers, any one compactness hypothesis suffices
to keep the two integration variables confined to some compact set. -/
private theorem capture {T : Type} {κ : V d → E →L[ℝ] F}
    {f : T → V d → E} (hc : Localizes κ f) {X} (hX : IsCompact X) :
    ∃ B, IsCompact B ∧ ∀ t, ∀ x ∈ X, ∀ y, κ y (f t (x - y)) ≠ 0 →
      y ∈ B ∧ x - y ∈ B := by
  have hsub {B} (hB : IsCompact B) : IsCompact (X - B) := by
    rw [sub_eq_add_neg]
    exact hX.add hB.neg
  rcases hc with h | ⟨B, hB, h⟩
  · refine ⟨_, h.isCompact.union (hsub h.isCompact), fun t x hx y hy => ?_⟩
    have hy' : y ∈ tsupport κ :=
      subset_tsupport κ (fun h' => hy (by rw [h']; rfl))
    exact ⟨.inl hy', .inr (Set.sub_mem_sub hx hy')⟩
  · refine ⟨_, hB.union (hsub hB), fun t x hx y hy => ?_⟩
    have hy' : x - y ∈ B := h t (fun h' => hy (by rw [h', map_zero]))
    exact ⟨.inr (by simpa using Set.sub_mem_sub hx hy'), .inl hy'⟩

private theorem loc_cut (h : RieszBound s C K) (hc : 0 < L ∨ HasCompactSupport f) :
    HasCompactSupport (K L) ∨ HasCompactSupport f :=
  hc.imp_left h.hasCompactSupport

private theorem tail_cut (h : RieszBound s C K) (hc : 0 < L ∨ HasCompactSupport f)
    {r} (hr : 0 < r) :
    HasCompactSupport (kernelTail K L r) ∨ HasCompactSupport f :=
  (loc_cut h hc).imp_left (fun h' => h'.sub (h.hasCompactSupport hr))

/-! ### Shifting the integral

With positive-order kernels (or otherwise locally integrable), we can
shift and estimate using the jet of the input. We do this somewhat
generally — in the presence of parameters, and with a moving observer.
Then in the special case of compactly supported inputs we also record
a version with spatial decay. -/

section ShiftParam

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {κ : V d → E →L[ℝ] F} {k : ℕ} {f : T → V d → E}
  {x : T → V d}

private theorem shift_jetNorm (hκ : LocallyIntegrable κ volume)
    (hf : ContDiff ℝ k (Function.uncurry f)) (hc : Localizes κ f)
    (hx : ContDiff ℝ k x) (t) :
    IntegralJetAt k volume (fun y t => κ y (f t (x t - y)))
      (fun t => kconv κ (f t) (x t)) t := by
  obtain ⟨B, hB, hs⟩ := capture hc (isCompact_closedBall (x t) 1)
  have hg : SpatialContDiffOn k (fun y t => f t (x t - y)) (B ×ˢ univ) :=
    cxOn_of_contDiffAt fun _ _ =>
      (hf.comp (contDiff_snd.prodMk ((hx.comp contDiff_snd).sub contDiff_fst))).contDiffAt
  simp only [conv_shift]
  refine IntegralJetAt.of_set
    (SpatialContDiffOn.weightedIntegralJetAt hg hB univ_mem (hκ.integrableOn_isCompact hB)) ?_
  filter_upwards [hx.continuous.continuousAt (closedBall_mem_nhds (x t) zero_lt_one)]
    with z hz y hy
  exact by_contra fun h' => hy (hs z _ hz y h').1

private theorem shift_bound [NeZero d] (hκ : LocallyIntegrable κ volume)
    (hf : ContDiff ℝ k (Function.uncurry f)) (hx : ContDiff ℝ k x) (t)
    {z : V d} {D σ ρ A M : ℝ} (hD : 0 < D)
    (hc : Function.support κ ⊆ closedBall z D ∨
      ∀ t', Function.support (f t') ⊆ closedBall (x t - z) D)
    (hA : ∀ y ∈ closedBall z D, JetBoundAt k σ ρ (fun t => f t (x t - y)) t A)
    {w} (hw : Major w M) (hkw : ∀ y ∈ closedBall z D, y ≠ 0 → ‖κ y‖ ≤ w y) :
    JetBoundAt k σ ρ (fun t => kconv κ (f t) (x t)) t (A * M) := by
  have hc' : Localizes κ f := hc.imp
    (.of_support_subset_isCompact (isCompact_closedBall _ _))
    (fun h => ⟨_, isCompact_closedBall _ _, h⟩)
  have hA0 := (hA z (mem_closedBall_self hD.le)).nonneg
  have hW := hw.mul hA0
  refine ((shift_jetNorm hκ hf hc' hx t).bound hW.int ?_).weaken hW.mass
  filter_upwards [volume.ae_ne 0] with y hy
  by_cases hym : y ∈ closedBall z D
  · refine ((hA y hym).map _).weaken ?_
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_right (hkw y hym hy) hA0
  · refine (JetBoundAt.zero.congr ?_).weaken (hW.nonneg y)
    rcases hc with h | h
    · have hz : κ y = 0 := by_contra fun hz => hym (h hz)
      exact Eventually.of_forall fun _ => by rw [hz]; rfl
    · have hz : x t - y ∉ closedBall (x t - z) D := by
        simpa only [mem_closedBall, dist_sub_left] using hym
      filter_upwards [(hx.continuous.continuousAt.sub continuousAt_const)
        (isClosed_closedBall.isOpen_compl.mem_nhds hz)] with t' hz'
      have hz0 : f t' (x t' - y) = 0 := by_contra fun hz => hz' (h t' hz)
      rw [hz0, map_zero]

private theorem jetNorm_param (h : RieszBound s C K) [NeZero d] (hs : 0 < s)
    (hf : ContDiff ℝ k (Function.uncurry f))
    (hx : ContDiff ℝ k x) (t)
    {D σ ρ A : ℝ} (hD : 0 < D)
    (hc : 0 < L ∧ 3 * L / 8 ≤ D ∨
      ∀ t', Function.support (f t') ⊆ closedBall (x t) D)
    (hA : ∀ y, ‖y‖ ≤ D → JetBoundAt k σ ρ (fun t => f t (x t - y)) t A) :
    JetBoundAt k σ ρ (fun t => kconv (K L) (f t) (x t)) t
      (shellC d * C * (D ^ s / s) * A) := by
  rw [mul_comm _ A, mul_comm (shellC d), mul_assoc C]
  refine shift_bound (z := 0) (h.locallyIntegrable hs L) hf hx t hD ?_
    (fun y hy => hA y (mem_closedBall_zero_iff.mp hy))
    ((major_ball hs hD 0).mul h.pos.le) ?_
  · rw [sub_zero]
    refine hc.imp_left fun ⟨hL, hLD⟩ y hy => mem_closedBall_zero_iff.mpr ?_
    exact le_of_not_gt fun h' => hy (h.far hL (hLD.trans_lt h'))
  · intro y hym hy
    rw [weight_mem hym, dist_zero_left]
    exact h.norm_le L hy

end ShiftParam

theorem jetNorm_sub {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {k : ℕ} {σ ρ A : ℝ} {g : T → E} {x y}
    (h : JetBoundAt k σ ρ g (x - y) A) :
    JetBoundAt k σ ρ (fun x => g (x - y)) x A := by
  simp only [sub_eq_add_neg, add_comm _ (-y)] at h ⊢
  exact h.shift

theorem shift_deriv {x y} (hf : DifferentiableAt ℝ f (x - y)) (T : E →L[ℝ] F) :
    fderiv ℝ (fun z => T (f (z - y))) x = T ∘L fderiv ℝ f (x - y) := by
  simp only [sub_eq_add_neg] at hf ⊢
  rw [fderiv_comp_add_right (f := fun z => T (f z))]
  exact (T.hasFDerivAt.comp _ hf.hasFDerivAt).fderiv

section Positive

variable {κ : V d → E →L[ℝ] F}

private theorem pos_jetNorm (hκ : LocallyIntegrable κ volume)
    {k : ℕ} (hf : ContDiff ℝ k f) (hc : HasCompactSupport κ ∨ HasCompactSupport f) (x) :
    IntegralJetAt k volume (fun y x => κ y (f (x - y))) (kconv κ f) x :=
  shift_jetNorm hκ (f := fun _ => f) (x := id) (hf.comp contDiff_snd)
    (localizes_const hc) contDiff_id x

theorem pos_int (hκ : LocallyIntegrable κ volume)
    (hf : Continuous f) (hc : HasCompactSupport κ ∨ HasCompactSupport f) (x) :
    Integrable (fun y => κ (x - y) (f y)) := by
  have hf' : ContDiff ℝ (0 : ℕ) f := by simpa [contDiff_zero] using hf
  simpa only [sub_sub_cancel] using (pos_jetNorm hκ hf' hc x).integrable.comp_sub_left x

theorem pos_deriv (hκ : LocallyIntegrable κ volume)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport κ ∨ HasCompactSupport f) (x v) :
    fderiv ℝ (kconv κ f) x v = kconv κ (fun y => fderiv ℝ f y v) x := by
  rw [(pos_jetNorm (k := 1) hκ (by simpa) hc x).deriv_apply, conv_shift]
  congr 1
  funext y
  exact DFunLike.congr_fun (shift_deriv (hf.differentiable (by simp) _) _) v

private theorem cx_pos {T : Type} [TopologicalSpace T] {f : T → V d → E}
    (hκ : LocallyIntegrable κ volume) {n : ℕ∞} {S : Set T}
    (hf : SpatialContDiffOn n f (S ×ˢ univ)) (hc : HasCompactSupport κ ∨
      ∃ B, IsCompact B ∧ ∀ t ∈ S, Function.support (f t) ⊆ B) :
    SpatialContDiffOn n (fun t => kconv κ (f t)) (S ×ˢ univ) := by
  have hc' : Localizes κ (fun t : S => f t) :=
    hc.imp_right fun ⟨B, hB, h⟩ => ⟨B, hB, fun t => h _ t.property⟩
  have hl (x) : SpatialContDiffOn n (fun t => kconv κ (f t)) (S ×ˢ ball x 1) := by
    obtain ⟨B, hB, hcap⟩ := capture hc' (isCompact_closedBall x 1)
    have hf' : SpatialContDiffOn n (fun p => f p.2) ((B ×ˢ S) ×ˢ univ) :=
      hf.param Prod.snd (by fun_prop) (fun _ h => ⟨h.1.2, trivial⟩)
    have hg : SpatialContDiffOn n (fun p z => f p.2 (z - p.1)) ((B ×ˢ S) ×ˢ ball x 1) :=
      hf'.comp (cxOn_id.sub (cxOn_param continuousOn_fst.fst)) (fun _ h => ⟨h.1, trivial⟩)
    refine (hg.weighted_param (by simp) hB isOpen_ball (hκ.integrableOn_isCompact hB)).congr ?_
    intro t z hz
    filter_upwards [isOpen_ball.mem_nhds hz.2] with w hw
    rw [conv_shift]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by_contra fun h' => hy
        (hcap ⟨t, hz.1⟩ w (ball_subset_closedBall hw) y h').1)).symm
  constructor
  · intro t x h
    exact (hl x).smooth ⟨h.1, mem_ball_self zero_lt_one⟩
  · intro i hi p hp
    refine ((hl p.2).cont i hi p ⟨hp.1, mem_ball_self zero_lt_one⟩).mono_of_mem_nhdsWithin ?_
    exact inter_mem (eventually_mem_nhdsWithin.mono fun _ h => h.1)
      (continuous_snd.continuousWithinAt (ball_mem_nhds _ zero_lt_one))

private theorem cd_pos (hκ : LocallyIntegrable κ volume) {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hc : HasCompactSupport κ ∨ HasCompactSupport f) :
    ContDiff ℝ n (kconv κ f) :=
  (cx_pos (f := fun _ : Unit => f) hκ (cxOn_space (fun _ _ _ => hf.contDiffAt))
    (hc.imp_right fun h => ⟨_, h.isCompact, fun _ _ => subset_tsupport f⟩)).contDiff (mem_univ ())

private theorem conv_int (h : RieszBound s C K) (hs : 0 < s)
    (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f) (x) :
    Integrable (fun y => K L (x - y) (f y)) :=
  pos_int (h.locallyIntegrable hs L) hf (loc_cut h hc) x

private theorem cd_conv (h : RieszBound s C K) (hs : 0 < s) {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hc : 0 < L ∨ HasCompactSupport f) :
    ContDiff ℝ n (kconv (K L) f) :=
  cd_pos (h.locallyIntegrable hs L) hf (loc_cut h hc)

end Positive

section Joint

/-- A radial power on a ball possibly far from the origin. -/
private theorem decay_major [NeZero d] {D : ℝ} (hs : 0 < s) (hs' : s ≤ d) (hD : 0 < D)
    (x : V d) :
    ∃ w, Major w (shellC d * ((3 * D) ^ d / s) / (D + ‖x‖) ^ ((d : ℝ) - s)) ∧
      ∀ y ∈ closedBall x D, y ≠ 0 → ‖y‖ ^ (s - (d : ℝ)) ≤ w y := by
  have hZ : 0 < D + ‖x‖ := by positivity
  have mono {R} (h : D + ‖x‖ ≤ R) : (D + ‖x‖) ^ ((d : ℝ) - s) ≤ R ^ ((d : ℝ) - s) :=
    Real.rpow_le_rpow hZ.le h (sub_nonneg.mpr hs')
  have hC : 0 < shellC d := shellC_pos
  rcases le_total ‖x‖ (2 * D) with hx | hx
  · have hR : 0 < 3 * D := by positivity
    refine ⟨_, (major_ball hs hR 0).weaken ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hs.le) hC.le
      refine (mul_le_mul_of_nonneg_left (mono (R := 3 * D) (by linarith only [hx]))
        (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hR, add_sub_cancel, Real.rpow_natCast]
    · intro y hy _
      have hz : y ∈ closedBall 0 (3 * D) := (dist_triangle y x 0).trans
        ((add_le_add (mem_closedBall.mp hy) (by rwa [dist_zero_right] : dist x 0 ≤ 2 * D)).trans_eq
          (by ring))
      rw [weight_mem hz, dist_zero_left]
  · have hM : 0 ≤ 3 ^ d / (D + ‖x‖) ^ ((d : ℝ) - s) := by positivity
    refine ⟨_, ((major_ball (hs.trans_le hs') hD x).mul hM).weaken ?_, ?_⟩
    · rw [mul_pow, Real.rpow_natCast, mul_div_assoc (3 ^ d) _ s,
        mul_left_comm (shellC d) (3 ^ d), ← div_mul_eq_mul_div]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC.le) hM
      exact div_le_div_of_nonneg_left (by positivity) hs hs'
    · intro y hy hy0
      have htri : ‖x‖ ≤ D + ‖y‖ := by
        simpa using (dist_triangle x y 0).trans
          (add_le_add (mem_closedBall'.mp hy) le_rfl)
      have hy' := norm_pos_iff.mpr hy0
      rw [weight_mem hy, sub_self, Real.rpow_zero, mul_one,
        ← neg_sub (d : ℝ) s, Real.rpow_neg hy'.le, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc
        _ ≤ (3 * ‖y‖) ^ ((d : ℝ) - s) := mono (by linarith only [htri, hx])
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num) hy'.le, ← Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self _ hs.le)) (by positivity)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {κ : V d → E →L[ℝ] F} {f : T → V d → E}

private theorem smooth_joint (hκ : LocallyIntegrable κ volume) {n : ℕ∞}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hc : Localizes κ f) :
    ContDiff ℝ n (fun p : T × V d => kconv κ (f p.1) p.2) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  have hc' : Localizes κ (fun p : T × V d => f p.1) :=
    hc.imp_right fun ⟨B, hB, h⟩ => ⟨B, hB, fun _ => h _⟩
  have hfin (k : ℕ) (hk : (k : ℕ∞ω) ≤ n) :=
    (shift_jetNorm (f := fun p : T × V d => f p.1) hκ
      ((hf.of_le hk).comp (contDiff_fst.fst.prodMk contDiff_snd))
      hc' contDiff_snd p).smooth
  induction n with
  | top => exact contDiffAt_infty.mpr fun k => hfin k (nat_le_infty k)
  | coe n => exact hfin n le_rfl

private theorem fderiv_param (hκ : LocallyIntegrable κ volume)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hc : Localizes κ f) (t v x) :
    fderiv ℝ (fun t => kconv κ (f t) x) t v =
      kconv κ (fun y => fderiv ℝ (fun t => f t y) t v) x := by
  have hi := shift_jetNorm (x := fun _ => x) (k := 1) hκ (by simpa) hc contDiff_const t
  rw [hi.deriv_apply v, conv_shift]
  congr 1
  funext y
  have hd : ContDiffAt ℝ 1 (fun t => f t (x - y)) t :=
    (hf.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  exact DFunLike.congr_fun
    (((κ y).hasFDerivAt.comp t ((hd.differentiableAt (by simp)).hasFDerivAt)).fderiv) v

private theorem joint_decay [NeZero d] (h : RieszBound s C K)
    (hs : 0 < s) (hs' : s ≤ d) {k : ℕ} {f : T × V d → E}
    (hf : ContDiff ℝ k f) {D} (hD : 0 < D)
    (hc : ∀ t, Function.support (fun y => f (t, y)) ⊆ closedBall 0 D)
    {t} {σ ρ A} (hA : ∀ y, JetBoundAt k σ ρ f (t, y) A) (L x) :
    JetBoundAt k σ ρ (fun p => kconv (K L) (fun y => f (p.1, y)) p.2) (t, x)
      (shellC d * C * ((3 * D) ^ d / s) * A / (D + ‖x‖) ^ ((d : ℝ) - s)) := by
  obtain ⟨w, hw, hw'⟩ := decay_major hs hs' hD x
  have hshift (y) : JetBoundAt k σ ρ (fun p => f (p.1, p.2 - y)) (t, x) A := by
    have hj : JetBoundAt k σ ρ f ((t, x) - (0, y)) A := by simpa using hA (x - y)
    have eq (p : T × V d) : p - (0, y) = (p.1, p.2 - y) := Prod.ext (sub_zero _) rfl
    simpa only [eq] using jetNorm_sub hj
  refine (shift_bound (x := Prod.snd) (f := fun p y => f (p.1, y)) (z := x)
    (h.locallyIntegrable hs L)
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (t, x)
    hD (.inr ?_) (fun y _ => hshift y) (hw.mul h.pos.le) ?_).weaken (le_of_eq ?_)
  · intro p
    simpa only [sub_self] using hc p.1
  · intro y hym hy
    exact (h.norm_le L hy).trans
      (mul_le_mul_of_nonneg_left (hw' y hym hy) h.pos.le)
  · rw [mul_div_assoc', mul_div_assoc', ← mul_assoc C, mul_comm C, mul_comm A]

end Joint

/-! ### Differentiating on the kernel side

Keeping a compactness assumption, we get jets of tails for kernels of any order,
and in particular
the logarithmic estimate for order-zero kernels, which we'll use in
the treatment of singular integrals. -/

section KernelSide

variable {κ : V d → E →L[ℝ] F} {x : V d}

/-- Setting for differentiating on the kernel side. -/
structure KernelSide (κ : V d → E →L[ℝ] F) (f : V d → E) (x : V d) : Prop where
  compact : HasCompactSupport κ ∨ HasCompactSupport f
  continuous : Continuous f
  smooth : ∀ᶠ z in 𝓝 x, ∀ y ∈ tsupport f, ContDiffAt ℝ ∞ κ (z - y)

namespace KernelSide

theorem ijet (h : KernelSide κ f x) (k : ℕ) :
    IntegralJetAt k volume (fun y z => κ (z - y) (f y)) (kconv κ f) x := by
  obtain ⟨B, hB, hcap⟩ := capture (localizes_const (T := Unit) h.compact)
    (isCompact_closedBall x 1)
  let S := {z | ∀ y ∈ tsupport f, ContDiffAt ℝ ∞ κ (z - y)}
  have hg : SpatialContDiffOn k (fun y z => κ (z - y) (f y)) ((B ∩ tsupport f) ×ˢ S) := by
    refine SpatialContDiffOn.clm_apply ?_ (cxOn_param (h.continuous.comp continuous_fst).continuousOn)
    exact (cxOn_id.sub (cxOn_param continuousOn_fst)).postcompAt _
      (fun y _ hz => (hz.2 y hz.1.2).of_le (nat_le_infty k))
  refine IntegralJetAt.of_set (SpatialContDiffOn.integralJetAt
    (hf := hg) volume (hB.inter_right (isClosed_tsupport f)) h.smooth) ?_
  filter_upwards [closedBall_mem_nhds x zero_lt_one] with z hz y hy
  by_contra h'
  have hcp := hcap () z hz (z - y)
  rw [sub_sub_cancel] at hcp
  exact hy ⟨(hcp h').2, subset_tsupport f (fun h0 => h' (by rw [h0, map_zero]))⟩

theorem smooth_conv (h : KernelSide κ f x) :
    ContDiffAt ℝ ∞ (kconv κ f) x :=
  contDiffAt_infty.mpr fun k => (h.ijet k).smooth

private theorem deriv_conv (h : KernelSide κ f x) :
    fderiv ℝ (kconv κ f) x = kconv (kd κ) f x := by
  rw [(h.ijet 1).deriv.2]
  unfold kconv
  congr 1
  funext y
  by_cases hy : f y = 0
  · simp only [hy, ContinuousLinearMap.map_zero, fderiv_const_apply]
  · have hd := (h.smooth.self_of_nhds y (subset_tsupport f hy)).differentiableAt (by simp)
    exact shift_deriv hd ((ContinuousLinearMap.apply ℝ F) (f y))

end KernelSide

theorem kernel_tails (h : RieszBound s C K)
    (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f) {r} (hr : 0 < r) (x) :
    KernelSide (kernelTail K L r) f x :=
  ⟨tail_cut h hc hr, hf, Eventually.of_forall fun _ _ _ => (h.tail_smooth ..).contDiffAt⟩

private theorem kernel_off (h : RieszBound s C K)
    (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f) (hx : x ∉ tsupport f) :
    KernelSide (K L) f x := by
  refine ⟨loc_cut h hc, hf, ?_⟩
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with z hz y hy
  exact h.smooth L (sub_ne_zero.mpr fun h' => hz (h'.symm ▸ hy))

/-- A majorant estimate for kernel-side jets. As in interaction estimates for
values, we only have to test where both factors are supported. -/
theorem KernelSide.major (h : KernelSide κ f x) {k : ℕ} {σ ρ M : ℝ}
    {w} (hw : Major w M)
    (hj : ∀ y, f y ≠ 0 → x - y ∈ tsupport κ →
      ∃ A, JetBoundAt k σ ρ κ (x - y) A ∧ A * ‖f y‖ ≤ w y) :
    JetBoundAt k σ ρ (kconv κ f) x M := by
  refine ((h.ijet k).bound hw.int (Eventually.of_forall fun y => ?_)).weaken hw.mass
  by_cases hy : f y = 0
  · simp only [hy, map_zero]
    exact JetBoundAt.zero.weaken (hw.nonneg _)
  by_cases hz : x - y ∈ tsupport κ
  · obtain ⟨A, hj', hjw⟩ := hj y hy hz
    exact ((jetNorm_sub hj').clm_apply (.const _)).weaken hjw
  · refine (JetBoundAt.zero.congr ?_).weaken (hw.nonneg _)
    filter_upwards [(continuousAt_id.sub continuousAt_const).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz)] with z hz
    exact DFunLike.congr_fun hz _

private theorem far_conv (h : RieszBound s C K) (hs : s ≤ d)
    (hf : Continuous f) (hc : HasCompactSupport f)
    {r} (hr : 0 < r) (hx : ∀ y ∈ tsupport f, r ≤ ‖x - y‖) (L k) :
    JetBoundAt k 2 (r / C) (kconv (K L) f) x (C * r ^ (s - (d : ℝ)) * ∫ y, ‖f y‖) := by
  have ho : x ∉ tsupport f := by simpa [hr.not_ge] using hx x
  have hw : Major (fun y => ‖f y‖) (∫ y, ‖f y‖) :=
    ⟨fun _ => norm_nonneg _, (hf.integrable_of_hasCompactSupport hc).norm, le_rfl⟩
  have hC := h.pos
  refine (kernel_off h hf (.inr hc) ho).major (hw.mul (by positivity)) ?_
  intro y hy _
  have hd := hx y (subset_tsupport f hy)
  refine ⟨_, (h.jetNorm L (norm_pos_iff.mp (hr.trans_le hd)) k).shrink (by gcongr), ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr hd (sub_nonpos.mpr hs)) hC.le) (norm_nonneg _)

variable {r t D A : ℝ}

private theorem tail_conv (h : RieszBound s C K)
    (ht : Split L r t) (hf : Continuous f) (hD : 0 < D) (hsees : SeesAtMost L D f x)
    (ha : ∀ y ∈ closedBall x D, ‖f y‖ ≤ A)
    {S M} (hw : Major (weight s x S) M) (hS : closedBall x D \ ball x (r / 4) ⊆ S)
    (k : ℕ) :
    JetBoundAt k 2 (r / (4 * C)) (kconv (kernelTail K L t) f) x (2 * C * M * A) := by
  have hA := (norm_nonneg _).trans (ha x (mem_closedBall_self hD.le))
  have hC := h.pos
  rw [mul_right_comm]
  refine (kernel_tails h hf (sees_compact hsees) ht.pos x).major (hw.mul (by positivity)) ?_
  intro y hy hz
  have hm := ht.annulus h hsees (subset_tsupport f hy) hz
  refine ⟨_, (tail_jetNorm_basic h L t (x - y) k).shrink ?_, ?_⟩
  · rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (ht.inner h hz) hC.le
  · rw [weight_mem (hS hm), dist_eq_norm, mul_right_comm _ A]
    exact mul_le_mul_of_nonneg_left (ha _ hm.1) (by positivity)

theorem log_tail [NeZero d] (h : RieszBound 0 C K)
    (ht : Split L r t) (hf : Continuous f) (hD : r ≤ D) (hsees : SeesAtMost L D f x)
    (ha : ∀ y ∈ closedBall x D, ‖f y‖ ≤ A) (k : ℕ) :
    JetBoundAt k 2 (r / (4 * C)) (kconv (kernelTail K L t) f) x
      (6 * C * shellC d * (1 + Real.log (D / r)) * A) :=
  (tail_conv h ht hf (ht.rpos.trans_le hD) hsees ha (major_log ht.rpos hD x) Subset.rfl k).weaken
    (le_of_eq (by ring))

end KernelSide

private theorem split_conv (h : RieszBound s C K) (hs : 0 < s)
    (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f) {r} (hr : 0 < r) :
    kconv (K L) f = kconv (K r) f + kconv (kernelTail K L r) f := by
  funext x
  change (∫ y, K L (x - y) (f y)) =
    kconv (K r) f x + ∫ y, K L (x - y) (f y) - K r (x - y) (f y)
  rw [kconv, integral_sub (conv_int h hs hf hc x)
    (conv_int h hs hf (.inl hr) x), add_sub_cancel]

theorem convolution : RieszTheory.Convolution C K where
  kd := kd_bound
  conv_int := fun h hs _ hf _ hc => conv_int h hs hf hc
  contDiff_conv h hs _ _ hf _ hc := cd_conv h hs hf hc
  cx_conv h hs _ _ _ hf _ hc :=
    cx_pos (h.locallyIntegrable hs _) hf (hc.imp_left h.hasCompactSupport)
  conv_add h hs _ _ hf hg _ hc := by
    funext x
    simp only [kconv, Pi.add_apply, map_add]
    exact integral_add (conv_int h hs hf (hc.imp_right And.left) x)
      (conv_int h hs hg (hc.imp_right And.right) x)
  conv_sub h hs _ _ hf hg _ hc := by
    funext x
    simp only [kconv, Pi.sub_apply, map_sub]
    exact integral_sub (conv_int h hs hf (hc.imp_right And.left) x)
      (conv_int h hs hg (hc.imp_right And.right) x)
  partialDeriv_conv h hs _ hf _ hc _ := funext fun x =>
    pos_deriv (h.locallyIntegrable hs _) hf (loc_cut h hc) x _
  split_conv h hs _ hf _ hc _ hr := split_conv h hs hf hc hr
  tail_int h _ hf _ hc _ hr x := ((kernel_tails h hf hc hr x).ijet 0).integrable
  away h _ hf _ hc _ hx :=
    let ht := kernel_off h hf hc hx
    ⟨(ht.ijet 0).integrable, ht.smooth_conv, ht.deriv_conv⟩
  fderiv_tail_conv h _ hf _ hc _ hr := by
    rw [← kd_tail h]
    have ht := kernel_tails h hf hc hr
    exact ⟨contDiff_iff_contDiffAt.mpr fun x => (ht x).smooth_conv,
      funext fun x => (ht x).deriv_conv⟩
  norm_conv_le h _ hs _ _ _ hD _ hsees A hA := by
    simpa using growth_bound (α := 0) h (by simpa) hD hsees
      (B := A) (fun y hy => by simpa using hA y hy)
  jetNorm_conv h _ hs f _ hf _ _ hD x hsees _ _ _ hA := by
    refine jetNorm_param (f := fun _ => f) (x := id) h hs (hf.comp contDiff_snd) contDiff_id x hD
      (hsees.imp_right fun h _ => h) ?_
    intro y hy
    exact jetNorm_sub (hA (x - y) (mem_closedBall'.mpr (by simpa [dist_eq_norm] using hy)))
  jetNorm_conv_far h hs _ hf _ hc _ hr x hx := by
    refine far_conv h hs hf
      (.of_support_subset_isCompact (isCompact_closedBall ..) hc) hr (fun y hy => ?_)
    have hy' := mem_closedBall_zero_iff.mp (closure_minimal hc isClosed_closedBall hy)
    exact le_trans (by linarith only [hx, hy']) (norm_sub_norm_le x y)
  jetNorm_tail_one h _ _ hf _ _ hD x hsees _ hr hL _ ha k := by
    simpa only [Real.rpow_one, div_one, mul_assoc] using
      tail_conv h (Split.full hr hL) hf hD hsees ha (major_ball one_pos hD x) sdiff_subset k
  jetNorm_tail_zero h _ _ hf _ _ _ hsees _ hr hD hL _ ha :=
    log_tail h (Split.full hr hL) hf hD hsees ha
  smooth_joint h hs _ _ _ _ _ hf _ hc :=
    smooth_joint (h.locallyIntegrable hs _) hf (hc.imp_left h.hasCompactSupport)
  fderiv_param h hs _ _ _ _ hf _ hc :=
    fderiv_param (h.locallyIntegrable hs _) hf (hc.imp_left h.hasCompactSupport)
  jetNorm_param h hs _ _ _ _ _ _ hf _ _ hx _ _ hD hc _ _ _ hA :=
    jetNorm_param h hs hf hx _ hD hc hA
  jetNorm_joint_decay h hs hs' _ _ _ _ _ _ hf _ hD hc _ _ _ _ hA :=
    joint_decay h hs hs' hf hD hc hA

end BiotSavart.KernelProof

end

end OAI.Analysis.PotentialTheory
