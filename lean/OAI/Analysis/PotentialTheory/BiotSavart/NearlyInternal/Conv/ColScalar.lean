module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.Conv.ColLift
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
public import OAI.Analysis.AsymptoticField.SpatialIntegral.SpaceIntegralRepresentatives
import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic


open OAI.Analysis.AsymptoticField SmoothRepresentative
open SpatialIntegral OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.PotentialTheory

@[expose] public noncomputable section

namespace BiotSavart.NearlyInternal.Conv

open Function Set Filter Metric
open scoped Topology FastCol FastVector

variable [Scale]

/-!
## Well-definedness of nearly internal potential operators of positive order
-/

open _root_.MeasureTheory
variable {𝕜 : Type} [RCLike 𝕜] {f : AsymptoticVector3 → Col 𝕜} {g : RepresentativeSequence (R3 → 𝕜)}

/-- Raw convolution. -/
def raw (K : R3 → ℝ) (g : R3 → 𝕜) : R3 → 𝕜 :=
  kconv (ak 𝕜 K) g

structure Positive (s : ℝ) (K : R3 → ℝ) : Prop where
  kernel : IsCKernel s K
  pos : 0 < s

variable [RieszTheory] {s : ℝ} {K : R3 → ℝ}

namespace Positive

lemma raw_bound (h : Positive s K) (hg : CompactRep g f)
    (a : ℝ) (hb : Ev i, support (g i) ⊆ closedBall 0 (scalePower a i)) :
    ∃ U : Col 𝕜, Represents (fun i => raw K (g i) 0) U ∧ ∃ y, ‖U‖ ≤ Real.exp a ^ s * ‖f y‖ := by
  obtain ⟨C, B, hB, rfl⟩ := h.kernel
  obtain ⟨y, A, hA, hy⟩ := hg.max
  have hr : Represents (fun i => scalePower a i ^ s) (crpow (cpowN a) s) := by
    refine ((represents_cpowN a).crpow_nonneg h.pos.le).congr (.of_forall fun i => ?_)
    rw [abs_of_pos (scalePower_pos _ _)]
  let M := shellC 3 * C / s
  have hb' : Ev i, ‖raw (B 0) (g i) 0‖ ≤ M * scalePower a i ^ s * A i := by
    filter_upwards [hb, hy] with i hi hi'
    exact ((riesz_ak 𝕜 hB).norm_conv_le h.pos (scalePower_pos a i) (.inr hi)
      (fun y _ => hi' y)).trans (le_of_eq (by dsimp [M]; ring))
  obtain ⟨U, hU, hu⟩ := represents_bound (((represents_fixed M).mul hr).mul hA) hb'
  refine ⟨_, hU, y, hu.trans ?_⟩
  rw [norm_mul, norm_cmag, norm_mul, norm_crpow, norm_cpowN, mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (norm_fixed_le _)

private lemma raw_sub (h : Positive s K)
    {g' : RepresentativeSequence (R3 → 𝕜)} {f'} (hg : CompactRep g f) (hg' : CompactRep g' f') :
    Ev i, raw K (g i - g' i) = raw K (g i) - raw K (g' i) := by
  obtain ⟨_, _, hB, rfl⟩ := h.kernel
  filter_upwards [hg.cont, hg'.cont, hg.supp.compact, hg'.supp.compact] with i hc hc' hs hs'
  exact (riesz_ak 𝕜 hB).conv_sub h.pos hc hc' (.inr ⟨hs, hs'⟩)

-- At zero, well-defined regardless of representative: apply the bound
-- to the difference, which represents zero.
private lemma at_zero (h : Positive s K) (f : AsymptoticVector3 → Col 𝕜) :
    ∃ U : Col 𝕜, ∀ g, CompactRep g f → Represents (fun i => raw K (g i) 0) U := by
  by_cases he : ∃ g, CompactRep g f
  swap; · exact ⟨0, fun g hg => (he ⟨g, hg⟩).elim⟩
  obtain ⟨g, hg⟩ := he
  obtain ⟨a, ha⟩ := hg.supp
  obtain ⟨U, hU, _⟩ := h.raw_bound hg a ha
  refine ⟨U, fun g' hg' => ?_⟩
  obtain ⟨b, hb⟩ := (hg'.sub hg).supp
  obtain ⟨V, hV, y, hy⟩ := h.raw_bound (hg'.sub hg) b hb
  have : V = 0 := by simpa using hy
  rw [← zero_add U, ← this]
  refine (hV.add hU).congr ?_
  filter_upwards [h.raw_sub hg' hg] with i hi
  exact eq_sub_iff_add_eq.mp (congrFun hi 0)

omit [Scale] [RieszTheory] in
lemma raw_shift (K : R3 → ℝ) (g : R3 → 𝕜) (a x) :
    raw K (fun y => g (a + y)) x = raw K g (a + x) := by
  unfold raw kconv
  symm
  rw [← integral_add_left_eq_self _ a]
  simp

-- Evaluate elsewhere by translation to zero.
lemma rep (h : Positive s K) (hg : CompactRep g f) :
    SpatialRep (fun i => raw K (g i)) (cKConv K f) := by
  have hex : ∃ u, ∀ g, CompactRep g f → SpatialRep (fun i => raw K (g i)) u := by
    choose u hu using fun z : AsymptoticVector3 => h.at_zero (fun y => f (z + y))
    refine ⟨u, fun g hg => spatial (fun hx => (hu _ _ (hg.shift hx)).congr ?_)⟩
    exact .of_forall fun i => by rw [raw_shift, add_zero]
  exact Classical.epsilon_spec hex g hg

lemma niOn {P : Type} {G} [Model P G] {S : Set P} {u : P × AsymptoticVector3 → Col 𝕜}
    (h : Positive s K) (hu : NearlyInternalOn u (S ×ˢ univ)) (hs : UniformSupportOn u S) :
    NearlyInternalOn (cSpatial (cKConv K) u) (S ×ˢ univ) := by
  obtain ⟨v, hv⟩ := compact_param hu hs
  exact ⟨fun i p => raw K (v i p.1) (WithLp.toLp 2 p.2), fun _ _ hp hx =>
    h.rep (hv hx.fst hp.1) trivial hx.snd⟩

lemma shift (h : Positive s K) (hf : Test f) (a x) :
    cKConv K (fun y => f (a + y)) x = cKConv K f (a + x) := by
  obtain ⟨g, hg⟩ := hf.compact
  obtain ⟨y, hy⟩ := exists_represents (CEu.ofVc x)
  obtain ⟨b, hb⟩ := exists_represents (CEu.ofVc a)
  exact ((h.rep (hg.shift hb)).apply hy).eq
    (((h.rep hg).apply (hb.add hy)).congr (.of_forall fun _ => (raw_shift ..).symm))

lemma sub (h : Positive s K) {f' : AsymptoticVector3 → Col 𝕜} (hf : Test f) (hf' : Test f') :
    cKConv K (f - f') = cKConv K f - cKConv K f' := by
  obtain ⟨g, hg⟩ := hf.compact
  obtain ⟨g', hg'⟩ := hf'.compact
  funext x
  obtain ⟨y, hy⟩ := exists_represents (CEu.ofVc x)
  refine (((h.rep (hg.sub hg')).apply hy).congr ?_).eq
    (((h.rep hg).apply hy).sub ((h.rep hg').apply hy))
  exact (h.raw_sub hg hg').mono fun _ hi => congrFun hi _

lemma smul (h : Positive s K) (a : 𝓡) (hf : Test f) :
    cKConv K (a • f) = a • cKConv K f := by
  obtain ⟨g, hg⟩ := hf.compact
  obtain ⟨b, hb⟩ := exists_represents a
  funext x
  obtain ⟨y, hy⟩ := exists_represents (CEu.ofVc x)
  refine (((h.rep (hg.smul hb)).apply hy).congr ?_).eq (hb.smul ((h.rep hg).apply hy))
  refine .of_forall fun _ => ?_
  simp [raw, kconv, integral_smul]

-- Sharp constant by working in slightly larger balls.
lemma near_bound (h : Positive s K) (hf : Test f)
    {D} (hD : 0 < D) {x} (hc : support f ⊆ closedBall x D) {A} (hA : ∀ y, ‖f y‖ ≤ A) :
    ‖cKConv K f x‖ ≤ D ^ s * A := by
  rw [← add_zero x, ← h.shift hf]
  have hl : Tendsto (fun d => d ^ s * A) (𝓝[>] D) (𝓝 (D ^ s * A)) :=
    ((continuousAt_id.rpow_const (.inl hD.ne')).mul_const _).continuousWithinAt
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change D < d at hd
  obtain ⟨_, hg, hs⟩ := compact_ball (f := fun y => f (x + y))
    (hf.reg.ni.after (by fun_prop))
    (hd.trans_eq (Real.exp_log (hD.trans hd)).symm) (fun y hy => by
      by_contra hn
      have hz := hc hn
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hz
      exact hy.not_ge hz)
  obtain ⟨_, hr, y, hy⟩ := h.raw_bound hg _ hs
  rw [hr.eq ((h.rep hg).apply Represents.zero), Real.exp_log (hD.trans hd)] at hy
  exact hy.trans (mul_le_mul_of_nonneg_left (hA (x + y)) (Real.rpow_nonneg (hD.trans hd).le _))

end Positive

/-!
## Offsite integral formulas
-/

/-- Offsite formula-integrand after switching to the spatial integral. -/
def tail (K : R3 → ℝ) (f : AsymptoticVector3 → Col 𝕜) (x y : AsymptoticVector3) :=
  cKernel K (x - y) • f y

-- The raw source can be made to vanish near the point; this makes
-- the raw integrand continuous and representing on the diagonal too.
lemma Positive.off (h : Positive s K) (hf : NearlyInternal f) (hc : BoundedSupport f)
    {x} (hx : x ∉ tsupport f) :
    cKConv K f x = spaceIntegral (tail K f x) := by
  let z := CEu.ofVc x
  obtain ⟨y, hy⟩ := exists_represents z
  obtain ⟨g, hg, hole⟩ := compact_away (z := z) hf hc hx
  obtain ⟨a, ha⟩ := hg.supp
  refine ((h.rep hg).apply hy).eq (spaceIntegral_represents_v
    (g := fun i w => K (y i - w) • g i w) ?_ (polyGrowth_scalePower a) ?_ ?_)
  · intro w q hw
    change Represents w (CEu.ofVc q) at hw
    by_cases he : x = q
    · subst q
      rw [tail, image_eq_zero_of_notMem_tsupport hx, smul_zero]
      exact Represents.zero.congr ((hole hw).mono fun _ hi => by
        simp [image_eq_zero_of_notMem_tsupport hi])
    have hz : z ≠ CEu.ofVc q := he
    exact (kernel_represents h.kernel (hy.sub hw) (sub_ne_zero.mpr hz)).smul (hg.rep.apply hw)
  · filter_upwards [ha] with i hi w hw
    have : g i w = 0 := by_contra fun e => hw.not_ge (mem_closedBall_zero_iff.mp (hi e))
    simp [this]
  · filter_upwards [hole hy, hg.cont] with i hi hc
    rw [continuous_iff_continuousAt]
    intro w
    by_cases he : y i = w
    · subst w
      refine (continuousAt_const (y := 0)).congr ?_
      exact (notMem_tsupport_iff_eventuallyEq.mp hi).mono fun w hw => by
        simp [show g i w = 0 from hw]
    obtain ⟨_, _, hB, rfl⟩ := h.kernel
    exact ((hB.smooth 0 (sub_ne_zero.mpr he)).continuousAt.comp
      (continuousAt_const.sub continuousAt_id)).smul hc.continuousAt

lemma joint_regular (h : IsCKernel s K) (hf : Regular f)
    {x} (hx : x ∉ tsupport f) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ RegularOn (fun p => tail K f p.1 p.2) (U ×ˢ univ) := by
  obtain ⟨r, hr, hs⟩ := isOpen_iff.mp (isClosed_tsupport f).isOpen_compl _ hx
  let U := ball x r
  refine ⟨U, isOpen_ball, mem_ball_self hr, ?_⟩
  have hu : OpenRep U := .ball _ _
  let A : Set (AsymptoticVector3 × AsymptoticVector3) := (fun p => p.1 - p.2) ⁻¹' {0}ᶜ
  have ha : RegularOn (fun p => tail K f p.1 p.2) A :=
    ((kernel_reg h).comp (f := fun p : AsymptoticVector3 × AsymptoticVector3 => p.1 - p.2) (S := A)
      (by fun_prop) (fun _ hp => hp)).smul (hf.after (f := Prod.snd) (by fun_prop))
  have hb : RegularOn (fun p => tail K f p.1 p.2) (U ×ˢ U) := by
    refine (show RegularOn (fun _ => (0 : Col 𝕜)) _ from by fun_prop).congr (fun p hp => ?_)
    simp [tail, image_eq_zero_of_notMem_tsupport (hs hp.2)]
  have ho : OpenRep A := (OpenRep.compl_singleton 0).preimage (by fun_prop)
  refine (ha.union hb ho (hu.prod hu)).mono (fun p hp => ?_)
  by_cases he : p.1 = p.2
  · exact .inr ⟨hp.1, he ▸ hp.1⟩
  exact .inl (sub_ne_zero.mpr he)

lemma regular_tail (h : IsCKernel s K) (hf : Regular f) {x} (hx : x ∉ tsupport f) :
    Regular (tail K f x) := by
  obtain ⟨_, _, hm, ht⟩ := joint_regular h hf hx
  exact ht.holdLeft hm

lemma dirDerivWithin_tail (h : IsCKernel s K) (j) {x} (hx : x ∉ tsupport f) (y) :
    dirDerivWithin univ (asymptoticUnitVec j)
      (fun z => tail K f z y) x = tail (partialDeriv j K) f x y := by
  unfold tail
  by_cases he : x = y
  · subst y; simp [image_eq_zero_of_notMem_tsupport hx, dirDerivWithin_const]
  have hz := sub_ne_zero.mpr he
  rw [← kernel_dirDerivWithin h j hz]
  have a : HasRegularDerivAlongAt x (asymptoticUnitVec j) (fun z => z - y) (asymptoticUnitVec j) :=
    (HasRegularDerivAlongAt.id.sub (.const _)).of_eq (sub_zero _)
  have b := a.after _ ((kernel_reg h).regAt (compl_singleton_mem_nhds hz))
  exact (b.smul_const _).eqn

lemma dirDerivWithin_tail_integral (h : IsCKernel s K) (hf : Regular f) (hc : BoundedSupport f) (j)
    {x} (hx : x ∉ tsupport f) :
    dirDerivWithin univ (asymptoticUnitVec j) (fun z => spaceIntegral (tail K f z)) x =
      spaceIntegral (tail (partialDeriv j K) f x) := by
  obtain ⟨U, ho, hm, ht⟩ := joint_regular h hf hx
  have hb : UniformSupportOn (fun p => tail K f p.1 p.2) U :=
    hc.imp fun _ h _ _ y hy => by simp [tail, h y hy]
  exact (RegOn.cds_spaceIntegral_open ht hb ho hm [asymptoticUnitVec j]).trans
    (congrArg spaceIntegral (funext (dirDerivWithin_tail h j hx)))

omit [Scale] in
lemma kernel_iteratedPartialDeriv (h : IsCKernel s K) (js) :
    IsCKernel (s - (js.length : ℝ)) (iteratedPartialDeriv js K) := by
  induction js with
  | nil => simpa
  | cons j js ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← sub_sub]
    exact kernel_partialDeriv ih j

lemma Positive.off_cds (h : Positive s K) (hf : Regular f) (hc : BoundedSupport f) (js)
    {x} (hx : x ∉ tsupport f) :
    cds univ (js.map asymptoticUnitVec) (cKConv K f) x =
      spaceIntegral (tail (iteratedPartialDeriv js K) f x) := by
  induction js generalizing x with
  | nil => exact h.off hf.ni hc hx
  | cons j js ih =>
    have he : cds univ (js.map asymptoticUnitVec) (cKConv K f) =ᶠ[𝓝 x]
        fun z => spaceIntegral (tail (iteratedPartialDeriv js K) f z) :=
      eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hx) (fun _ hy => ih hy)
    rw [List.map_cons, cds, dirDerivWithin_congr_near he]
    exact dirDerivWithin_tail_integral (kernel_iteratedPartialDeriv h.kernel js) hf hc j hx

/-! ## Positive-order operator bounds -/

omit [Scale] [RieszTheory] in
lemma notMem_of_far {X Y : Type} [MetricSpace X] [Zero Y] {f : X → Y} {D : ℝ} {c : X}
    (hc : support f ⊆ closedBall c D) {x} (hx : D < dist x c) :
    x ∉ tsupport f :=
  fun he => hx.not_ge (closure_minimal hc isClosed_closedBall he)

-- Off-support estimate from kernel decay.
lemma far_bound (h : IsCKernel s K) (hf : Regular f) {D : ℝ} (hD : 0 < D)
    {c} (hc : support f ⊆ closedBall c D) {x} (hx : D < dist x c) {A} (hA : ∀ y, ‖f y‖ ≤ A) :
    ‖spaceIntegral (tail K f x)‖ ≤ D ^ 3 * (dist x c ^ (s - 3) * A) := by
  rw [mul_comm]
  refine norm_spaceIntegral_le_ball (regular_tail h hf (notMem_of_far hc hx)).ni c (by positivity)
    (fun _ hy => mem_closedBall_iff_norm.mp (hc fun e => hy (by simp [tail, e]))) (fun y => ?_)
  rw [tail, norm_smul]
  by_cases hy : f y = 0
  · have := (norm_nonneg _).trans (hA y)
    rw [hy, norm_zero, mul_zero]
    positivity
  have he : ‖x - y‖ = dist x c := by
    have : IsUltrametricDist AsymptoticVector3 := ModelVectorSpace.ultraDist
    rw [dist_eq_norm]
    apply um_eq_of_near
    rw [sub_sub_sub_cancel_left, norm_sub_rev c, ← dist_eq_norm, ← dist_eq_norm]
    exact lt_of_le_of_lt (hc hy) hx
  rw [← he]
  exact mul_le_mul (kernel_bound h (norm_pos_iff.mp (he.symm ▸ hD.trans hx)))
    (hA y) (by positivity) (by positivity)

lemma Positive.operator (h : Positive s K) : COp s (cKConv (𝕜 := 𝕜) K) where
  add' hf hg := by rw [← sub_eq_iff_eq_add, ← h.sub (hf.add hg) hg, add_sub_cancel_right]
  smul' a _ hf := h.smul a hf
  shift' a _ hf := h.shift hf a
  ni hf := h.niOn hf.reg.ni hf.supp
  bound hf D hD c hc A hA x hx := by
    rcases le_or_gt (dist x c) D with hn | hf'
    · have : IsUltrametricDist AsymptoticVector3 := ModelVectorSpace.ultraDist
      rw [IsUltrametricDist.closedBall_eq_of_mem (mem_closedBall.mpr hn)] at hc
      exact h.near_bound hf hD hc hA
    have hs := hx.resolve_right (Ne.symm (dist_pos.mp (hD.trans hf')))
    rw [h.off hf.reg.ni hf.supp (notMem_of_far hc hf')]
    refine (far_bound h.kernel hf.reg hD hc hf' hA).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans (hA x))
    calc
      _ ≤ D ^ 3 * D ^ (s - 3) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hD hf'.le (sub_nonpos.mpr hs))
          (by positivity)
      _ = D ^ s := by rw [← Real.rpow_ofNat, ← Real.rpow_add hD, add_sub_cancel]

theorem scalar : KernelAPI.Scalar s K where
  rep h _ hx _ hg := kernel_represents h (z := CEu.ofVc _) hg hx
  bound := kernel_bound
  regOn := kernel_reg
  cd := kernel_dirDerivWithin
  regular_tail h := regular_tail h
  conv_off h hs := Positive.off ⟨h, hs⟩
  conv_off_cds h hs := Positive.off_cds ⟨h, hs⟩

end BiotSavart.NearlyInternal.Conv

end

end OAI.Analysis.PotentialTheory
