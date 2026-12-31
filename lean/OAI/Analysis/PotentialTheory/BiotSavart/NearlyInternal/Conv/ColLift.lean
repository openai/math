module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.PotentialTheory.BiotSavart.KernelProof.ProofBase
public import OAI.Analysis.VectorCalculus.PartialDerivatives
public import OAI.Analysis.AsymptoticField.ElemBasic
public import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
public import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac


open OAI.Analysis.AsymptoticField SmoothRepresentative
open SpatialIntegral OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.PotentialTheory

@[expose] public noncomputable section

namespace BiotSavart.NearlyInternal.Conv

open Function Set Filter Metric
open scoped Topology FastCol FastVector

variable [Scale]

section

/-!
## Compact representatives: support and sup norm
-/

variable {𝕜 : Type} [RCLike 𝕜] {f : AsymptoticVector3 → Col 𝕜} {g : RepresentativeSequence (R3 → 𝕜)}
  {x : RepresentativeSequence R3} {z : CEu 3}

theorem SpatialRep.apply (h : SpatialRep g f) (hx : Represents x z) :
    Represents (fun i => g i (x i)) (f z.toVc) :=
  h trivial (Rep.ofEuclid hx)

lemma spatial {f : AsymptoticVector3 → Col 𝕜}
    (h : ∀ {x : RepresentativeSequence R3} {z : CEu 3},
      Represents x z → Represents (fun i => g i (x i)) (f z.toVc)) :
    SpatialRep g f := fun _ _ _ hx => h (Rep.toEuclid hx)

namespace PolySupport

variable {Y Z : Type} [Zero Y] [Zero Z]
  {g : RepresentativeSequence (R3 → Y)} {g' : RepresentativeSequence (R3 → Z)}

theorem of_tsupport (h : PolySupport g) (he : ∀ i, tsupport (g' i) ⊆ tsupport (g i)) :
    PolySupport g' :=
  h.imp fun _ ha => ha.mono fun _ hi => (subset_tsupport _).trans
    ((he _).trans (closure_minimal hi isClosed_closedBall))

theorem of_support (h : PolySupport g) (he : ∀ i y, g i y = 0 → g' i y = 0) :
    PolySupport g' :=
  h.of_tsupport fun i => closure_mono fun _ hy e => hy (he i _ e)

theorem compact (h : PolySupport g) : Ev i, HasCompactSupport (g i) :=
  h.choose_spec.mono fun _ hi => HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) hi

theorem sub {W : Type} [AddGroup W] {g g' : RepresentativeSequence (R3 → W)}
    (h : PolySupport g) (h' : PolySupport g') :
    PolySupport (g - g') := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨max a b, ?_⟩
  filter_upwards [ha, hb] with i h₁ h₂
  exact (support_sub ..).trans (union_subset
    (h₁.trans (closedBall_subset_closedBall (scalePower_mono (le_max_left _ _) _)))
    (h₂.trans (closedBall_subset_closedBall (scalePower_mono (le_max_right _ _) _))))

theorem centered (h : PolySupport g) (hx : PolyGrowth x) :
    ∃ a, Ev i, support (g i) ⊆ closedBall (x i) (scalePower a i) := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp ((polyGrowth_scalePower b).add hx.mag)
  refine ⟨a, ?_⟩
  filter_upwards [ha, hb] with i hi hc y hy
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans <| (add_le_add_left (mem_closedBall_zero_iff.mp (hc hy)) _).trans
    ((le_abs_self _).trans hi)

theorem shift (h : PolySupport g) (hx : PolyGrowth x) :
    PolySupport (fun i y => g i (x i + y)) := by
  obtain ⟨a, ha⟩ := h.centered hx
  exact ⟨a, ha.mono fun i hi y hy => by
    simpa [mem_closedBall, dist_eq_norm] using (hi (show _ from hy) : x i + y ∈ _)⟩

end PolySupport

lemma represents_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : RepresentativeSequence ℝ} {T : 𝓡} (ht : Represents t T) {u : RepresentativeSequence E}
    (h : Ev i, ‖u i‖ ≤ t i) :
    ∃ U : Col E, Represents u U ∧ ‖U‖ ≤ ‖T‖ := by
  have hp : PolyGrowth u := ht.poly.mono (h.mono fun _ hi => hi.trans (le_abs_self _))
  have hr := DCol.represents_lift hp
  exact ⟨_, hr, norm_mono_cmag (hr.cmag.le ht h)⟩

/-- Use an actual maximum on the raw support ball.
Thus pointwise sharp bounds, even just on the external function,
are automatically uniform, with no loss. -/
theorem PolySupport.max {Y : Type} [NormedAddCommGroup Y] {g : RepresentativeSequence (R3 → Y)}
    (h : PolySupport g) (hc : Ev i, Continuous (g i)) :
    ∃ x : RepresentativeSequence R3, PolyGrowth x ∧ (Ev i, ∀ y, ‖g i y‖ ≤ ‖g i (x i)‖) := by
  obtain ⟨a, ha⟩ := h
  have h : Ev i, ∃ x, ‖x‖ ≤ scalePower a i ∧ ∀ y, ‖g i y‖ ≤ ‖g i x‖ := by
    filter_upwards [ha, hc] with i hi hg
    obtain ⟨x, hx, hm⟩ := (isCompact_closedBall 0 (scalePower a i)).exists_isMaxOn
      ⟨0, mem_closedBall_self (scalePower_pos _ _).le⟩ hg.norm.continuousOn
    refine ⟨x, mem_closedBall_zero_iff.mp hx, fun y => ?_⟩
    by_cases hy : g i y = 0
    · rw [hy, norm_zero]; positivity
    exact hm (hi hy)
  obtain ⟨x, hx⟩ := holds_exists.mp h
  exact ⟨x, polyGrowth_iff_le_scalePower.mpr
    ⟨a, hx.mono fun _ => And.left⟩, hx.mono fun _ => And.right⟩

namespace CompactRep

variable {f' : AsymptoticVector3 → Col 𝕜} {g' : RepresentativeSequence (R3 → 𝕜)}

theorem max (h : CompactRep g f) :
    ∃ z A, Represents A (cmag (f z)) ∧ (Ev i, ∀ y, ‖g i y‖ ≤ A i) := by
  obtain ⟨x, hp, hx⟩ := h.supp.max h.cont
  exact ⟨_, _, (h.rep.apply (represents_realiz hp)).cmag, hx⟩

theorem sub (h : CompactRep g f) (h' : CompactRep g' f') :
    CompactRep (g - g') (f - f') :=
  ⟨spatial (fun hx => (h.rep.apply hx).sub (h'.rep.apply hx)),
    (h.cont.and h'.cont).mono fun _ hi => hi.1.sub hi.2,
    h.supp.sub h'.supp⟩

theorem shift (h : CompactRep g f) (hx : Represents x z) :
    CompactRep (fun i y => g i (x i + y)) (fun y => f (z.toVc + y)) :=
  ⟨spatial (fun hy => h.rep.apply (hx.add hy)),
    h.cont.mono fun _ hi => hi.comp (continuous_const.add continuous_id),
    h.supp.shift hx.poly⟩

theorem smul (h : CompactRep g f) {a : RepresentativeSequence ℝ} {b : 𝓡} (ha : Represents a b) :
    CompactRep (fun i => a i • g i) (b • f) :=
  ⟨spatial (fun hx => ha.smul (h.rep.apply hx)),
    h.cont.mono fun _ hi => continuous_const.smul hi,
    h.supp.of_support (fun _ _ he => by simp [he])⟩

end CompactRep

/-! ### Representatives with support restrictions -/

section

variable {P : Type} {G} [Model P G] {S : Set P} {u : P × AsymptoticVector3 → Col 𝕜}

/-- A continuous representative, also with parameters.
Two support constraints (size and an optional hole); interpolate
internal support, cut and smooth with near-support control. Here the given
vacuum on `V` will allow exact vanishing on representatives outside `W`. -/
private theorem crop (hu : NearlyInternalOn u (S ×ˢ univ))
    {R a : ℝ} (ha : R < Real.exp a) (hc : ∀ p ∈ S, ∀ x, R < ‖x‖ → u (p, x) = 0)
    {V W : Set (CEu 3)} (hv : OpenRep V) (hw : OpenRep W) (cover : Vᶜ ⊆ W)
    (hole : ∀ p ∈ S, ∀ z ∈ V, u (p, z.toVc) = 0) :
    ∃ v : ∀ i, G i → R3 → 𝕜, ∀ {t} {p}, Represents t p → p ∈ S →
      CompactRep (fun i => v i (t i)) (fun y => u (p, y)) ∧
      (Ev i, support (v i (t i)) ⊆ closedBall 0 (scalePower a i)) ∧
      ∀ {x z}, Represents x z → z ∉ W → Ev i, x i ∉ tsupport (v i (t i)) := by
  obtain ⟨K, hk, h₁, h₂⟩ := exists_kSet_between_balls (0 : CEu 3) ha
  let U := ball 0 (Real.exp a) ∩ W
  have ho : OpenRep U := (OpenRep.ball ..).inter hw
  -- An internal `m` containing representatives of `K` outside `V`, and lying in
  -- the representatives of `U`.
  obtain ⟨_, ⟨m, hm⟩, keep, bound⟩ :=
    (hk.closed_reps.and hv.nOpen.not).interpolation ho.nOpen
      (by
        rintro _ ⟨⟨z, hz, hx⟩, hn⟩
        exact ⟨z, ⟨h₂ hz, cover fun e => hn ⟨z, e, hx⟩⟩, hx⟩)
  classical
  obtain ⟨g, hg⟩ := hu
  -- Cut a raw representative down to `m`: we don't lose any nonzero values.
  let cut i (q : G i × R3) := if m i q.2 then g i (q.1, q.2.ofLp) else 0
  have hr : RepOn cut (fun p : P × CEu 3 => u (p.1, p.2.toVc)) (S ×ˢ univ) := by
    intro x z hz hx
    change Represents _ (u (z.1, z.2.toVc))
    by_cases h : Ev i, m i (x i).2
    · exact (hg (z := (z.1, z.2.toVc)) ⟨hz.1, trivial⟩ (hx.fst.prod (Rep.ofEuclid hx.snd))).congr
        (h.mono fun _ hi => (ite_eq_left hi).symm)
    have hz₀ : u (z.1, z.2.toVc) = 0 := by
      by_contra ne
      refine h ((hm _).mp (keep _ ⟨⟨_, h₁ ?_, hx.snd⟩, ?_⟩))
      · exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun e => ne (hc _ hz.1 _ e))
      · rintro ⟨y, hy, hxy⟩
        exact ne (hole _ hz.1 _ ((hxy.eq hx.snd) ▸ hy))
    rw [hz₀]
    exact Represents.zero.congr ((holds_not.mpr h).mono fun _ hi => (ite_eq_right hi).symm)
  -- Smooth; this only expands support infinitesimally (within representatives of U).
  obtain ⟨f, hf, smooth, near⟩ := RepOn.exists_smooth_param_support hr (K := fun i => {x | m i x})
    (fun _ x hx => ⟨x, hx.mono (fun _ hi => by_contra fun e => hi (ite_eq_right e)),
      by rw [sub_self]; exact .zero⟩)
  refine ⟨fun i => curry (f i), fun {t p} ht hp => ?_⟩
  have lands x (hx : Ev i, x i ∈ tsupport (curry (f i) (t i))) : Reps U x := by
    obtain ⟨y, hy, hxy⟩ := (near t).tsupport hx
    obtain ⟨z, hz, h⟩ := bound y ((hm _).mpr hy)
    exact ⟨z, hz, h.congr_rapid hxy⟩
  have s : Ev i, support (curry (f i) (t i)) ⊆ closedBall 0 (scalePower a i) := by
    simp only [subset_def, holds_all, holds_imp]
    intro x hx
    obtain ⟨z, hz, h⟩ := lands x (hx.mono fun _ he => subset_tsupport _ he)
    exact (h.eventually_lt (mem_ball_zero_iff.mp hz.1)).mono
      fun _ hi => mem_closedBall_zero_iff.mpr hi.le
  refine ⟨⟨spatial (fun hx => hf ⟨hp, trivial⟩ (ht.prod hx)),
    .of_forall fun _ => (smooth ..).continuous, a, s⟩, s, fun {x z} hx hn => ?_⟩
  refine holds_not.mpr fun e => ?_
  obtain ⟨_, h, h'⟩ := lands x e
  exact hn ((h'.eq hx) ▸ h.2)

omit [Scale] in
private lemma lt_exp (x : ℝ) : x < Real.exp x :=
  (lt_add_one x).trans_le (Real.add_one_le_exp x)

lemma compact_param (hu : NearlyInternalOn u (S ×ˢ univ)) (hs : UniformSupportOn u S) :
    ∃ v : ∀ i, G i → R3 → 𝕜, ∀ {t} {p}, Represents t p → p ∈ S →
      CompactRep (fun i => v i (t i)) (fun y => u (p, y)) := by
  obtain ⟨R, hR⟩ := hs
  obtain ⟨v, h⟩ := crop hu (lt_exp R) hR .empty .univ (subset_univ _)
    (fun _ _ _ => False.elim)
  exact ⟨v, fun ht hp => (h ht hp).1⟩

end

private lemma param (hf : NearlyInternal f) :
    NearlyInternalOn (fun p : 𝓡 × AsymptoticVector3 => f p.2) (univ ×ˢ univ) :=
  hf.after NearlyInternalOn.id.snd

lemma compact_ball (hf : NearlyInternal f) {R a} (ha : R < Real.exp a)
    (hs : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ g, CompactRep g f ∧ (Ev i, support (g i) ⊆ closedBall 0 (scalePower a i)) := by
  obtain ⟨_, h⟩ := crop (param hf) ha (fun _ _ => hs) .empty .univ (subset_univ _)
    (fun _ _ _ => False.elim)
  obtain ⟨hr, hs, _⟩ := h Represents.zero trivial
  exact ⟨_, hr, hs⟩

lemma Test.compact (hf : Test f) : ∃ g, CompactRep g f := by
  obtain ⟨R, hR⟩ := hf.supp
  obtain ⟨_, h, _⟩ := compact_ball hf.reg.ni (lt_exp R) hR
  exact ⟨_, h⟩

lemma compact_away (hf : NearlyInternal f) (hc : BoundedSupport f) (hz : z.toVc ∉ tsupport f) :
    ∃ g, CompactRep g f ∧ ∀ {x}, Represents x z → Ev i, x i ∉ tsupport (g i) := by
  obtain ⟨R, hR⟩ := hc
  obtain ⟨r, hr, hs⟩ := isOpen_iff.mp (isClosed_tsupport f).isOpen_compl _ hz
  obtain ⟨_, h⟩ := crop (param hf) (lt_exp R) (fun _ _ => hR)
    (.ball z r) (.compl_singleton z)
    (compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_ball_self hr)))
    (fun _ _ _ hy => image_eq_zero_of_notMem_tsupport (hs hy))
  obtain ⟨hr, _, ha⟩ := h Represents.zero trivial
  exact ⟨_, hr, fun hx => ha hx (fun e => e rfl)⟩

end

section

/-!
## Smooth descent of the kernel off zero
-/

variable {s C : ℝ} {K : R3 → ℝ} {𝕜 : Type} [RCLike 𝕜]

/-- Promote a real kernel to an operator kernel. -/
def ak (𝕜 : Type) [RCLike 𝕜] (K : R3 → ℝ) (x : R3) : 𝕜 →L[ℝ] 𝕜 :=
  ContinuousLinearMap.lsmul ℝ ℝ (K x)

omit [Scale] in
theorem riesz_ak (𝕜 : Type) [RCLike 𝕜] {B : ℝ → R3 → ℝ} (h : RieszBound s C B) :
    RieszBound s C (fun L => ak 𝕜 (B L)) :=
  KernelProof.bound_map_one h (ContinuousLinearMap.lsmul ℝ (E := 𝕜) ℝ)
    ContinuousLinearMap.opNorm_lsmul_le

variable [RieszTheory]

omit [Scale] in
lemma kernel_partialDeriv (h : IsCKernel s K) (j) : IsCKernel (s - 1) (partialDeriv j K) := by
  obtain ⟨_, _, h, rfl⟩ := h
  exact ⟨_, _, KernelProof.bound_map_one h.fderiv _ (norm_apply_unitVec_le ℝ ℝ j), rfl⟩

variable {x : RepresentativeSequence R3} {z : CEu 3}

omit [RieszTheory] in
theorem radial_represents (hx : Represents x z) (hz : z ≠ 0) (C a : ℝ) :
    Represents (fun i => C * ‖x i‖ ^ a) (fixed C * crpow (cmag z) a) := by
  simpa [mag] using (represents_fixed C).mul (hx.cmag.crpow (cmag_pos.mpr hz).ne' a)

private lemma poly_iterated {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → R3 → E} (h : RieszBound s C B) (hx : Represents x z) (hz : z ≠ 0) (n) :
    PolyGrowth (fun i => iteratedFDeriv ℝ n (B 0) (x i)) := by
  induction n generalizing E s C with
  | zero =>
    refine (radial_represents hx hz C (s - 3)).poly.mono ?_
    filter_upwards [hx.ev_ne_zero hz] with i hi
    simpa using (h.norm_le 0 hi).trans (le_abs_self _)
  | succ n ih =>
    exact (ih h.fderiv).mono (.of_forall fun i => norm_iteratedFDeriv_fderiv.ge)

theorem kernel_smooth (h : IsCKernel s K) :
    SMRepOn (fun _ => K) (cKernel K ∘ CEu.toVc) {0}ᶜ := by
  obtain ⟨C, B, h, rfl⟩ := h
  have ht : TameOn (fun _ => B 0) ({0}ᶜ : Set (CEu 3)) := by
    intro x z hz hx
    exact ⟨fun _ => (hx.ev_ne_zero hz).mono fun _ hi =>
      (h.smooth 0 hi).of_le (WithTop.coe_le_coe.mpr le_top), poly_iterated h hx hz⟩
  obtain ⟨f, hf⟩ := ht.exists_sMRepOn 𝓡
  refine hf.congr fun z hz => ?_
  have hr := hf.repOn hz (Rep.toEuclid (represents_reprSeq z.toVc))
  exact (DCol.represents_lift hr.poly).eq hr

theorem kernel_represents (h : IsCKernel s K) (hx : Represents x z) (hz : z ≠ 0) :
    Represents (fun i => K (x i)) (cKernel K z.toVc) :=
  (kernel_smooth h).repOn hz hx

theorem kernel_bound (h : IsCKernel s K) {w : AsymptoticVector3} (hz : w ≠ 0) :
    ‖cKernel K w‖ ≤ ‖w‖ ^ (s - 3) := by
  obtain ⟨x, hx⟩ := exists_represents (CEu.ofVc w)
  have hr := kernel_represents h hx hz
  obtain ⟨C, B, h, rfl⟩ := h
  have H := norm_mono_cmag (hr.cmag.le (radial_represents hx hz C (s - 3))
    ((hx.ev_ne_zero hz).mono fun _ hi => by simpa using h.norm_le 0 hi))
  rw [norm_mul, norm_crpow, norm_cmag] at H
  exact H.trans (mul_le_of_le_one_left (by positivity) (norm_fixed_le _))

theorem kernel_reg (h : IsCKernel s K) : RegularOn (cKernel K) {0}ᶜ :=
  ((kernel_smooth h).comp ((CEu.ofVc_smooth (d := 3)).mono (subset_univ _))
    (fun _ hw => hw)).regOn

theorem kernel_dirDerivWithin (h : IsCKernel s K) (j) {w} (hw : w ≠ 0) :
    dirDerivWithin univ (asymptoticUnitVec j) (cKernel K) w = cKernel (partialDeriv j K) w := by
  obtain ⟨x, hx⟩ := exists_represents (CEu.ofVc w)
  have H := ((kernel_smooth h).cd isOpen_compl_singleton.uniqueDiffOn
    (SMRepOn.represents_unitVec j)).repOn (show CEu.ofVc w ∈ {0}ᶜ from hw) hx
  rw [dirDerivWithin, fderivWithin_of_isOpen isOpen_compl_singleton
    (show CEu.ofVc w ∈ {0}ᶜ from hw)] at H
  rw [dirDerivWithin, fderivWithin_univ]
  exact H.eq (kernel_represents (kernel_partialDeriv h j) hx hw)

end

section

/-!
## Smooth compact representatives and logarithmic loss
-/

open scoped ContDiff

section

variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Model X (fun _ => E)] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelNorm X (fun _ => E)]

structure Smooth (g : RepresentativeSequence (R3 → E)) (f : AsymptoticVector3 → X) : Prop where
  rep : SMRep g (f ∘ CEu.toVc)
  support : PolySupport g
  smooth : Ev i, ContDiff ℝ ∞ (g i)

variable {g : RepresentativeSequence (R3 → E)} {f : AsymptoticVector3 → X}

theorem smooth_exists [CompleteSpace E] (hf : Regular f) (hc : BoundedSupport f) :
    ∃ g, Smooth g f := by
  obtain ⟨R, hR⟩ := hc
  have hk (z : CEu 3) (hz : cpowN R < cmag z) : f z.toVc = 0 := by
    have he := norm_mono (cpowN_pos R).le hz.le
    rw [norm_cpowN, norm_cmag] at he
    exact hR _ ((lt_exp R).trans_le he)
  obtain ⟨g, hg, hs, hn⟩ := RegOn.exists_sMRep_ball (hf.after CEu.toVc_smooth.regOn)
    (cpowN_pos R) (represents_cpowN R) hk
  exact ⟨g, hg, ⟨R, hn⟩, .of_forall hs⟩

theorem Smooth.diff (h : Smooth g f) (j : Fin 3) :
    Smooth (fun i => partialDeriv j (g i)) (dirDerivWithin univ (asymptoticUnitVec j) f) :=
  ⟨h.rep.cd uniqueDiffOn_univ (SMRepOn.represents_unitVec j),
    h.support.of_tsupport (fun _ => tsupport_partialDeriv_subset _),
    h.smooth.mono fun _ hi => contDiff_partialDeriv hi _ (by simp)⟩

end

lemma PolySupport.large {E : Type} [NormedAddCommGroup E] {g : RepresentativeSequence (R3 → E)}
    (h : PolySupport g) (hc : Ev i, Continuous (g i))
    (hp : ∀ x, PolyGrowth x → PolyGrowth (fun i => g i (x i))) :
    ∃ a, Ev i, ∀ y, ‖g i y‖ ≤ scalePower a i := by
  obtain ⟨x, hx, hm⟩ := h.max hc
  obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp (hp x hx)
  exact ⟨a, (hm.and ha).mono fun _ hi y => (hi.1 y).trans hi.2⟩

variable {𝕜 : Type} [RCLike 𝕜] {f : AsymptoticVector3 → Col 𝕜} {g : RepresentativeSequence (R3 → 𝕜)}

lemma Smooth.compact (h : Smooth g f) : CompactRep g f :=
  ⟨spatial (fun hx => h.rep.repOn trivial hx), h.smooth.mono (fun _ hi => hi.continuous),
    h.support⟩

/-- Sharp-norm nonexpansion of BS-curl on raw sequences.
Given period or support scale at most polynomial and a polynomial bound
on curl, an impulse of size `M ≼ B` induces velocity `≼ B`; the target `B`
must be at least inverse polynomial (no upper bound required). -/
lemma biotSavart_curl_growth [ImpulseTheory]
    {D L W M B : RepresentativeSequence ℝ}
      {m : RepresentativeSequence (R3 → V 3 𝕜)} {x : RepresentativeSequence R3}
    (hB : Ev i, 0 < B i) (hb : PolyGrowth B⁻¹) (hM : M ≼ B)
    (hD : PolyGrowth D) (hW : PolyGrowth W)
    (h : Ev i, 0 < D i ∧ ContDiff ℝ 1 (m i) ∧ SeesAtMost (L i) (D i) (m i) (x i) ∧
      (∀ y, ‖m i y‖ ≤ M i) ∧ (∀ y, ‖curl (m i) y‖ ≤ W i)) :
    (fun i => biotSavart (L i) (curl (m i)) (x i)) ≼ B := by
  -- Use W in a ball of radius D / K, so small as to cost at most B.
  -- Use M beyond; the loss log K is harmless.
  let K i := max 1 |D i * W i / B i|
  have hk i : 1 ≤ K i := le_max_left ..
  have hK : PolyGrowth K := by growth [hD, hW, hb]
  have bound : Ev i, ‖biotSavart (L i) (curl (m i)) (x i)‖ ≤
      directionC * ((1 + Real.log (K i)) * M i + D i / K i * W i) := by
    filter_upwards [h] with i hi
    obtain ⟨hd, hm, hs, ha, hw⟩ := hi
    refine (biotSavart_curl_value hm hs (div_pos hd (zero_lt_one.trans_le (hk i)))
      (div_le_self hd.le (hk i)) (fun y _ => ha y) (fun y _ => hw y)).trans ?_
    rw [div_div_cancel₀ hd.ne']
  growth [hK.log (holds_of_all hk), hB, hM, bound]

end

end BiotSavart.NearlyInternal.Conv

end

end OAI.Analysis.PotentialTheory
