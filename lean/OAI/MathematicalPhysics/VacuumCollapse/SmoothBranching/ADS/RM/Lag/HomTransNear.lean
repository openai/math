module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.HomTransIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Osc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsBealsAPI
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Principal symbol for the short lag singularity

For (complex-linear) valid lag kernels we cut off to a short near-diagonal
part and show the symbolic estimates with explicit frozen principal symbol.
We use the representation of the lag integral in each patch and probe it
there with plane waves on the entire small interaction region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter MeasureTheory Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I J : Type} [Fintype I] [Fintype J]
  {L : Lag (Arr I) (Arr J)} {χ : ℝ → ℝ}

/-- Frozen leading symbol for complex-linear lag kernels. -/
def clead (L : Lag (Arr I) (Arr J)) : FSym I J :=
  fun p ζ => Matrix.of fun j i =>
    Osc.abel (fun v => L.near p.2 0 v (unit i) j) ζ

namespace Tiny

abbrev Slant := V 4 × ℝ × V 3

def destination (x : V 4) (l : ℝ) (u : V 3) : V 4 := x - l • vecT 8⁻¹ u

/-- Representation at outputs in a slightly enlarged probing cube. -/
structure Chart (L : Lag (Arr I) (Arr J)) (s : SPatch)
    (A : Slant → Hom I J) : Prop where
  smooth : ContDiff ℝ ∞ A
  compact : HasCompactSupport A
  linear (p) (a : ℂ) (b) : A p (a • b) = a • A p b
  reach {x l u} : ‖x‖ ≤ 1/7 → A (x,l,u) ≠ 0 → ‖destination x l u‖ ≤ 1/6
  edge {x} (hx : ‖x‖ ≤ 1/7) (u) :
    A (x,0,u) = |(s.cot (space x)).det| •
      L.near (s.pt (space x)) 0 ((s.cot (space x))ᵀ *ᵥ u)
  formula (P : Patch) (hs : P.sp = s) {f} (hf : Continuous f) {x} (hx : ‖x‖ ≤ 1/7) (j) :
    L.act f (P.pt x) j = ∫ l in Ioi (0 : ℝ), ∫ u, A (x,l,u) (f (P.pt (destination x l u))) j

section Construction
abbrev Raw := V 3 × ℝ × V 3
variable {s : SPatch} {B : Raw → Hom I J} {δ : ℝ}

private def upgrade (χ : ℝ → ℝ) (B : Raw → Hom I J) : Slant → Hom I J :=
  fun z => meshCap z.1 • χ z.2.1 • project (B (space z.1, z.2))

private theorem cd_space : ContDiff ℝ ∞ (space : V 4 → V 3) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ

private theorem cd_direction : ContDiff ℝ ∞ (vecT 8⁻¹ : V 3 → V 4) := by
  refine contDiff_pi.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ i => simpa only [vecT_succ] using contDiff_apply ℝ ℝ i

private theorem base {x : V 4} (hx : ‖x‖ ≤ 1/7) : ‖space x‖ ≤ 1/3 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i =>
    ((norm_le_pi_norm x i.succ).trans hx).trans (by norm_num)

private theorem target (P : Patch) (x l u) :
    P.pt (destination x l u) = ((P.pt x).1 - l, P.sp.pt (space x - l • u)) := by
  simp only [Patch.pt, destination, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, vecT_zero]
  congr 1
  ring

private theorem readout {X : Type} [MeasurableSpace X] {μ : Measure X}
    {g : X → Arr J} (hg : Integrable g μ) (j : J) :
    (∫ v, g v ∂μ) j = ∫ v, g v j ∂μ :=
  (ContinuousLinearMap.proj j : Arr J →L[ℝ] ℂ).integral_comp_comm hg |>.symm

private theorem projected_formula [LocalGeoAPI] (hc : L.CX)
    (hb : NearChart L s.pt {x | ‖x‖ ≤ 1/3} δ B)
    {y} (hy : ‖y‖ ≤ 1/3) {l} (hl : 0 < l) (hd : l ≤ δ)
    {f : S3 → Arr I} (hf : Continuous f) (j : J) :
    (∫ v, L.near (s.pt y) l v (f (sample (s.pt y) l v))) j =
      ∫ u, project (B (y,l,u)) (f (s.pt (y - l • u))) j := by
  let g (u) := f (s.pt (y - l • u))
  have hg : Continuous g := hf.comp (s.cd_pt.continuous.comp
    (continuous_const.sub (continuous_id.const_smul l)))
  let T (u) := B (y,l,u)
  have ht : Continuous T :=
    hb.smooth.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have cp : HasCompactSupport T := .of_support_subset_isCompact
    (hb.compact.image continuous_snd.snd) fun u hn =>
      ⟨(y,l,u), subset_tsupport B hn, rfl⟩
  have hi {k : V 3 → Arr I} (hk : Continuous k) :
      Integrable (fun u => T u (k u)) :=
    (Tame.of_continuous (ht.clm_apply hk)).integrable_supp cp fun u hn =>
      subset_tsupport T fun he => hn (by rw [show T u = 0 from he]; rfl)
  have hj : Integrable (fun u => project (T u) (g u)) :=
    (Tame.of_continuous ((project.continuous.comp ht).clm_apply hg)).integrable_supp cp fun u hn =>
      subset_tsupport T fun he => hn (by simp [he])
  have hf' := hb.formula hy hl hd f
  rw [hf', ← readout hj j, integral_project T g (hi hg) (hi (hg.const_smul Complex.I))]
  rw [← hf', ← hb.formula hy hl hd (fun r => Complex.I • f r), ← integral_smul]
  exact integral_congr_ae (.of_forall fun v => hc _ _ (.inl v) _ _)

variable [LocalGeoAPI]

private theorem upgrade_formula (h : L.Valid) (hc : L.CX) (P : Patch)
    (hb : NearChart L P.sp.pt {x | ‖x‖ ≤ 1/3} δ B)
    (hχ : ContDiff ℝ ∞ χ) (hδ : ∀ l, χ l ≠ 0 → l ≤ δ)
    {f} (hf : Continuous f) {x} (hx : ‖x‖ ≤ 1/7) (j) :
    (L.short χ).act f (P.pt x) j = ∫ l in Ioi (0 : ℝ), ∫ u,
      upgrade χ B (x,l,u) (f (P.pt (destination x l u))) j := by
  have hs := h.short_ok hχ
  have hfar : (L.short χ).farAct f (P.pt x) = 0 := by simp [farAct, short]
  rw [act, hfar, add_zero, nearAct]
  refine (readout ((hs.integrable₂_near (Tame.of_continuous hf) (P.pt x)).restrict) j).trans ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  dsimp only [nearFn, upgrade]
  simp_rw [short_near, meshCap_eq_one (hx.trans (by norm_num)),
    one_smul, smul_apply, target]
  rw [integral_smul]
  simp only [Pi.smul_apply]
  rw [integral_smul]
  by_cases h0 : χ l = 0
  · simp [h0]
  · congr 1
    exact projected_formula hc hb (base hx) hl (hδ l h0)
      (f := fun r => f ((P.pt x).1 - l, r)) (hf.comp (continuous_const.prodMk continuous_id)) j

private theorem of_geometry [LagChartAPI] (h : L.Valid) (hc : L.CX) (s : SPatch) :
    ∃ d : ℝ, 0 < d ∧ ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ →
      (∀ l, χ l ≠ 0 → |l| ≤ d) → ∃ A, Chart (L.short χ) s A := by
  obtain ⟨δ, hδ, B, hb, he⟩ := h.geometry.atlas s
  obtain ⟨C, hC⟩ := hb.compact.exists_bound_of_continuousOn
    (cd_direction.continuous.comp continuous_snd.snd).continuousOn
  let R := |C| + 1
  have hr : 0 < R := by unfold R; positivity
  have hcr := (le_abs_self C).trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  refine ⟨min δ ((1/50)/R), by positivity, fun χ hχ hd => ?_⟩
  have hd' l hn := (le_abs_self l).trans ((hd l hn).trans (min_le_left ..))
  have hs (z : Slant) (hz : upgrade χ B z ≠ 0) :
      (space z.1,z.2) ∈ tsupport B :=
    subset_tsupport B (fun he => hz (by simp [upgrade, he]))
  refine ⟨upgrade χ B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_meshCap.comp contDiff_fst).smul
      ((hχ.comp contDiff_snd.fst).smul ((project (R := I) (S := J)).contDiff.comp
        (hb.smooth.comp ((cd_space.comp contDiff_fst).prodMk contDiff_snd))))
  · apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall 0 (1/4)).prod (hb.compact.image continuous_snd))
    intro z hz
    refine ⟨?_, ⟨_, hs z hz, rfl⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hle
    exact hz (by rw [upgrade, meshCap_eq_zero hle.le, zero_smul])
  · intro z a b
    simp only [upgrade, smul_apply, project_csmul]
    rw [smul_comm (χ _) a, smul_comm (meshCap _) a]
  · intro x l u hx hu
    have hl : |l| ≤ (1/50)/R :=
      (hd _ (fun he => hu (by simp [upgrade, he]))).trans (min_le_right ..)
    apply (norm_sub_le ..).trans
    rw [norm_smul, Real.norm_eq_abs]
    have hv : ‖vecT 8⁻¹ u‖ ≤ C := hC (space x,l,u) (hs (x,l,u) hu)
    exact (add_le_add hx ((mul_le_mul_of_nonneg_left (hv.trans hcr)
      (abs_nonneg _)).trans ((le_div_iff₀ hr).mp hl))).trans (by norm_num)
  · intro x hx u
    dsimp only [upgrade]
    rw [meshCap_eq_one (hx.trans (by norm_num)), one_smul, he _ _ (base hx), map_smul,
      short_near, smul_comm, project_eq]
    exact hc _ _ (.inl _)
  · rintro P rfl
    exact fun {_} hf {_} hx => upgrade_formula h hc P hb hχ hd' hf hx

end Construction

theorem cutoff {d : ℝ} (hd : 0 < d) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ =ᶠ[𝓝 0] 1 ∧ ∀ l, χ l ≠ 0 → |l| ≤ d := by
  let f (l : ℝ) := 2 - 2 * l ^ 2 / d ^ 2
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.sub ((contDiff_const.mul (contDiff_id.pow 2)).div_const _)
  have h0 : 1 < f 0 := by norm_num [f]
  refine ⟨_, Real.smoothTransition.contDiff.comp hf, ?_, ?_⟩
  · filter_upwards [hf.continuous.continuousAt.eventually (lt_mem_nhds h0)] with l hl
    exact Real.smoothTransition.one_of_one_le hl.le
  · intro l hn
    by_contra! h
    apply hn
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
      ((le_div_iff₀ (sq_pos_of_pos hd)).mpr ?_))
    gcongr ?_ * ?_
    simpa using pow_le_pow_left₀ hd.le h.le 2

theorem exists_short [LagChartAPI] [LocalGeoAPI] (h : L.Valid) (hc : L.CX) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ =ᶠ[𝓝 0] 1 ∧ ∀ s, ∃ A, Chart (L.short χ) s A := by
  choose d hd hg using of_geometry h hc
  obtain ⟨χ, hχ, h0, hm⟩ := cutoff (lt_min (hd ⟨true⟩) (hd ⟨false⟩))
  refine ⟨χ, hχ, h0, fun s => hg s χ hχ fun l hn => (hm l hn).trans ?_⟩
  rcases s with ⟨_|_⟩
  · exact min_le_right ..
  · exact min_le_left ..

variable {s : SPatch} {A : Slant → Hom I J}

section Locality
variable [LocalGeoAPI]

private theorem cube : InCube (meshCap (n := 4)) :=
  fun _ hx => meshCap_eq_zero ((by norm_num : (1:ℝ)/4 ≤ 25/64).trans hx.le)

variable [Period] [BaseAPI]

private theorem vanishes (P : Patch) (h : L.Valid) (ha : Chart L P.sp A)
    {f} (hf : Continuous f) (hp : Per f)
    (hv : ∀ y, ‖y‖ ≤ 1/6 → f (P.pt y) = 0)
    (q : ESU) (hq : P.weight mesh q ≠ 0) : L.act f q = 0 := by
  have hvalid : P.valid q := by
    by_contra hn
    exact hq (by simp [Patch.weight, hn])
  have hx : ‖P.focus q‖ ≤ 1/7 := by
    by_contra! hn
    exact hq (by rw [Patch.weight, ite_eq_left hvalid,
      mesh_eq_zero ((by norm_num : (1:ℝ)/8 ≤ 1/7).trans hn.le)])
  have he := cdist_zero_iff.mp (P.pt_focus hvalid)
  have hg := h.per_act (.of_continuous hf) hp
  rw [← hg.wrap q, ← he, hg.wrap]
  have hz (l u) : A (P.focus q,l,u) (f (P.pt (destination (P.focus q) l u))) = 0 := by
    by_cases hu : A (P.focus q,l,u) = 0
    · rw [hu]; rfl
    · rw [hv _ (ha.reach hx hu), map_zero]
  funext j
  rw [ha.formula P rfl hf hx]
  simp [hz]

theorem locality (P : Patch) (h : L.Valid) (hc : L.CX) (ha : Chart L P.sp A) :
    scalarOp (fun q => (P.weight mesh q : ℂ)) ⊚ L.spec 0 ⊚
      scalarOp (fun q => 1 - (P.weight meshCap q : ℂ)) = 0 := by
  apply MatOp.ext_col
  intro i
  let f q := (1 - (P.weight meshCap q : ℂ)) • cWave i q
  have hf : Continuous f :=
    (continuous_const.sub
      (Complex.continuous_ofReal.comp (P.cm_weight cube le_rfl contDiff_meshCap).continuous)).smul
      (cm_cWave i).continuous
  have hp : Per f := fun q => by simp only [f, P.per_weight meshCap q, (CRep.wave i).per q]
  have hv y (hy : ‖y‖ ≤ 1/6) : f (P.pt y) = 0 := by
    unfold f
    rw [Patch.weight, ite_eq_left (P.valid_pt y), P.focus_pt (hy.trans (by norm_num)),
      meshCap_eq_one hy, Complex.ofReal_one, sub_self, zero_smul]
  have hz : (fun q => (P.weight mesh q : ℂ) • L.act f q) = 0 := by
    funext q
    by_cases he : P.weight mesh q = 0
    · simp [he]
    · simp [vanishes P h ha hf hp hv q he]
  have ht := Tame.of_continuous hf
  have hs : InCube mesh := fun _ hx =>
    mesh_eq_zero ((by norm_num : (1:ℝ)/8 ≤ 25/64).trans hx.le)
  have hw : Continuous (fun q => (P.weight mesh q : ℂ)) :=
    Complex.continuous_ofReal.comp (P.cm_weight hs le_rfl contDiff_mesh).continuous
  rw [MatOp.mul_col, MatOp.mul_col, scalarOp_col, h.spec_coeff hc 0 ht hp,
    play_zero, scalarOp_coeff (memLp_cylVol hw)
      (carried_cyl.memLp (h.tame_act ht)), hz, map_zero]
  rfl

end Locality

section Probe

private def half : V 4 → ℝ := Patch.half ⟨⟨true⟩,0⟩

private def b (A : Slant → Hom I J) (j : J) (i : I) (z : Slant) : ℂ :=
  (half z.1 / half (destination z.1 z.2.1 z.2.2)) • A z (unit i) j

private theorem compact_b (ha : Chart L s A) (j i) :
    HasCompactSupport (b A j i) :=
  .of_support_subset_isCompact ha.compact fun z hn =>
    subset_tsupport A fun he => hn (by simp [b, he])

private theorem phase (ξ x : V 4) (l : ℝ) (u : V 3) :
    conj (plusExp ξ x) * plusExp ξ (destination x l u) =
      Complex.exp (-Complex.I * (l * (ξ ⬝ᵥ vecT 8⁻¹ u) : ℝ)) := by
  unfold plusExp destination
  rw [← Complex.exp_conj, ← Complex.exp_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_sub]
  congr 1
  ring

private theorem cd_plane (ξ : V 4) (i : I) :
    ContDiff ℝ ∞ (fun x => plusExp ξ x • unit i) := by
  have h : ContDiff ℝ ∞ (fun x => ξ ⬝ᵥ x) :=
    ContDiff.sum fun k _ => contDiff_const.mul (contDiff_apply ℝ ℝ k)
  have he : ContDiff ℝ ∞ (plusExp ξ) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp
  exact he.smul contDiff_const

variable [LocalGeoAPI]

private theorem cd_b (ha : Chart L s A) (j i) : ContDiff ℝ ∞ (b A j i) := by
  have hh : ContDiff ℝ ∞ half := Patch.contDiff_half _
  have hn (y) : half y ≠ 0 := (Patch.half_pos _ _).ne'
  have hd : ContDiff ℝ ∞ (fun z : Slant => destination z.1 z.2.1 z.2.2) :=
    contDiff_fst.sub (contDiff_snd.fst.smul (cd_direction.comp contDiff_snd.snd))
  exact ((hh.comp contDiff_fst).div (hh.comp hd) (fun _ => hn _)).smul
    ((contDiff_pi.mp (ha.smooth.clm_apply contDiff_const)) j)

private theorem exact_probe [Period] [BaseAPI] (P : Patch)
    (h : L.Valid) (hc : L.CX) (ha : Chart L P.sp A)
    {x : V 4} (hx : ‖x‖ ≤ 1/7) (ξ : V 4) (j i) :
    P.probe meshCap (L.spec 0) (x, ξ) j i =
      Osc.chartSymbol (b A j i) (x, ξ) := by
  let f := P.pushFn meshCap (fun y => plusExp ξ y • unit i)
  have hf : Cm ESU ∞ f :=
    P.cm_pushFn cube le_rfl contDiff_meshCap fun _ _ => (cd_plane ξ i).contDiffAt
  have hp : Per f := P.per_pushFn _ _
  have ht := Tame.of_continuous hf.continuous
  have hf' {y} (hy : ‖y‖ ≤ 1/6) :
      f (P.pt y) = (half y)⁻¹ • plusExp ξ y • unit i := by
    unfold f Patch.pushFn
    rw [ite_eq_left (P.valid_pt _)]
    dsimp only
    rw [P.focus_pt (hy.trans (by norm_num)), meshCap_eq_one hy, one_div]
    rfl
  rw [Patch.probe, Matrix.of_apply]
  change conj (plusExp ξ x) * (half x : ℂ) *
    toFn (L.spec 0 (coeff f)) (P.pt x) j = _
  rw [h.spec_coeff hc _ ht hp, play_zero,
    toFn_coeff (h.per_act ht hp) (h.cm_act hf).continuous,
    ha.formula P rfl hf.continuous hx, ← integral_const_mul]
  unfold Osc.chartSymbol
  refine integral_congr_ae (.of_forall fun l => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only [b]
  by_cases he : A (x,l,u) = 0
  · simp [he]
  rw [hf' (ha.reach hx he), map_smul, ha.linear, ← phase,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul, Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul]
  ring

private theorem rotate (P : Patch) (x ξ : V 4) (u : V 3) :
    (P.freq x *ᵥ ξ) ⬝ᵥ vecT 1 ((P.sp.cot (space x))ᵀ *ᵥ u) =
      Osc.adjust ξ ⬝ᵥ vecT 1 u := by
  have he : (P.cot x)ᵀ *ᵥ vecT 8⁻¹ u = vecT 1 ((P.sp.cot (space x))ᵀ *ᵥ u) := by
    ext i
    cases i using Fin.cases <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        Patch.cot, Patch.block, vecT_zero, vecT_succ]
  rw [← he, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    P.cot_freq, Matrix.one_mulVec]
  simp [dotProduct, Fin.sum_univ_succ, Osc.adjust, vecT_zero, vecT_succ, space, mul_comm]

private theorem reparam (s : SPatch) (y : V 3) (g : V 3 → ℂ) :
    (∫ v, g v) = ∫ u, |(s.cot y).det| • g ((s.cot y)ᵀ *ᵥ u) := by
  let T := (Matrix.toLin' (s.cot y)ᵀ).toContinuousLinearMap
  have hi : Function.LeftInverse ((s.freq y)ᵀ *ᵥ ·) T := by
    intro u
    change _ *ᵥ (s.cot y)ᵀ *ᵥ u = u
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, s.cot_freq,
      Matrix.transpose_one, Matrix.one_mulVec]
  have ho : Function.Surjective T :=
    LinearMap.surjective_of_injective (f := T.toLinearMap) hi.injective
  have hd : T.det = (s.cot y).det :=
    (LinearMap.det_toLin' _).trans (Matrix.det_transpose _)
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun _ _ => T.hasFDerivAt.hasFDerivWithinAt) hi.injective.injOn g
  simpa only [image_univ, ho.range_eq, setIntegral_univ, hd] using! h

private theorem edge_probe (P : Patch) (ha : Chart L P.sp A)
    {x : V 4} (hx : ‖x‖ ≤ 1/7) (ξ : V 4) (j i) :
    P.inChart L.clead (x, ξ) j i = Osc.frozen (b A j i) (x, ξ) := by
  rw [Patch.inChart, clead, Matrix.of_apply, Osc.frozen, Osc.abel, Osc.abel]
  refine congrArg (limUnder _) (funext fun δ => ?_)
  rw [Osc.resolvent, reparam P.sp (space x), Osc.resolvent]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only [b, destination]
  have hn : half x ≠ 0 := (P.half_pos x).ne'
  rw [rotate, zero_smul, sub_zero, div_self hn, one_smul, ha.edge hx, smul_apply, Pi.smul_apply,
    smul_div_assoc]
  rfl

end Probe

/-! ## Symbol estimates -/

private theorem entries {m : ℝ} {x ξ : Hy (V 4)} {f : Hy (PS 4 → Matrix J I ℂ)}
    (h : ∀ j i, SymbolAt .base 1 m (fun z => f z j i) x ξ) :
    SymbolAt .base 1 m f x ξ := by
  unfold SymbolAt at *
  exact AllJetAt.pi (W := fun _ : J => I → ℂ) (fun j => AllJetAt.pi fun i => h j i)

private theorem fixed (P : Hy Patch) : ∃ s, Ev (P.sp = s) := by
  have ht : Ev (P.sp = ⟨true⟩ ∨ P.sp = ⟨false⟩) := by
    apply Ev.of_forall
    intro i
    rcases P.sp with ⟨_|_⟩ <;> simp
  exact (ev_or.mp ht).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)

private theorem bounded {x : Hy (V 4)} {r : ℝ} (hx : Ev (‖x‖ ≤ r)) : ‖x‖ ≲ 1 :=
  Bound.trans (.of_le (.of_forall (norm_nonneg _)) hx) (.const _)

private theorem transfer {m : ℝ} {x ξ : Hy (V 4)}
    {f g : Hy (PS 4 → ℂ)}
    (hf : SymbolAt .base 1 m f x ξ) (he : Ev (∀ y η, ‖y‖ ≤ 1/7 → g (y,η) = f (y,η)))
    (hx : Ev (‖x‖ ≤ 1/8)) :
    SymbolAt .base 1 m g x ξ := by
  unfold SymbolAt at *
  apply hf.congr
  filter_upwards [he, hx] with i hi hx'
  have hm : Continuous (fun z : PS 4 => ‖x + z.1‖) :=
    (continuous_const.add continuous_fst).norm
  have h0 : ‖x + (0 : PS 4).1‖ < 1/7 := by
    simpa using hx'.trans_lt (by norm_num : (1:ℝ)/8 < 1/7)
  filter_upwards [hm.continuousAt.eventually (ge_mem_nhds h0)] with z hz
  exact hi _ _ hz

variable [LocalGeoAPI]

private theorem high {P : Hy Patch} {x ξ : Hy (V 4)}
    (hx : Ev (‖x‖ ≤ 1/8)) (hξ : Ev (1 < ‖P.freq x *ᵥ ξ‖)) :
    1 ≲ ‖ξ‖ := by
  obtain ⟨s, hs⟩ := fixed P
  let U : Mat 4 4 →ₗ[ℝ] (V 4 →L[ℝ] V 4) :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap
  let Q : Patch := ⟨s, 0⟩
  have hc : Continuous (fun y => U (Q.freq y)) :=
    U.continuous_of_finiteDimensional.comp Q.contDiff_freq.continuous
  obtain ⟨C, hb⟩ := (isCompact_closedBall 0 (1/8)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  filter_upwards [hs, hx, hξ] with k he hu hv
  have he' : P.freq x = Q.freq x := by rw [Patch.freq, he]; rfl
  rw [he'] at hv
  rw [abs_one, abs_norm]
  exact hv.le.trans (((U (Q.freq x)).le_opNorm ξ).trans
    (mul_le_mul_of_nonneg_right ((hb _ (by simpa using hu)).trans (le_max_right ..)) (norm_nonneg _)))

variable [Osc.API]

private theorem entry_symbolAt (h : L.Valid) (s : SPatch) (j i) (x p : Hy (V 4))
    (hx : ‖x‖ ≲ 1) (hp : 1 ≲ ‖p‖) :
    SymbolAt .base 1 (-1)
      (fun z => L.clead (0, s.pt (space z.1)) z.2 j i) x p := by
  let B (w : V 4 × V 3) := L.near (s.pt (space w.1)) 0 w.2 (unit i) j
  have hf : ContDiff ℝ ∞ B := by
    refine contDiff_iff_contDiffAt.mpr fun w => ?_
    have hs : ∀ y, Plot s.pt y :=
      fun y => cdAt_flat_iff.mp (sph.cdAt_iff_incl.mp (s.cd_pt y))
    have hq : Plot (fun w => s.pt (space w.1)) w :=
      (hs _).comp (cd_space.comp contDiff_fst).contDiffAt
    exact contDiffAt_pi.mp ((h.near_plot hq (contDiffAt_const (c := 0)) contDiffAt_snd).clm_apply
      (contDiffAt_const (c := unit i))) j
  have hs y : Function.support (fun v => B (y,v)) ⊆ {v | slow v} :=
    fun v hn => (h.near_supp (q := s.pt (space y)) (l := 0)
      (fun he => hn (by simp [B, he]))).2
  refine Osc.symbolAt_of_homogeneous _ _ (fun z hz => ?_) (fun y ξ r hξ hr => ?_) x p hx hp
  · exact Osc.contDiffAt_abel isOpen_univ hf.contDiffOn isCompact_slow
      (fun y _ => hs y) (mem_univ z.1) hz
  · rw [Real.rpow_neg_one]
    exact Osc.abel_smul (hf.comp (contDiff_const.prodMk contDiff_id))
      (.of_support_subset_isCompact isCompact_slow (hs y)) hξ hr

variable [HPeriod]

private theorem symbol (h : L.Valid) : Symbol .base 1 (-1) L.clead where
  per := .of_forall (fun _ _ _ => rfl)
  jet P x p hx hp := entries fun j i => by
    obtain ⟨s, hs⟩ := fixed P
    have he := entry_symbolAt h s j i x p (bounded hx)
      (.of_le (.of_forall zero_le_one) (hp.mono fun he => he.le))
    unfold SymbolAt at *
    refine he.congr (hs.mono fun hi => Eventually.of_forall fun z => ?_)
    rw [← hi]
    rfl

variable [BealsAPI] [BaseAPI]

private theorem smooth (h : L.Valid) (hc : L.CX) (ht : ∀ s, ∃ A, Chart L s A) :
    Smooth .base 1 (-1) (L.spec 0) := by
  apply Smooth.of_local
  · obtain ⟨_, hn, hb⟩ := h.exists_bound
    exact .of_forall ⟨_, h.mbd_spec hc 0 hn hb⟩
  · exact .of_forall (fun i => (ht (meshChart i).sp).elim fun _ ha => locality _ h hc ha)
  · intro P x ξ hx
    obtain ⟨s, hs⟩ := fixed P
    obtain ⟨A, ha⟩ := ht s
    refine entries fun j i => transfer
      (Osc.symbolAt_chartSymbol (cd_b ha j i) (compact_b ha j i) x ξ (bounded hx))
      (hs.mono fun hi y η hy => exact_probe P h hc (hi.symm ▸ ha) hy η j i) hx

theorem principal (h : L.Valid) (hc : L.CX) (ht : ∀ s, ∃ A, Chart L s A) :
    Principal .base 1 (-1) (L.spec 0) L.clead where
  smooth := smooth h hc ht
  symbol := symbol h
  test P x ξ hx hξ := by
    obtain ⟨s, hs⟩ := fixed P
    obtain ⟨A, ha⟩ := ht s
    rw [show (-1:ℝ) - 1 = -2 by norm_num]
    refine entries fun j i => transfer
      (Osc.symbolAt_sub_frozen (cd_b ha j i) (compact_b ha j i) x ξ
        (bounded hx) (high hx hξ))
      (hs.mono fun hi y η hy => ?_) hx
    have ht' : Chart L P.sp A := hi.symm ▸ ha
    exact congrArg₂ (· - ·)
      (exact_probe P h hc ht' hy η j i) (edge_probe P ht' hy η j i)

end Tiny

theorem Valid.principal_short [LagChartAPI] [Osc.API] [LocalGeoAPI] [BealsAPI] [BaseAPI]
    (h : L.Valid) (hc : L.CX) :
    ∃ χ, ContDiff ℝ ∞ χ ∧ χ =ᶠ[𝓝 0] 1 ∧
      ∀ [HPeriod], Principal .base 1 (-1) ((L.short χ).spec 0) L.clead := by
  obtain ⟨χ, hχ, h0, ht⟩ := Tiny.exists_short h hc
  have he : (L.short χ).clead = L.clead := by
    funext p ξ
    simp [clead, short_near, show χ 0 = 1 from h0.self_of_nhds]
  refine ⟨_, hχ, h0, fun [_] => ?_⟩
  rw [← he]
  exact Tiny.principal (h.short_ok hχ) (hc.short χ) ht

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag
