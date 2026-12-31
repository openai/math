module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.LocalAPI
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalVariationProvider
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.Rim

/-!
# Backward propagation of trap visibility
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Matrix ContDiff

attribute [local irreducible] SmoothBranching.CdWithinAt SmoothBranching.HasJacWithinAt SmoothBranching.UniqueJacWithinAt

section
open SmoothBranching

/-!
## Link coordinate and manifold gradients
-/

section

variable {M : Mfd 4} {g : Lor M} {e : OpenPartialHomeomorph M (V 4)}
  {x : M} {f : V 4 → ℝ}

lemma jac_comp_chart (he : IsChart M 2 e) (hx : x ∈ e.source) (hf : ContDiffAt ℝ 2 f (e x))
    (v : V 4) :
    (jac M line (f ∘ e) x *ᵥ v) 0 = fderiv ℝ f (e x) (jac M (flat 4) e x *ᵥ v) := by
  have h := (((cdAt_iff_contDiffAt (flat 4) line).mpr hf).hasJacAt (by decide)).comp x
    ((he.cdAt hx).hasJacAt (by decide))
  rw [h.jac, ← Matrix.mulVec_mulVec, jac_mulVec]
  rfl

lemma grad_chart (he : IsChart M 2 e) (hx : x ∈ e.source) (hf : ContDiffAt ℝ 2 f (e x)) :
    Coord.gradUp (M.inChart g.mat e) f (e x) =
      jac M (flat 4) e x *ᵥ grad g (f ∘ e) x := by
  let J := jac M (flat 4) e x
  have h : jac M line (f ∘ e) x 0 = Jᵀ *ᵥ row (fderiv ℝ f (e x)) := by
    funext i
    refine (dotProduct_single_one _ i).symm.trans (Eq.trans ?_ (dotProduct_single_one _ i))
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, row_dot]
    exact jac_comp_chart he hx hf _
  have he₁ := he.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  rw [grad_eq, grad, h, ← Mfd.pullback_inChart he₁ hx g.mat]
  exact (raise_pull _ (he₁.det_jac_ne hx) _).symm

variable {Ω : M → ℝ}

lemma cd_chart (he : IsChart M 2 e) (hx : x ∈ e.source) (h : CdAt M line 2 Ω x) :
    ContDiffAt ℝ 2 (Ω ∘ e.symm) (e x) :=
  (cdAt_iff_contDiffAt (flat 4) line).mp
    (CdAt.comp _ (by rw [e.left_inv hx]; exact h) (he.symm_cdAt (e.map_source hx)))

lemma grad_chart' (he : IsChart M 2 e) (hx : x ∈ e.source) (h : CdAt M line 2 Ω x) :
    Coord.gradUp (M.inChart g.mat e) (Ω ∘ e.symm) (e x) =
      jac M (flat 4) e x *ᵥ grad g Ω x := by
  have h' : (Ω ∘ e.symm) ∘ e =ᶠ[𝓝 x] Ω :=
    (e.eventually_left_inverse hx).mono fun _ => congrArg Ω
  rw [grad_chart he hx (cd_chart he hx h), grad, jac_congr (N := line) h']
  rfl

end

/-!
## The future of a trap satisfies the screen condition

By second variation along an arriving null geodesic. Applies away from the
trap itself; the screen lift can be prescribed because of positive length.
-/

section

open SmoothBranching.Lor SmoothBranching.Cau.Var

variable {M : Mfd 4} {g : Lor M} {U S : Set M}
variable [GeoAPI] [PathTheory]

lemma causal_grad {x : M} {u : M → ℝ} (hg : g.Regular 2 U)
    (hx : x ∈ g.future U S) (hu : CdAt M line 2 u x)
    (hm : ∀ᶠ y in 𝓝 x, y ∈ g.future U S → u x ≤ u y) :
    g.causal x (-grad g u x) := by
  obtain ⟨s, hs, hsx⟩ := hx
  refine (hg.good x hsx.right_mem).mono_iff.mp fun v hv => ?_
  let p : Tangent M := ⟨x, v⟩
  have h₀ : g.pos U p 0 = x := g.pos_zero ..
  have hl : g.Lives U p 0 := hg.lives_zero hsx.right_mem
  have hp := hl.hasVelAt_pos hg
  rw [flow_zero] at hp
  have h := hu.hasJacAt (by decide)
  rw [← h₀] at h hm
  have hd := hasVelAt_line_iff.mp (h.comp_hasVelAt _ hp)
  rw [← h₀]
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  have he := (hp.continuousAt.eventually hm).and ((hg.isOpen_life p).eventually_mem hl)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ⟨hb, ht⟩ ht₀
  rw [slope_def_field, sub_zero]
  refine div_nonneg (sub_nonneg.mpr (hb ⟨s, hs, hsx.trans ?_⟩)) (le_of_lt ht₀)
  simpa only [h₀] using hg.causal_pos (p := p) hv hl ht (le_of_lt ht₀)

variable {γ : ℝ → M} {I : Set ℝ} {u : M → ℝ}

lemma align (H : Segment g U γ I 1) (hs : γ 0 ∈ S)
    (hu : CdAt M line 2 u (γ 1)) (hn : grad g u (γ 1) ≠ 0)
    (hm : ∀ᶠ y in 𝓝 (γ 1), y ∈ g.future U S → u (γ 1) ≤ u y) :
    ∃ r : ℝ, 0 < r ∧ grad g u (γ 1) = -r • vel M γ 1 := by
  have inR : ∀ᶠ t in 𝓝 (1 : ℝ), γ t ∈ g.future U S := by
    filter_upwards [H.openI.eventually_mem H.end_mem, le_mem_nhds zero_lt_one] with t ht ht₀
    have h := H.interval.out H.z ht
    exact ⟨_, hs, Causal.of_vel ht₀ (fun _ hr => (H.cd _ (h hr)).of_le (by decide))
      (fun _ hr => H.mem _ (h hr)) (fun _ hr => H.causal _ (h hr))⟩
  have hv := (H.cd _ H.end_mem).hasVelAt (by decide)
  have min : IsLocalMin (u ∘ γ) 1 :=
    (inR.and (hv.continuousAt.eventually hm)).mono fun _ h => h.2 h.1
  have e := min.hasDerivAt_eq_zero
    (hasVelAt_line_iff.mp ((hu.hasJacAt (by decide)).comp_hasVelAt _ hv))
  have good := H.reg.good _ (H.mem _ H.end_mem)
  have ray : SameRay ℝ (-grad g u (γ 1)) (vel M γ 1) := by
    by_contra nh
    have h := good.bil_neg_of_not_sameRay
      (causal_grad (H.reg.of_le (by decide)) inR.self_of_nhds hu hm)
      (H.causal _ H.end_mem) nh
    rw [bil_neg_left, grad, good.bil_raise_left, neg_lt_zero] at h
    exact h.ne' e
  obtain ⟨r, hr, eq⟩ := ray.symm.exists_pos_left (H.ne _ H.end_mem) (neg_ne_zero.mpr hn)
  exact ⟨r, hr, by rw [neg_smul, eq, neg_neg]⟩

variable [ConnectAPI] [CurvatureAPI] [ParallelAPI] [VariationAPI]

lemma extract (H : Segment g U γ I 1) (hs : γ 0 ∈ S) (hS : g.TrapSet U S)
    {r : ℝ} {B : V 4 → ℝ} (bar : UpperTest g ⟨γ 1, vel M γ 1⟩ u r B)
    (hm : ∀ᶠ y in 𝓝 (γ 1), y ∈ g.future U S → u (γ 1) ≤ u y)
    (L : V 4 →ₗ[ℝ] ℝ) (hL : L (vel M γ 1) ≠ 0) :
    ∃ v : V 4, v ≠ 0 ∧ L v = 0 ∧ bil (g.mat (γ 1)) (vel M γ 1) v = 0 ∧ 0 ≤ B v := by
  let shift (v : V 4) := -L v / L (vel M γ 1)
  obtain ⟨_, t⟩ := hS.paths _ hs
  obtain ⟨screen, e, orth, he, h⟩ := H.index_bounds bar hm t.cd t.base t.mem t.orth
    (fun _ => one_smul ℝ _) (fun _ => zero_mul _) (contDiff_const (c := (1 : ℝ)))
    (fun _ => hasDerivAt_const ..) rfl shift
  simp only [sq, mul_zero, sub_zero, one_mul] at h
  have nonneg := (mul_nonneg bar.r_pos.le
    (t.trap _ (H.causal _ H.z) (H.ne _ H.z) (H.null _ H.z) screen)).trans h
  obtain ⟨i, hi⟩ : ∃ i, 0 ≤ B (e i + shift (e i) • vel M γ 1) := by
    by_contra! n
    rw [Fin.sum_univ_two] at nonneg
    exact (add_neg (n _) (n _)).not_ge nonneg
  refine ⟨_, ?_, ?_, ?_, hi⟩
  · intro z
    have q := congrArg (fun v => bil (g.mat (γ 1)) v (e i)) z
    rw [bil_add_left, bil_smul_left, he, mul_zero, add_zero, orth, ite_eq_left rfl, bil_zero_left] at q
    exact one_ne_zero q
  · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hL, add_neg_cancel]
  · rw [bil_add_right, bil_smul_right, H.null _ H.end_mem, he, mul_zero, add_zero]

variable {e : OpenPartialHomeomorph M (V 4)}

lemma extract_chart (H : Segment g U γ I 1) (hs : γ 0 ∈ S) (hS : g.TrapSet U S)
    (he : IsChart M 2 e) (hx : γ 1 ∈ e.source)
    {f : V 4 → ℝ} (hf : ContDiffAt ℝ 2 f (e (γ 1)))
    (hm : ∀ᶠ y in 𝓝 (γ 1), y ∈ g.future U S → f (e (γ 1)) ≤ f (e y))
    (d : V 4 →L[ℝ] ℝ) (hd : d (Coord.gradUp (M.inChart g.mat e) f (e (γ 1))) ≠ 0) :
    ∃ v : V 4, ‖v‖ = 1 ∧ d v = 0 ∧ fderiv ℝ f (e (γ 1)) v = 0 ∧
      0 ≤ bil (Coord.hessian (M.inChart g.mat e) f (e (γ 1))) v v := by
  let J := jac M (flat 4) e (γ 1)
  let L := d.toLinearMap.comp (Matrix.mulVecLin J)
  let B v := bil (Coord.hessian (M.inChart g.mat e) f (e (γ 1))) (J *ᵥ v) (J *ᵥ v)
  rw [grad_chart he hx hf] at hd
  change L (grad g (f ∘ e) (γ 1)) ≠ 0 at hd
  have hu := ((cdAt_iff_contDiffAt (flat 4) line).mpr hf).comp _ (he.cdAt hx)
  obtain ⟨r, hr, eq⟩ := align H hs hu (fun h => hd (by rw [h, map_zero])) hm
  have hu' (v) : (jac M line (f ∘ e) (γ 1) *ᵥ v) 0 =
      -r * bil (g.mat (γ 1)) (vel M γ 1) v := by
    rw [← bil_smul_left, ← eq, grad, (H.reg.good _ (H.mem _ H.end_mem)).bil_raise_left]
    rfl
  have bar : UpperTest g ⟨γ 1, vel M γ 1⟩ (f ∘ e) r B := by
    refine ⟨hu, hr, hu', ?_⟩
    rintro c hc (hc₀ : c 0 = γ 1) - -
    have met := (H.reg.of_le (by decide : (1 : ℕ∞ω) ≤ 8)).isMetricAt (H.mem _ H.end_mem)
    have h := (along_chart hc (hc₀.symm ▸ met) he (hc₀.symm ▸ hx)
      (f := f) (g := g.mat) (hc₀.symm ▸ hf)).deriv
    rw [hc₀, ← jac_comp_chart he hx hf, hu', neg_mul, ← sub_eq_add_neg] at h
    exact h.le
  obtain ⟨v, hv, dv, ev, bv⟩ :=
    extract H hs hS bar hm L (fun h => hd (by rw [eq, map_smul, h, smul_zero]))
  have inj : Function.Injective J.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (he.of_le (by decide)).det_jac_ne hx
  have hn := norm_pos_iff.mpr ((inj.ne hv).trans_eq (Matrix.mulVec_zero _))
  refine ⟨‖J *ᵥ v‖⁻¹ • J *ᵥ v, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  · rw [map_smul, show d (J *ᵥ v) = 0 from dv, smul_zero]
  · rw [map_smul, ← jac_comp_chart he hx hf, hu', ev, mul_zero, smul_zero]
  · rw [bil_smul_left, bil_smul_right, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) bv

theorem screen_chart [NormalAPI] {x : M} (hg : g.RicciFlat 8 U) (hS : g.TrapSet U S)
    (he : IsChart M 2 e) (hx : x ∈ e.source)
    (hF : x ∈ g.future U S) (hns : x ∉ S)
    {R : Set (V 4)} (hR : ∀ᶠ y in 𝓝 x, y ∈ g.future U S → e y ∈ R) :
    Screen (M.inChart g.mat e) R (e x) := by
  obtain ⟨s, hs, h⟩ := hF
  intro f hf hm d hd
  have hm' : ∀ᶠ y in 𝓝 x, y ∈ g.future U S → f (e x) ≤ f (e y) := by
    filter_upwards [(e.continuousAt hx).eventually hm, hR] with y hy hy' hyF
    exact hy (hy' hyF)
  have hnc : ¬g.Chron U s x := by
    intro hc
    have hard : ∀ᶠ y in 𝓝 x, f (e x) ≤ f (e y) := by
      filter_upwards [hm', hc.eventually_right hg.toGoodOn hg.isOpen] with y hy hy'
      exact hy ⟨s, hs, hy'.causal hg.toGoodOn⟩
    have min : IsLocalMin f (e x) := by
      rw [IsLocalMin, IsMinFilter, ← e.map_nhds_eq hx]
      exact hard
    rw [grad_eq, min.fderiv_eq_zero, map_zero, Matrix.mulVec_zero, map_zero] at hd
    exact hd rfl
  obtain ⟨v, hn, hc, hz, hl, hv⟩ :=
    (hg.toRegular.of_le (by decide)).exists_null h hnc (fun e => hns (e ▸ hs))
  obtain ⟨H, -⟩ := segment hg.toRegular (p := ⟨s, v⟩) (Λ := 0)
    (fun y hy => by rw [hg.ricci y hy, zero_smul]) h.left_mem hc hn hz zero_le_one hl
  rw [← hv] at hx hf hm' hd ⊢
  exact extract_chart H (by rw [pos_zero]; exact hs) hS he hx hf hm' d hd

end

/-!
## Sending signals to a regular null face

The accumulation set of a trapped set's future on the null face
propagates to earlier points. In a face chart we apply the viability
lemma `earlier` and the viscosity condition `Rim.boundary`, supplied
by `screen_chart`.
-/

section

variable {M : Mfd 4} {g h : Lor M} {U S : Set M} {Ω : M → ℝ} {x : M}
    {e : OpenPartialHomeomorph M (V 4)}

def closedImage (e : OpenPartialHomeomorph M (V 4)) (A : Set M) :=
  closure (e.symm ⁻¹' A)

lemma closedImage_iff (hx : x ∈ e.source) (A : Set M) :
    e x ∈ closedImage e A ↔ x ∈ closure A := by
  have hy : e x ∈ e.symm.source := e.map_source hx
  have h := Set.ext_iff.mp (e.symm.preimage_closure A) (e x)
  simp only [mem_inter_iff, hy, mem_preimage, e.left_inv hx, true_and] at h
  exact h.symm

variable {a b : ℝ}

lemma earlier_rim [ConformalAPI] {G H : V 4 → Mat 4 4} {σ : V 4 → ℝ}
    {R : Set (V 4)} {c : ℝ → V 4} (hab : a < b)
    (hc : ∀ t ∈ Icc a b, ∃ r : ℝ, 0 ≤ r ∧ HasDerivWithinAt c
      (r • Coord.gradUp H σ (c t)) (Icc a b) t)
    (hr : ∀ᶠ y in 𝓝 (c b), Rim G H σ R y)
    (hR : IsClosed R) (hb : c b ∈ R) (hz : σ (c b) = 0) :
    ∃ t ∈ Ico a b, c t ∈ R := by
  obtain ⟨U, hU, hUb, hUs⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hr)
  have hσ : ContinuousOn σ U := fun _ hy =>
    (interior_subset (hUs hy)).cd.continuousAt.continuousWithinAt
  let K := (U ∩ σ ⁻¹' {0}) ∩ R
  have hK : IsCompact K := (hU.of_isClosed_subset
    (hσ.preimage_isClosed_of_isClosed hU.isClosed isClosed_singleton) inter_subset_left).inter_right hR
  have hd := hr.self_of_nhds
  refine Exists.imp (fun t (h : t ∈ Ico a b ∧ c t ∈ K) => ⟨h.1, h.2.2⟩)
    (earlier hab hc hK ⟨⟨interior_subset hUb, hz⟩, hb⟩ hd.cd_grad (hd.null hz).2 ?_)
  · filter_upwards [hr.eventually_nhds, isOpen_interior.eventually_mem hUb]
      with y hy yU yK f hf hm
    refine Rim.boundary hy hR yK.2 yK.1.2 hf ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp yU] with z zU zR hz
    exact hm ⟨⟨zU, hz⟩, zR⟩

variable [Lor.GeoAPI] [Lor.PathTheory] [ConnectAPI] [CurvatureAPI] [ParallelAPI]
  [VariationAPI] [Lor.NormalAPI]

lemma rim (hg : g.RicciFlat 8 U) (hS : g.TrapSet U S)
    (H : FaceAt g h U S Ω x) (he : IsChart M 2 e) (hx : x ∈ e.source) :
    ∀ᶠ y in 𝓝 (e x), Rim (M.inChart g.mat e) (M.inChart h.mat e)
      (Ω ∘ e.symm) (closedImage e (g.future U S)) y := by
  obtain ⟨W, xW, hh⟩ := H.reg
  have xnot : x ∉ S := fun hs =>
    (H.side.self_of_nhds.mp (hS.subset hs)).ne' H.zero
  have he₁ := he.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  rw [← e.map_nhds_eq hx, eventually_map]
  filter_upwards [e.open_source.eventually_mem hx, H.side.eventually_nhds, H.conformal, H.closed,
    H.null, H.cd.eventually hh.reg₂ reg_line (by decide), hh.isOpen.eventually_mem xW,
    hS.compact.isClosed.isOpen_compl.eventually_mem xnot] with y hy side conf reach null cd yW ynot
  have yU : 0 < (Ω ∘ e.symm) (e y) → y ∈ U := by
    rw [Function.comp_apply, e.left_inv hy]
    exact side.self_of_nhds.mpr
  refine
    { cd := cd_chart he hy cd
      metric := (hh.isMetricAt yW).inChart he hy
      lorentz := (Lor.inChart_good he₁ hy (hh.good y yW)).toLorentz
      conformal := fun hp => ?_
      null := ?_
      approx := fun hyR => ?_
      screen := fun hyR hp => ?_ }
  · refine ⟨((hg.toRegular.of_le (by decide)).isMetricAt (yU hp)).inChart he hy, ?_⟩
    simp only [Mfd.inChart, Mfd.pullback, Function.comp_apply, e.left_inv hy, conf (yU hp),
      smul_pull]
  · have inj : Function.Injective (jac M (flat 4) e y).mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact he₁.det_jac_ne hy
    rw [Function.comp_apply, e.left_inv hy, grad_chart' he hy cd, Mfd.bil_inChart he₁ hy]
    intro z
    exact ⟨(null z).1, (inj.ne (null z).2).trans_eq (Matrix.mulVec_zero _)⟩
  · have hy' := mem_closure_iff_frequently.mp ((closedImage_iff hy _).mp hyR)
    rw [mem_closure_iff_frequently, ← e.map_nhds_eq hy, frequently_map]
    refine (hy'.and_eventually (side.and (e.open_source.eventually_mem hy))).mono ?_
    rintro z ⟨hz, zz, zm⟩
    refine ⟨(closedImage_iff zm _).mpr (subset_closure hz), ?_⟩
    rw [Function.comp_apply, e.left_inv zm]
    obtain ⟨_, _, hz⟩ := hz
    exact zz.mp hz.right_mem
  · refine screen_chart hg hS he hy (reach (yU hp) ((closedImage_iff hy _).mp hyR)) ynot ?_
    exact (e.open_source.eventually_mem hy).mono fun _ hz zF =>
      (closedImage_iff hz _).mpr (subset_closure zF)

lemma propagate [ConformalAPI] {c : ℝ → M}
    (hg : g.RicciFlat 8 U) (hS : g.TrapSet U S) (hab : a ≤ b)
    (H : ∀ t ∈ Icc a b, FaceAt g h U S Ω (c t))
    (hc : ∀ t ∈ Icc a b, ∃ r : ℝ, 0 ≤ r ∧
      HasVelWithinAt M c (r • grad h Ω (c t)) (Icc a b) t)
    (hb : c b ∈ closure (g.future U S)) :
    c a ∈ closure (g.future U S) := by
  have cont : ContinuousOn c (Icc a b) := by
    intro t ht
    obtain ⟨_, -, hd⟩ := hc t ht
    exact hd.continuousWithinAt
  have hK : IsCompact (Icc a b ∩ c ⁻¹' closure (g.future U S)) :=
    isCompact_Icc.of_isClosed_subset
      (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure) inter_subset_left
  obtain ⟨t, ⟨ht, htc⟩, first⟩ := hK.exists_isLeast ⟨b, right_mem_Icc.mpr hab, hb⟩
  rcases ht.1.eq_or_lt with rfl | hat
  · exact htc
  let e := M.chart (c t)
  have he : IsChart M 2 e := hg.reg₂.isChart _
  have hx : c t ∈ e.source := M.mem _
  have hn : Icc a b ∈ 𝓝[≤] t := Icc_mem_nhdsLE_of_mem ⟨hat, ht.2⟩
  obtain ⟨d, hd, hs⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (inter_mem hn ((cont t ht).mono_of_mem_nhdsWithin hn (e.open_source.mem_nhds hx)))
  have vel (s) (hds : s ∈ Icc d t) :
      ∃ r : ℝ, 0 ≤ r ∧ HasDerivWithinAt (e ∘ c)
        (r • Coord.gradUp (M.inChart h.mat e) (Ω ∘ e.symm) (e (c s))) (Icc d t) s := by
    obtain ⟨hs', hy⟩ := hs hds
    obtain ⟨r, hp, hd⟩ := hc s hs'
    refine ⟨r, hp, ?_⟩
    rw [grad_chart' he hy (H s hs').cd, ← Matrix.mulVec_smul,
      ← hasVelWithinAt_flat_iff]
    exact ((he.cdAt hy).hasJacAt (by decide)).comp_hasVelWithinAt _
      (hd.mono (fun _ hu => (hs hu).1))
  obtain ⟨s, hst, hsc⟩ := earlier_rim hd vel (rim hg hS (H t ht) he hx) isClosed_closure
    ((closedImage_iff hx _).mpr htc) (by simpa only [Function.comp_apply, e.left_inv hx]
      using (H t ht).zero)
  obtain ⟨hs', hy⟩ := hs ⟨hst.1, hst.2.le⟩
  exact (hst.2.not_ge (first ⟨hs', (closedImage_iff hy _).mp hsc⟩)).elim

public theorem makeBarrierAPI [ConformalAPI] : BarrierAPI where
  propagate := propagate
  pull hg hf _ := trap_pull hg hf

end

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main] attribute [instance] BlackHoleFormation.Physical.Barrier.makeBarrierAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier
