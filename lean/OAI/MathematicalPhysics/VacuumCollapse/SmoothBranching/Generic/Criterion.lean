module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The Xp/Cd transversality criterion

This file proves the ordinary (non-asymptotic) obstruction. In a subsequent
file we convert it to a test on probe menus.

The convenient form uses a proper filter on potential bad witnesses, whose
projection to station parameter space is at least as fine as `residual`.
Thus the incidence equations, auxiliary manifold and charts can all be chosen
*after* selecting one bad witness in the support. See `fat`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

@[expose] public section
open Filter Set Topology Function Module

noncomputable section

open TopologicalSpace

variable {X : Type} [TopologicalSpace X]
  {I : Type} {l : Filter I}

/-- Select a bad witness `w` and a filter converging to it, whose projected
station parameters are generic along the filter. Note `w` itself need not
have generic parameter; strengthen `P` first as necessary. -/
theorem fat [TopologicalSpace I] [SecondCountableTopology I] {x : I → X} {P : I → Prop}
    (h : ∃ᵇ z, ∃ i, x i = z ∧ P i) :
    ∃ i, P i ∧ ∃ l : Filter I, l.NeBot ∧ l ≤ 𝓝 i ∧ (∀ᶠ j in l, P j) ∧
      Tendsto x l (residual X) := by
  let s := {i | P i}
  let m := comap x (residual X) ⊓ 𝓟 s
  have : m.NeBot := by
    apply inf_principal_neBot_iff.mpr
    rintro u ⟨v, hv, hsub⟩
    obtain ⟨_, ⟨i, rfl, hp⟩, hi⟩ := (h.and_eventually hv).exists
    exact ⟨i, hsub hi, hp⟩
  have lind : IsLindelof s := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨i, hi, hip⟩ := lind (f := m) inf_le_right
  refine ⟨i, hi, 𝓝 i ⊓ m, hip, inf_le_left, ?_, ?_⟩
  · exact le_principal_iff.mp ((inf_le_right (a := 𝓝 i) (b := m)).trans inf_le_right)
  · exact tendsto_iff_comap.mpr (inf_le_right.trans inf_le_left)

variable {W : Type} [TopologicalSpace W]

/-- A witness lifts along some fat filter. -/
def FatAt (P : X → W → Prop) (x : X) (w : W) : Prop :=
  ∃ (I : Type) (l : Filter I), l.NeBot ∧ ∃ (X' : I → X) (W' : I → W),
    Tendsto X' l (𝓝 x) ∧ Tendsto X' l (residual X) ∧ Tendsto W' l (𝓝 w) ∧
    ∀ᶠ i in l, P (X' i) (W' i)

/-- For a predetermined event type (or countably many), at a generic
station *every* event witness admits a fat lift. -/
theorem residual_fat [SecondCountableTopology X] [SecondCountableTopology W]
    (P : X → W → Prop) :
    ∀ᵇ x, ∀ w, P x w → FatAt P x w := by
  by_contra! h
  let Q (p : X × W) := P p.1 p.2 ∧ ¬ FatAt P p.1 p.2
  obtain ⟨p, ⟨_, hn⟩, l, hne, hl, he, hr⟩ :=
    fat (x := Prod.fst) (P := Q) (h.mono fun x ⟨w, hw⟩ => ⟨(x,w), rfl, hw⟩)
  exact hn ⟨_, l, hne, Prod.fst, Prod.snd,
    (continuous_fst.tendsto p).mono_left hl, hr, (continuous_snd.tendsto p).mono_left hl,
    he.mono fun _ hw => hw.1⟩

variable [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module ℝ X] [ContinuousSMul ℝ X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {ι : X →L[ℝ] E} {x : I → X} {a : I → A} {x₀ : X} {a₀ : A}

section Regular

variable {F : E × A → B}

omit [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [FiniteDimensional ℝ B] in
/-- In arbitrarily small product patches the parameter projection of the
zeros contains nonempty interior (compact projection). -/
private theorem project_patch [l.NeBot]
    (hF : ContDiffAt ℝ 1 F (ι x₀, a₀))
    (hx : Tendsto x l (𝓝 x₀)) (ha : Tendsto a l (𝓝 a₀))
    (hr : Tendsto x l (residual X))
    (hz : ∀ᶠ i in l, F (ι (x i), a i) = 0)
    {s : Set (E × A)} (hs : s ∈ 𝓝 (ι x₀, a₀)) :
    ∃ y, ∀ᶠ z in 𝓝 y, ∃ a, (ι z, a) ∈ s ∧ F (ι z, a) = 0 := by
  obtain ⟨u, hu, hc, hsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hs (hF.eventually (by decide)))
  have cont : ContinuousOn F u :=
    fun w hw => (show ContDiffAt ℝ 1 F w from (hsub hw).2).continuousAt.continuousWithinAt
  let Z := u ∩ F ⁻¹' {0}
  have cz : IsClosed Z := cont.preimage_isClosed_of_isClosed hc isClosed_singleton
  obtain ⟨K, kc, hK⟩ := exists_compact_mem_nhds a₀
  have : CompactSpace K := isCompact_iff_compactSpace.mp kc
  let s' := (fun p : X × K => (ι p.1, (p.2 : A))) ⁻¹' Z
  have cl : IsClosed (Prod.fst '' s') :=
    isClosedMap_fst_of_compactSpace _ (cz.preimage (by fun_prop))
  have ev : ∀ᶠ i in l, x i ∈ Prod.fst '' s' := by
    filter_upwards [hz, ha hK, (((ι.continuous.tendsto _).comp hx).prodMk_nhds ha) hu] with i h1 h2 h3
    exact ⟨(x i, ⟨a i, h2⟩), ⟨h3, h1⟩, rfl⟩
  have ne : interior (Prod.fst '' s') ≠ ∅ := by
    intro he
    have nowhere : IsNowhereDense (Prod.fst '' s') :=
      by rw [IsNowhereDense, cl.closure_eq, he]
    obtain ⟨_, hy, hn⟩ := (ev.and (hr.eventually nowhere.isMeagre)).exists
    exact hn hy
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr ne
  refine ⟨y, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
  obtain ⟨⟨z, a⟩, ⟨hw, hp⟩, rfl⟩ := hz
  exact ⟨a, (hsub hw).1, hp⟩

omit [FiniteDimensional ℝ B] in
private theorem no_embedding (hd : finrank ℝ A < finrank ℝ B)
    {s : Set B} (hs : s ∈ 𝓝 (0 : B))
    {C : NNReal} {f : s → A} (h : AntilipschitzWith C f) : False := by
  have lt : dimH s < finrank ℝ B := calc
    _ = dimH (univ : Set s) := by
      rw [← (isometry_subtype_coe (s := s)).dimH_image univ, image_univ, Subtype.range_val]
    _ ≤ dimH (f '' univ) := h.le_dimH_image _
    _ ≤ dimH (univ : Set A) := dimH_mono (subset_univ _)
    _ < _ := by rw [Real.dimH_univ_eq_finrank]; exact Nat.cast_lt.mpr hd
  obtain ⟨_, hy, hn⟩ := mem_closure_iff_nhds.mp (dense_compl_of_dimH_lt_finrank lt 0) s hs
  exact hn hy

omit [FiniteDimensional ℝ B] in
/-- Slice estimate by strict differentiability. In coordinates along `r`
plus transverse error `w`, two nearby zeros control their slice difference. -/
private theorem slice_est {G : E → B} {z : E} {L : E →L[ℝ] B}
    (h : HasStrictFDerivAt G L z)
    (r : B →L[ℝ] E) (hr : ∀ b, L (r b) = b) :
    ∃ s ∈ 𝓝 z, ∃ C : NNReal, ∀ p ∈ s, ∀ q ∈ s, G p = G q →
      ∀ b w, p - q = r b + w → ‖b‖ ≤ C * ‖w‖ := by
  let d := (2 * (1 + ‖r‖))⁻¹
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨u, hu, v, hv, hsub⟩ := mem_nhds_prod_iff.mp (h.isLittleO.def hd)
  refine ⟨u ∩ v, inter_mem hu hv, ⟨2 * (d + ‖L‖), by positivity⟩, ?_⟩
  intro p hp q hq he b w hw
  have he' : ‖G p - G q - L (p-q)‖ ≤ d * ‖p-q‖ := hsub (a := (p,q)) ⟨hp.1,hq.2⟩
  rw [he, sub_self, zero_sub, norm_neg, hw, map_add, hr] at he'
  have step : ‖b + L w‖ ≤ d * ((1 + ‖r‖)*‖b‖ + ‖w‖) := by
    refine he'.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hd.le)
    gcongr
    exact r.le_of_opNorm_le (by simp) _
  have tri := norm_sub_le (b + L w) (L w)
  rw [add_sub_cancel_right] at tri
  have hde : d * (1 + ‖r‖) = 1 / 2 := by unfold d; field_simp
  rw [mul_add, ← mul_assoc, hde] at step
  change ‖b‖ ≤ 2 * (d + ‖L‖) * ‖w‖
  linarith only [step, tri, L.le_opNorm w]

/-- Overdimensioned incidence along a fat limit cannot be submersive. -/
theorem regular [l.NeBot]
    (hi : Surjective ι)
    (hd : finrank ℝ A < finrank ℝ B)
    (hF : ContDiffAt ℝ 1 F (ι x₀, a₀))
    (hx : Tendsto x l (𝓝 x₀)) (ha : Tendsto a l (𝓝 a₀))
    (hr : Tendsto x l (residual X))
    (hz : ∀ᶠ i in l, F (ι (x i), a i) = 0) :
    ¬ Surjective (fderiv ℝ F (ι x₀, a₀)) := by
  intro h
  -- slice
  let P := ι.prodMap (ContinuousLinearMap.id ℝ A)
  have hp : Surjective P := by
    rintro ⟨z,a⟩
    obtain ⟨y, rfl⟩ := hi z
    exact ⟨(y,a), rfl⟩
  let L := fderiv ℝ F (ι x₀, a₀)
  obtain ⟨D, hD⟩ := (L.comp P).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (h.comp hp))
  let r := P.comp D.toContinuousLinearMap
  obtain ⟨s, hs, C, hc⟩ := slice_est (hF.hasStrictFDerivAt one_ne_zero)
    r (LinearMap.congr_fun hD)
  obtain ⟨y, hy⟩ := project_patch hF hx ha hr hz hs
  -- lift a ball of slice parameters to auxiliary space
  have tend : Tendsto (fun b => y + (D b).1) (𝓝 0) (𝓝 y) := by
    simpa using! (continuous_const (y := y) |>.add D.continuous_of_finiteDimensional.fst).tendsto 0
  let z b := ι (y + (D b).1)
  let U := {b | ∃ a, (z b, a) ∈ s ∧ F (z b, a) = 0}
  have hu : U ∈ 𝓝 0 := tend.eventually hy
  choose g hg hg' using (fun b : U => show ∃ a, (z b, a) ∈ s ∧ F (z b, a) = 0 from b.property)
  let q (b : U) := g b - (D b).2
  refine no_embedding hd hu (show AntilipschitzWith C q from .of_le_mul_dist ?_)
  intro b c
  rw [Subtype.dist_eq, dist_eq_norm_sub, dist_eq_norm_sub]
  let w : E × A := (0, q b - q c)
  have hw : ‖w‖ = ‖q b - q c‖ := by simp [w]
  rw [← hw]
  refine hc _ (hg b) _ (hg c) ((hg' b).trans (hg' c).symm) _ _ ?_
  rw [map_sub]
  apply Prod.ext
  · change z b - z c = ι (D b).1 - ι (D c).1 + 0
    simp [z]
  · change g b - g c = (D b).2 - (D c).2 + (q b - q c)
    unfold q
    abel

theorem residual_regular [SecondCountableTopology X]
    (hi : Surjective ι)
    (hd : finrank ℝ A < finrank ℝ B) :
    ∀ᵇ x, ∀ a : A, ContDiffAt ℝ 1 F (ι x, a) → F (ι x, a) = 0 →
      ¬ Surjective (fderiv ℝ F (ι x, a)) := by
  by_contra! h
  let P (p : X × A) := ContDiffAt ℝ 1 F (ι p.1, p.2) ∧ F (ι p.1, p.2) = 0 ∧
    Surjective (fderiv ℝ F (ι p.1, p.2))
  obtain ⟨p, ⟨h₁, _, h₂⟩, l, _, hl, ev, hr⟩ := fat (P := P) (x := Prod.fst)
    (h.mono fun x ⟨a, ha⟩ => ⟨(x,a), rfl, ha⟩)
  exact regular hi hd h₁ (continuous_fst.continuousAt.mono_left hl)
    (continuous_snd.continuousAt.mono_left hl) hr (ev.mono fun _ hp => hp.2.1) h₂

end Regular

private theorem annihilator {T : E →L[ℝ] B} (h : ¬ Surjective T) :
    ∃ f : B →L[ℝ] ℝ, ‖f‖ = 1 ∧ ∀ x, f (T x) = 0 := by
  obtain ⟨L, hL, hk⟩ := T.toLinearMap.range.exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp h))
  let f := L.toContinuousLinearMap
  have hne : f ≠ 0 := by simpa [f]
  refine ⟨‖f‖⁻¹ • f, ?_, fun x => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · have : f (T x) = 0 := hk ⟨x, rfl⟩
    rw [smul_apply, this, smul_zero]

open Finset in
private theorem deficient {n : ℕ} (hn : 0 < n)
    {T : E →L[ℝ] (Fin n → ℝ)} (h : ¬ Surjective T) :
    ∃ j, ∀ x, ‖T x j‖ ≤ ∑ i ∈ Finset.univ.erase j, ‖T x i‖ := by
  obtain ⟨L, hnL, hz⟩ := annihilator h
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  let a i := L (e i)
  have expansion (y : Fin n → ℝ) : L y = ∑ i, y i * a i := by
    have : y = ∑ i, y i • e i := by
      ext j
      simp [e, Pi.single_apply]
    conv_lhs => rw [this]
    simp [a]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, hj, mx⟩ := Finset.univ.exists_max_image (fun i => ‖a i‖) univ_nonempty
  have pos : 0 < ‖a j‖ := by
    by_contra! hn'
    have z (i) : a i = 0 := norm_le_zero_iff.mp ((mx i (mem_univ _)).trans hn')
    have : L = 0 := by ext y; rw [expansion]; simp [z]
    simp [this] at hnL
  refine ⟨j, fun x => ?_⟩
  specialize hz x
  rw [expansion, ← sum_erase_add _ _ hj, add_eq_zero_iff_neg_eq] at hz
  rw [← mul_le_mul_iff_left₀ pos, ← norm_mul, ← hz, norm_neg, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [norm_mul]
  gcongr
  exact mx i (mem_univ _)

/-- Choose witnesses with compact range after refining a filter. -/
theorem select_compact {Y : Type} [TopologicalSpace Y] [Nonempty Y] {K : Set Y}
    (hK : IsCompact K) [l.NeBot] {P : I → Y → Prop}
    (h : ∀ᶠ i in l, ∃ y ∈ K, P i y) :
    ∃ y ∈ K, ∃ f : I → Y, ∃ m ≤ l, m.NeBot ∧ Tendsto f m (𝓝 y) ∧
      ∀ᶠ i in m, P i (f i) := by
  classical
  choose! f hf using (fun i (h : ∃ y ∈ K, P i y) => h)
  have ev := h.mono hf
  have mem : K ∈ map f l := ev.mono fun _ hw => hw.1
  obtain ⟨y, hy, hc⟩ := hK (le_principal_iff.mpr mem)
  refine ⟨y, hy, f, l ⊓ comap f (𝓝 y), inf_le_left, ?_, tendsto_iff_comap.mpr inf_le_right,
    (ev.mono fun _ hw => hw.2).filter_mono inf_le_left⟩
  rw [neBot_inf_comap_iff_map, inf_comm]
  exact hc

/-- Criticality with bounded Hessian rank, in row-comparison form. -/
structure Obstruction (f : E → ℝ) (z : E) : Prop where
  critical : fderiv ℝ f z = 0
  deficient : ∃ n : ℕ, ∀ v : Fin n → E, ∃ j, ∀ w,
    ‖fderiv ℝ (fderiv ℝ f) z w (v j)‖ ≤
      ∑ i ∈ Finset.univ.erase j, ‖fderiv ℝ (fderiv ℝ f) z w (v i)‖

variable {F : E × A → B}

private theorem obstruction_of_row [l.NeBot]
    (hi : Surjective ι)
    (hF : ContDiffAt ℝ 2 F (ι x₀, a₀))
    (hx : Tendsto x l (𝓝 x₀)) (ha : Tendsto a l (𝓝 a₀))
    (hr : Tendsto x l (residual X))
    {L : I → B →L[ℝ] ℝ} {L₀ : B →L[ℝ] ℝ}
    (hL : Tendsto L l (𝓝 L₀))
    (hz : ∀ᶠ i in l, fderiv ℝ (L i ∘ F) (ι (x i), a i) = 0) :
    Obstruction (L₀ ∘ F) (ι x₀, a₀) := by
  -- Augment auxiliary by the row
  let p := (ι x₀, a₀, L₀)
  let D (y : E × A × (B →L[ℝ] ℝ)) := fderiv ℝ (y.2.2 ∘ F) (y.1, y.2.1)
  have hD : ContDiffAt ℝ 1 D p := by
    apply ContDiffAt.fderiv (n := 2)
    · exact contDiffAt_fst.snd.snd.clm_apply (hF.comp (f := Prod.snd) (p,p.1,p.2.1) contDiffAt_snd)
    · fun_prop
    · decide
  have ha' := ha.prodMk_nhds hL
  constructor
  · have tend := hD.continuousAt.tendsto.comp
      ((((ι.continuous.tendsto _).comp hx)).prodMk_nhds ha')
    exact tendsto_nhds_unique_of_eventuallyEq tend tendsto_const_nhds hz
  let n := finrank ℝ (A × (B →L[ℝ] ℝ)) + 1
  refine ⟨n, fun v => ?_⟩
  let G y (j : Fin n) := D y (v j)
  have hG : ContDiffAt ℝ 1 G p :=
    contDiffAt_pi.mpr fun _ => hD.clm_apply contDiffAt_const
  have hd : finrank ℝ (A × (B →L[ℝ] ℝ)) < finrank ℝ (Fin n → ℝ) := by simp [n]
  have zz : ∀ᶠ i in l, G (ι (x i), a i, L i) = 0 := by
    filter_upwards [hz] with i eqn
    funext j
    exact DFunLike.congr_fun eqn _
  obtain ⟨j, hj⟩ := deficient (Nat.succ_pos _) (regular hi hd hG hx ha' hr zz)
  -- Differentiate along the fixed-row slice
  let t (z : E × A) := (z.1, z.2, L₀)
  have ht : DifferentiableAt ℝ t (ι x₀, a₀) := by fun_prop
  refine ⟨j, fun w => ?_⟩
  let u := fderiv ℝ t (ι x₀, a₀) w
  have eqn k : fderiv ℝ (fderiv ℝ (L₀ ∘ F)) (ι x₀, a₀) w (v k) = fderiv ℝ G p u k := by
    have hdD := hD.differentiableAt one_ne_zero
    change fderiv ℝ (D ∘ t) _ _ _ = _
    rw [fderiv_comp (f := t) (ι x₀, a₀) hdD ht]
    change fderiv ℝ D p u _ = _
    have eqd : fderiv ℝ (fun y => G y k) p u = fderiv ℝ D p u (v k) := by
      dsimp only [G]
      rw [fderiv_clm_apply hdD (differentiableAt_const _)]
      simp
    rw [← eqd, fderiv_apply (hG.differentiableAt one_ne_zero)]
    rfl
  simp_rw [eqn]
  exact hj u

variable [SecondCountableTopology X]

/-- **Generic insertion criterion**, finite-rank obstruction.

Overdimensioned C² incidence with fat zero witnesses. The fat limit has
a nonzero scalar row combination which is critical with bounded Hessian rank. -/
theorem criterion [l.NeBot]
    (hi : Surjective ι)
    (hd : finrank ℝ A < finrank ℝ B)
    (hF : ContDiffAt ℝ 2 F (ι x₀, a₀))
    (hx : Tendsto x l (𝓝 x₀)) (ha : Tendsto a l (𝓝 a₀))
    (hr : Tendsto x l (residual X))
    (hz : ∀ᶠ i in l, F (ι (x i), a i) = 0) :
    ∃ L : B →L[ℝ] ℝ, L ≠ 0 ∧ Obstruction (L ∘ F) (ι x₀, a₀) := by
  let K : Set (B →L[ℝ] ℝ) := Metric.sphere 0 1
  have ev : ∀ᶠ i in l, ∃ L ∈ K, fderiv ℝ (L ∘ F) (ι (x i), a i) = 0 := by
    have tend := ((ι.continuous.tendsto _).comp hx).prodMk_nhds ha
    filter_upwards [hr.eventually (residual_regular (F := F) hi hd), hz,
      tend.eventually (hF.eventually (by decide))] with i h1 h2 h3
    obtain ⟨L, hn, hz⟩ := annihilator (h1 _ (h3.of_le (by decide)) h2)
    refine ⟨L, by simpa [K], ?_⟩
    rw [fderiv_comp (ι (x i), a i) L.differentiableAt (h3.differentiableAt (by decide)), L.fderiv]
    exact DFunLike.ext _ _ hz
  obtain ⟨L, hn, f, _, hm, _, hf, hfz⟩ := select_compact (isCompact_sphere _ _) ev
  refine ⟨L, ?_, obstruction_of_row hi hF (hx.mono_left hm) (ha.mono_left hm) (hr.mono_left hm) hf hfz⟩
  rintro rfl
  simp at hn

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Pull back through an affine slice. -/
theorem Obstruction.slice {f : E → ℝ} {z : Q} (b : E) (L : Q →L[ℝ] E)
    (hf : ContDiffAt ℝ 2 f (L z + b))
    (h : Obstruction f (L z + b)) :
    Obstruction (fun y => f (L y + b)) z := by
  let g y := L y + b
  let M : (E →L[ℝ] ℝ) →L[ℝ] Q →L[ℝ] ℝ := L.precomp ℝ
  have dg y : HasFDerivAt g L y := L.hasFDerivAt.add_const _
  have eqn : fderiv ℝ (f ∘ g) =ᶠ[𝓝 z] M ∘ (fderiv ℝ f ∘ g) := by
    filter_upwards [(dg z).continuousAt.eventually (hf.eventually (by decide))] with y hy
    exact ((hy.differentiableAt (by decide)).hasFDerivAt.comp y (dg y)).fderiv
  change Obstruction (f ∘ g) z
  constructor
  · rw [eqn.eq_of_nhds]
    change M (fderiv ℝ f (L z + b)) = 0
    rw [h.critical, map_zero]
  obtain ⟨n, hn⟩ := h.deficient
  refine ⟨n, fun v => ?_⟩
  obtain ⟨j, hj⟩ := hn (L ∘ v)
  refine ⟨j, fun w => ?_⟩
  have df := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  rw [eqn.fderiv_eq, (M.hasFDerivAt.comp z (df.hasFDerivAt.comp z (dg z))).fderiv]
  exact hj (L w)

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

/-- Variant with released mark coordinates in `R`; obstruction tested
in full parameter space with auxiliaries frozen. -/
theorem release [l.NeBot] {f : (E × R) × A → B}
    (hi : Surjective ι)
    (hd : finrank ℝ A < finrank ℝ B)
    (hf : ContDiffAt ℝ 2 f ((ι x₀, 0), a₀))
    (hx : Tendsto x l (𝓝 x₀)) (ha : Tendsto a l (𝓝 a₀))
    (hr : Tendsto x l (residual X))
    (hz : ∀ᶠ i in l, f ((ι (x i), 0), a i) = 0) :
    ∃ L : B →L[ℝ] ℝ, L ≠ 0 ∧ ∃ w : R →L[ℝ] ℝ,
      Obstruction (fun p => L (f (p, a₀)) + w p.2) (ι x₀, 0) := by
  let z := (ι x₀, (0 : R), a₀)
  let u (p : E × R × A) := ((p.1, p.2.1), p.2.2)
  let F (p) := (f (u p), p.2.1)
  have hF : ContDiffAt ℝ 2 F z :=
    (hf.comp (f := u) z (by unfold u; fun_prop)).prodMk contDiffAt_snd.fst
  have hd' : finrank ℝ (R × A) < finrank ℝ (B × R) := by rw [finrank_prod,finrank_prod]; omega
  obtain ⟨T, ht, ob⟩ := criterion hi hd' hF hx (tendsto_const_nhds.prodMk_nhds ha) hr
    (hz.mono fun _ he => Prod.ext he rfl)
  let L := T.comp (ContinuousLinearMap.inl ℝ B R)
  let w := T.comp (ContinuousLinearMap.inr ℝ B R)
  have split b r : T (b,r) = L b + w r := by
    change _ = T (b,0) + T (0,r)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  let q := (ι x₀, (0 : R))
  have obs : Obstruction (fun p => L (f (p, a₀)) + w p.2) q := by
    let P := (ContinuousLinearMap.id ℝ E).prodMap (ContinuousLinearMap.inl ℝ R A)
    let a : E × R × A := (0,0,a₀)
    have eqn (p) : P p + a = (p.1,p.2,a₀) := by
      change (p.1,p.2,(0:A)) + (0,0,a₀) = _
      simp
    have s : P q + a = z := eqn _
    have fun_eq : (fun p => L (f (p, a₀)) + w p.2) = (fun p => (T ∘ F) (P p + a)) := by
      funext p
      rw [← split, eqn]
      rfl
    rw [fun_eq]
    exact Obstruction.slice _ _ (s.symm ▸ T.contDiff.comp_contDiffAt _ hF) (s.symm ▸ ob)
  refine ⟨L, ?_, w, obs⟩
  intro he
  have obs' : Obstruction (w.comp (ContinuousLinearMap.snd ℝ E R)) q := by
    change Obstruction (fun p => w p.2) q
    simpa [he] using obs
  have crit := obs'.critical
  rw [ContinuousLinearMap.fderiv] at crit
  apply ht
  refine DFunLike.ext _ _ fun (b,r) => ?_
  rw [split, he, zero_apply, zero_add]
  exact DFunLike.congr_fun crit (0,r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
