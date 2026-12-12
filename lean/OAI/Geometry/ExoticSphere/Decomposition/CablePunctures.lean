import OAI.Geometry.Manifold.CircleCharts
import OAI.Geometry.Manifold.Surface.PantsCharts

/-!
Charts on two punctured planes describe the base and covering surfaces of the cable. Squaring
relates the two sets of cuff coordinates.
-/

/-! Planar coordinates on a three-punctured sphere. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Seams.CableCover
open Set Function Filter _root_.Topology
open Manifold.Gluing
open Decomposition Pages.PlanarCurves

abbrev Page := page 2

abbrev Legs := Fin 3 ≃ Option (Fin 2)

abbrev span := Ioc (0 : ℝ) 1

structure PlanarChart (a b : ℂ) where
  f : Page.X → ℂ
  inj : Injective f
  pos : Manifold.Orientation.PreservesOrientation Page.orientation Manifold.Orientation.complexOrientation f
  range_iff (z) : z ∈ range f ↔ z ≠ a ∧ z ≠ b

/-- Disk coordinates for the two radial profiles. -/
def radialCoord (d : ℝ) (θ : Circle) := (d/8) • (θ : ℂ)

def squaredRadiusCoord (d : ℝ) (θ : Circle) := ((d/8)^2) • (θ : ℂ)

lemma radialCoord_norm {d : ℝ} (h : 0 ≤ d) (θ : Circle) :
    ‖radialCoord d θ‖ = d/8 := by
  unfold radialCoord
  simp [abs_of_nonneg h]

lemma radialCoord_ne {d : ℝ} (h : 0 < d) (θ : Circle) :
    radialCoord d θ ≠ 0 := by
  rw [← norm_pos_iff, radialCoord_norm h.le]
  positivity

lemma squaredRadiusCoord_ne {d : ℝ} (h : 0 < d) (θ : Circle) :
    squaredRadiusCoord d θ ≠ 0 :=
  smul_ne_zero (by positivity) (by simp)

lemma radialCoord_sq (d θ) : radialCoord d θ ^ 2 = squaredRadiusCoord d (θ ^ 2) := by
  simp [radialCoord, squaredRadiusCoord, Complex.real_smul, mul_pow]

lemma radialCoord_neg (d θ) : radialCoord d (-θ) = -radialCoord d θ :=
  smul_neg (d/8) (θ : ℂ)

lemma radialCoord_le {d} (hd : d ∈ span) (θ) :
    ‖radialCoord d θ‖ ≤ 1/8 := by rw [radialCoord_norm hd.1.le]; linarith [hd.2]

lemma plus_ne {d} (hd : d ∈ span) (θ) :
    1 + radialCoord d θ ≠ 0 := by
  intro e
  have := radialCoord_le hd θ
  rw [eq_neg_of_add_eq_zero_right e, norm_neg, norm_one] at this
  norm_num at this

def coverCuff (i : Fin 3) (d θ) :=
  ![(radialCoord d θ)⁻¹, 1+radialCoord d θ, -(1+radialCoord d θ)] i

def baseCuff (i : Fin 3) (d θ) :=
  ![(squaredRadiusCoord d θ)⁻¹, (1+radialCoord d θ)^2, squaredRadiusCoord d θ] i

lemma coverCuff_ne (i) {d} (hd : d ∈ span) (θ) :
    coverCuff i d θ ≠ 0 := by
  fin_cases i
  · exact inv_ne_zero (radialCoord_ne hd.1 θ)
  · exact plus_ne hd θ
  · exact neg_ne_zero.mpr (plus_ne hd θ)

structure CoverChart (l : Legs) extends PlanarChart 1 (-1) where
  at_cuff : ∀ i {d}, d ∈ span → ∀ θ, f (cuff (l i) (θ, 4*d)) = coverCuff i d θ

structure BaseChart (l : Legs) extends PlanarChart 1 0 where
  at_cuff : ∀ i {d}, d ∈ span → ∀ θ, f (cuff (l i) (θ, d)) = baseCuff i d θ

open Manifold.Surface Manifold.Surface.RiemannSphere Manifold.Surface.Holomorphic
open Manifold.Surface.PunctureCharts TopologicalSpace

variable (a b : ℂ)

private abbrev twicePuncturedPlane : Opens ℂ :=
  ⟨{z | z ≠ a ∧ z ≠ b}, (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_ne_fun continuous_id continuous_const)⟩

private def orientedPlane : Manifold.Collars.OrientedManifold 2 where
  toOpenManifold := smoothPlane.restrict (twicePuncturedPlane a b)
  orientation := Manifold.Orientation.pullOrientation (SmoothStructure.localDiffeoAt_inclusion (twicePuncturedPlane a b)) Manifold.Orientation.complexOrientation
  hausdorff := inferInstanceAs (T2Space ↥(twicePuncturedPlane a b))
  secondCountable := inferInstanceAs (SecondCountableTopology ↥(twicePuncturedPlane a b))

private lemma orientedPlane_pos :
    Manifold.Orientation.PreservesOrientation (orientedPlane a b).orientation
      Manifold.Orientation.complexOrientation Subtype.val :=
  Manifold.Orientation.positive_pullOrientation ..

private lemma exists_planarChart (l : Legs) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 8)
    (T : DisjointCharts (Fin 3))
    (h0 : T.center 0 = infty) (h1 : T.center 1 = ofComplex a) (h2 : T.center 2 = ofComplex b)
    (gz : ∀ i, (T.chart i).radialProfile 0 = 0)
    (stamp : Fin 3 → ℝ → Circle → ℂ)
    (hs : ∀ i, ∀ d ∈ span, ∀ θ,
      (T.chart i).polarCoord θ ((T.chart i).radialProfile d) = ofComplex (stamp i d θ)) :
    ∃ c : PlanarChart a b,
      ∀ i {d}, d ∈ span → ∀ θ, c.f (cuff (l i) (θ, r*d)) = stamp i d θ := by
  let j : Manifold.Collars.OrientedEmbedding (orientedPlane a b) orientedSphere :=
    ⟨ofComplex ∘ Subtype.val, (orientedPlane_pos a b).comp Manifold.Orientation.Surface.positive_sphereChart,
      isOpenEmbedding_ofComplex.injective.comp Subtype.val_injective⟩
  have e : range j.f = T.surface := by
    rw [T.surface_eq_punctured gz]
    ext x
    constructor
    · rintro ⟨z, rfl⟩ ⟨i, h⟩
      fin_cases i
      · exact ofComplex_ne_infty _ (h.symm.trans h0)
      · exact z.prop.1 (isOpenEmbedding_ofComplex.injective (h.symm.trans h1))
      · exact z.prop.2 (isOpenEmbedding_ofComplex.injective (h.symm.trans h2))
    intro h
    obtain ⟨z, rfl⟩ := (eq_infty_or_mem_range x).resolve_left fun k => h ⟨0, h0.trans k.symm⟩
    refine ⟨⟨z, ?_⟩, rfl⟩
    exact ⟨fun k => h ⟨1, h1.trans (congrArg _ k.symm)⟩,
      fun k => h ⟨2, h2.trans (congrArg _ k.symm)⟩⟩
  obtain ⟨k, s, laws⟩ := (standardSurface (by decide) l hr).exists_matchingEmbedding ⟨T, j, e⟩
  have ran : range (Subtype.val ∘ k.f) = twicePuncturedPlane a b := by
    rw [range_comp, s.range_eq, image_univ, Subtype.range_val]
  refine ⟨⟨Subtype.val ∘ k.f, Subtype.val_injective.comp k.inj,
    k.preservesOrientation.comp (orientedPlane_pos a b), fun z => by rw [ran]; rfl⟩,
    fun i d hd θ => isOpenEmbedding_ofComplex.injective ?_⟩
  exact (laws i θ d hd _ (standardCoord_polarCoord (by decide) l hr i θ hd)).trans
    (hs i d hd θ)

private lemma apart (s t u : PunctureChart)
    (st : ∀ z w, ‖z‖ < s.radius → ‖w‖ < t.radius → s.coord z ≠ t.coord w)
    (su : ∀ z w, ‖z‖ < s.radius → ‖w‖ < u.radius → s.coord z ≠ u.coord w)
    (tu : ∀ z w, ‖z‖ < t.radius → ‖w‖ < u.radius → t.coord z ≠ u.coord w)
    {i j : Fin 3} {z w}
    (hz : ‖z‖ < (![s, t, u] i).radius) (hw : ‖w‖ < (![s, t, u] j).radius)
    (h : (![s, t, u] i).coord z = (![s, t, u] j).coord w) :
    i = j := by
  fin_cases i <;> fin_cases j <;> try rfl
  · exact (st _ _ hz hw h).elim
  · exact (su _ _ hz hw h).elim
  · exact (st _ _ hw hz h.symm).elim
  · exact (tu _ _ hz hw h).elim
  · exact (su _ _ hw hz h.symm).elim
  · exact (tu _ _ hw hz h.symm).elim

private def coverInfinity : PunctureChart where
  coord := RiemannSphere.ofReciprocal
  radius := 1/4
  injective := isOpenEmbedding_ofReciprocal.injective.injOn
  holomorphicAt z _ := localBiholomorph_ofReciprocal z
  radialProfile d := d/8
  nonneg_zero := by norm_num
  lt_radius_one := by norm_num
  smooth := by fun_prop
  deriv_pos := by intro d _; simp

private def coverPositive : PunctureChart :=
  { coverInfinity with
    coord := ofComplex ∘ (1+·)
    injective := (isOpenEmbedding_ofComplex.injective.comp (add_right_injective _)).injOn
    holomorphicAt := fun z _ => localBiholomorph_comp (holomorphic_shift _) localBiholomorph_ofComplex z }

private def coverNegative : PunctureChart :=
  { coverInfinity with
    coord := ofComplex ∘ fun z => -(1+z)
    injective := (isOpenEmbedding_ofComplex.injective.comp
      (neg_injective.comp (add_right_injective _))).injOn
    holomorphicAt := by
      have f := holomorphic_affine (-1) (show (-1 : ℂ) ≠ 0 by norm_num)
      rw [show (fun z : ℂ => -1 + -1*z) = fun z => -(1+z) by funext; ring] at f
      exact fun z _ => localBiholomorph_comp f localBiholomorph_ofComplex z }

private def baseInfinity : PunctureChart :=
  { coverInfinity with
    radialProfile := fun d => (d/8)^2
    nonneg_zero := by norm_num
    lt_radius_one := by change (1/8:ℝ)^2 < 1/4; norm_num
    smooth := by fun_prop
    deriv_pos := by
      intro d hd
      rw [(((hasDerivAt_id' d).div_const _).fun_pow 2).deriv]
      positivity }

private def baseZero : PunctureChart :=
  { baseInfinity with
    coord := ofComplex
    injective := isOpenEmbedding_ofComplex.injective.injOn
    holomorphicAt := fun z _ => localBiholomorph_ofComplex z }

private lemma far {z w : ℂ} (hz : ‖z‖ < 1/4) (hw : ‖w‖ ≤ 4) :
    RiemannSphere.ofReciprocal z ≠ ofComplex w := by
  by_cases h : z = 0
  · rw [h, ofReciprocal_zero]
    exact Ne.symm (ofComplex_ne_infty w)
  rw [ofReciprocal_eq_ofComplex_inv _ h]
  intro e
  rw [← isOpenEmbedding_ofComplex.injective e, norm_inv, inv_le_comm₀ (norm_pos_iff.mpr h)
    (by norm_num : (0:ℝ)<4)] at hw
  exact hz.not_ge (by rwa [one_div])

private lemma shifted_re_bound_hi {z : ℂ} (hz : ‖z‖ < 1/4) :
    ‖1+z‖ ≤ 2 := by
  simpa using (norm_add_le 1 z).trans (by rw [norm_one]; linarith)

private lemma shifted_re_bound {z : ℂ} (hz : ‖z‖ < 1/4) :
    1/2 < (1+z).re := by
  simp only [Complex.add_re, Complex.one_re]
  linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]

private lemma shifted_re_bound_lo {z : ℂ} (hz : ‖z‖ < 1/4) :
    1/2 < ‖1+z‖ :=
  (shifted_re_bound hz).trans_le (Complex.re_le_norm _)

private lemma shifted_re_bound_sep {z w : ℂ} (hz : ‖z‖ < 1/4) (hw : ‖w‖ < 1/4) :
    1+z ≠ -(1+w) := by
  intro e
  have := shifted_re_bound hz
  rw [e, Complex.neg_re] at this
  linarith [shifted_re_bound hw]

private def basePositive : PunctureChart :=
  { coverInfinity with
    coord := ofComplex ∘ fun z => (1+z)^2
    injective := by
      intro z hz w hw e
      rw [Metric.mem_ball, dist_zero_right] at hz hw
      exact add_left_cancel ((Squaring.square_eq_iff.mp
        (isOpenEmbedding_ofComplex.injective e)).resolve_right (shifted_re_bound_sep hz hw))
    holomorphicAt := fun z h => localBiholomorphAt_comp
      (localBiholomorphAt_comp (holomorphic_shift 1 z) (Squaring.localBiholomorphAt_square (1+z)
        (norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans (shifted_re_bound_lo h)))))
      (localBiholomorph_ofComplex _) }

private def coverCharts : DisjointCharts (Fin 3) where
  chart := ![coverInfinity, coverPositive, coverNegative]
  separate := apart _ _ _
    (fun _ _ hz hw => far hz ((shifted_re_bound_hi hw).trans (by norm_num)))
    (fun z w hz hw => far hz (show ‖-(1+w)‖ ≤ 4 by
      rw [norm_neg]
      exact (shifted_re_bound_hi hw).trans (by norm_num)))
    (fun _ _ hz hw e => shifted_re_bound_sep hz hw (isOpenEmbedding_ofComplex.injective e))

private def baseCharts : DisjointCharts (Fin 3) where
  chart := ![baseInfinity, basePositive, baseZero]
  separate := apart _ _ _
    (fun z w hz hw => far hz (show ‖(1+w)^2‖ ≤ 4 by
      rw [norm_pow]; nlinarith [shifted_re_bound_hi hw, norm_nonneg (1+w)]))
    (fun z w hz hw => far hz
      ((hw : ‖w‖ < 1/4).le.trans (by norm_num)))
    (fun z w hz hw e => by
      have k : (1+z)^2 = w := isOpenEmbedding_ofComplex.injective e
      have k' := congrArg norm k
      rw [norm_pow] at k'
      nlinarith [shifted_re_bound_lo hz, show ‖w‖ < 1/4 from hw])

lemma coverChart_exists (l : Legs) : Nonempty (CoverChart l) := by
  have v := exists_planarChart 1 (-1) l (r := 4) (by constructor <;> norm_num) coverCharts ofReciprocal_zero
    (congrArg ofComplex (add_zero _))
    (congrArg ofComplex (congrArg Neg.neg (add_zero _)))
    (by intro i; fin_cases i <;> exact zero_div _) coverCuff
  obtain ⟨c, h⟩ := v (by
    intro i d hd θ
    fin_cases i
    · exact ofReciprocal_eq_ofComplex_inv (radialCoord d θ) (radialCoord_ne hd.1 θ)
    · rfl
    · rfl)
  exact ⟨⟨c, h⟩⟩

lemma baseChart_exists (l : Legs) : Nonempty (BaseChart l) := by
  have z : ((0:ℝ)/8)^2 = 0 := by norm_num
  have v := exists_planarChart 1 0 l (r := 1) (by constructor <;> norm_num) baseCharts ofReciprocal_zero
    (congrArg ofComplex (show (1+(0 : ℂ))^2 = 1 by norm_num)) rfl
    (by
      intro i; fin_cases i
      · exact z
      · exact zero_div _
      · exact z)
    baseCuff
  obtain ⟨c, h⟩ := v (by
    intro i d hd θ
    fin_cases i
    · exact ofReciprocal_eq_ofComplex_inv (squaredRadiusCoord d θ) (squaredRadiusCoord_ne hd.1 θ)
    · rfl
    · rfl)
  exact ⟨⟨c, by simpa only [one_mul] using h⟩⟩

end Decomposition.Seams.CableCover

end

end OAI.Geometry.ExoticSphere

/-!
## Odd phase on the punctured w-plane

Direction flattened to constants near ±1.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Seams.CableCover
open Set Function Filter _root_.Topology
open Manifold.Gluing
open Decomposition Pages.PlanarCurves

open Skein.FramedFamily Manifold.PlanarIsotopy
open Manifold.Surface (smoothCircle smoothPlane)
open scoped ContDiff

private def cutoff (z : ℂ) :=
  Real.smoothTransition (2-16*‖z-1‖^2)

private lemma cutoff_inner {z} (hz : ‖z-1‖ ≤ 1/4) :
    cutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg (z-1)])

private lemma cutoff_outer {z} (hz : 1/2 ≤ ‖z-1‖) :
    cutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

private lemma cutoff_opp {z} (hz : ‖z-1‖ ≤ 1/2) :
    cutoff (-z) = 0 := by
  apply cutoff_outer
  have h := norm_add_le (z-1) (-z-1)
  rw [show z-1+(-z-1) = -2 by ring] at h
  norm_num at h
  linarith

private def flattenNearPunctures (z : ℂ) :=
  z - cutoff z • (z-1) + cutoff (-z) • (-z-1)

private lemma flattenNearPunctures_neg (z) :
    flattenNearPunctures (-z) = -flattenNearPunctures z := by
  simp only [flattenNearPunctures, neg_neg]
  ring

private lemma flattenNearPunctures_near {z} (hz : ‖z-1‖ ≤ 1/4) : flattenNearPunctures z = 1 := by
  rw [flattenNearPunctures, cutoff_inner hz, cutoff_opp (by linarith), zero_smul, one_smul]
  abel

private lemma flattenNearPunctures_out {z} (h : 1/2 ≤ ‖z-1‖) (k : 1/2 ≤ ‖-z-1‖) :
    flattenNearPunctures z = z := by
  rw [flattenNearPunctures, cutoff_outer h, cutoff_outer k]
  simp

private lemma flattenNearPunctures_far {z} (hz : ‖z‖ ≤ 1/2 ∨ 2 ≤ ‖z‖) :
    flattenNearPunctures z = z := by
  have h (u : ℂ) (e : ‖u‖ = ‖z‖) : 1/2 ≤ ‖u-1‖ := by
    have k := abs_le.mp (abs_norm_sub_norm_le u 1)
    rw [norm_one, e] at k
    rcases hz with h|h <;> linarith [k.1,k.2]
  exact flattenNearPunctures_out (h z rfl) (h _ (norm_neg _))

private lemma flattenNearPunctures_nonzero {z} (hne : z ≠ 0) :
    flattenNearPunctures z ≠ 0 := by
  have h (u) (hu : ‖u-1‖ ≤ 1/2) : flattenNearPunctures u ≠ 0 := by
    have lo : 0 ≤ cutoff u := Real.smoothTransition.nonneg _
    have hi : cutoff u ≤ 1 := Real.smoothTransition.le_one _
    have k : ‖flattenNearPunctures u-1‖ ≤ 1/2 := by
      rw [flattenNearPunctures, cutoff_opp hu, zero_smul, add_zero, sub_right_comm,
        show u-1-cutoff u • (u-1) = (1-cutoff u) • (u-1) by rw [sub_smul,one_smul],
         norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1-cutoff u)]
      nlinarith [norm_nonneg (u-1)]
    intro e
    rw [e] at k
    norm_num at k
  rcases le_total ‖z-1‖ (1/2) with l|l
  · exact h z l
  rcases le_total ‖-z-1‖ (1/2) with k|k
  · simpa [flattenNearPunctures_neg] using h _ k
  rwa [flattenNearPunctures_out l k]

def phase (z : ℂ) : Circle := polarAngle (flattenNearPunctures z)

lemma phase_smooth {z} (h : z ≠ 0) :
    SmoothAt smoothPlane smoothCircle phase z := by
  have k : ContDiff ℝ ∞ flattenNearPunctures := by
    unfold flattenNearPunctures cutoff
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      show Complex.re = Complex.reCLM by rfl,
      show Complex.im = Complex.imCLM by rfl]
    fun_prop
  exact (smoothAt_polarAngle (flattenNearPunctures_nonzero h)).comp
    (smoothAt_of_global k.contMDiff z)

lemma phase_neg {z} (h : z ≠ 0) :
    phase (-z) = -phase z := by
  unfold phase
  rw [flattenNearPunctures_neg,
    show -flattenNearPunctures z = polarPoint (-polarAngle
        (flattenNearPunctures z)) ‖flattenNearPunctures z‖ from
      (congrArg Neg.neg (polarPoint_polarAngle _)).symm.trans (smul_neg ..).symm,
    polarAngle_polarPoint _ (norm_pos_iff.mpr (flattenNearPunctures_nonzero h))]

lemma phase_radialCoord {d} (hd : d ∈ span) (θ) :
    phase (radialCoord d θ) = θ := by
  rw [phase, flattenNearPunctures_far (.inl ((radialCoord_le hd θ).trans (by norm_num)))]
  exact polarAngle_polarPoint θ (div_pos hd.1 (by norm_num : (0 : ℝ) < 8))

lemma phase_plus {d} (hd : d ∈ span) (θ) :
    phase (1+radialCoord d θ) = 1 := by
  rw [phase, flattenNearPunctures_near]
  · exact (congrArg polarAngle (polarPoint_one 1)).symm.trans (polarAngle_polarPoint 1 zero_lt_one)
  · rw [add_sub_cancel_left]
    exact (radialCoord_le hd θ).trans (by norm_num)

lemma phase_inv {d} (hd : d ∈ span) (θ) :
    phase (radialCoord d θ)⁻¹ = θ⁻¹ := by
  have p := div_pos hd.1 (by norm_num : (0 : ℝ) < 8)
  have h : 2 ≤ ‖(radialCoord d θ)⁻¹‖ := by
    rw [norm_inv, radialCoord_norm hd.1.le, le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) p]
    linarith [hd.2]
  rw [phase, flattenNearPunctures_far (.inr h),
    show (radialCoord d θ)⁻¹ = polarPoint θ⁻¹ (d/8)⁻¹ by
      rw [radialCoord, polarPoint, Circle.coe_inv, Complex.real_smul, Complex.real_smul,
        Complex.ofReal_inv, mul_inv],
    polarAngle_polarPoint _ (inv_pos.mpr p)]

end Decomposition.Seams.CableCover

end

end OAI.Geometry.ExoticSphere
