import OAI.Geometry.Skein.FramedSubmanifold

/-!
A normal coordinate determines a circle-valued direction off a framed sheet. Opposite framings on
two points of a disk yield a phase equal to one near the boundary.
-/

/-! ## Normal phases -/

namespace OAI.Geometry.Skein.SeparatingCut.Phases

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

abbrev inPlane : Euclidean 2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- Phase of the normal displacement. -/
def unitDirection (x : Euclidean 2) : Circle :=
  if h : x = 0 then 1 else ⟨‖x‖⁻¹ • inPlane x, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, inPlane.norm_map, norm_inv, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

@[simp] lemma unitDirection_zero : unitDirection 0 = 1 := by simp [unitDirection]

lemma coe_unitDirection {x} (h : x ≠ 0) : (unitDirection x : ℂ) = ‖x‖⁻¹ • inPlane x := by
  simp [unitDirection, h]

lemma unitDirection_pull (x) : ‖x‖ • (unitDirection x : ℂ) = inPlane x := by
  by_cases h : x = 0
  · simp [h]
  rw [coe_unitDirection h]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

lemma contAt_unitDirection {x} (h : x ≠ 0) : ContinuousAt unitDirection x := by
  refine (Topology.IsInducing.mk (f := ((↑) : Circle → ℂ)) rfl).continuousAt_iff.mpr ?_
  refine ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h)).smul
    inPlane.continuous.continuousAt).congr ?_
  filter_upwards [isOpen_ne.mem_nhds h] with y hy using (coe_unitDirection hy).symm

lemma unitDirection_le (x y) :
    ‖y‖ * dist (unitDirection x / unitDirection y) 1 ≤ 2 * ‖x - y‖ := by
  have e :
      dist (unitDirection x / unitDirection y) 1 = ‖(unitDirection x : ℂ) - unitDirection y‖ := by
    change dist (_ : ℂ) _ = _
    rw [Circle.coe_div, Circle.coe_one, dist_eq_norm, div_sub_one (Circle.coe_ne_zero _),
      norm_div, Circle.norm_coe, div_one]
  let u : ℂ := unitDirection x
  calc
    ‖y‖ * dist (unitDirection x / unitDirection y) 1 = ‖‖y‖ • ((unitDirection x : ℂ) - unitDirection y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg y), e]
    _ = ‖(‖y‖ - ‖x‖) • u + inPlane (x - y)‖ := by
      rw [smul_sub, unitDirection_pull y, sub_smul, show ‖x‖ • u = _ from unitDirection_pull x,
        map_sub, sub_add_sub_cancel]
    _ ≤ ‖(‖y‖ - ‖x‖) • u‖ + ‖inPlane (x - y)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, show ‖u‖ = 1 from Circle.norm_coe _, mul_one,
        inPlane.norm_map, abs_sub_comm]
      linarith [abs_norm_sub_norm_le x y]

lemma unitDirection_near {ε : ℝ} (p : 0 < ε) {x y} (h : ‖x - y‖ ≤ ε * ‖y‖) :
    dist (unitDirection x / unitDirection y) 1 ≤ 2 * ε := by
  by_cases z : y = 0
  · subst y
    simp only [norm_zero, mul_zero, sub_zero, norm_le_zero_iff] at h
    simpa [h] using show 0 ≤ 2 * ε by linarith
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr z)
  rw [mul_left_comm, mul_comm ‖y‖ ε]
  exact (unitDirection_le x y).trans (by gcongr)

end

end OAI.Geometry.Skein.SeparatingCut.Phases

/-! ## Comparing normal coordinates -/

namespace OAI.Geometry.Skein.SeparatingCut.Phases

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {d : ℕ} {p : FramedSubmanifold E M d} {R : Set M} {x : M} {n : M → Euclidean 2}

/-- Test for a function n at a sheet point x. By extension, including its tangent map on **all**
ambient tangent vectors at x, even at a boundary point. -/
structure Contact (p : FramedSubmanifold E M d) (R : Set M) (x : M) (n : M → Euclidean 2) :
    Prop where
  smooth : ContMDiffAt 𝓘(ℝ, E) (𝓡 2) ∞ n x
  tangent : mfderiv 𝓘(ℝ, E) (𝓡 2) n x = p.frame x
  vanish : ∀ᶠ y in 𝓝[R] x, y ∈ p.support → n y = 0

abbrev Normal (p : FramedSubmanifold E M d) := Contact p univ

lemma Contact.zero (h : Contact p R x n)
    (a : x ∈ R) (b : x ∈ p.support) : n x = 0 :=
  mem_of_mem_nhdsWithin a h.vanish b

lemma Contact.mono {R' : Set M} (s : R ⊆ R') (h : Contact p R' x n) : Contact p R x n where
  smooth := h.smooth
  tangent := h.tangent
  vanish := h.vanish.filter_mono (nhdsWithin_mono _ s)

lemma Contact.change {p' : FramedSubmanifold E M d}
    (h : Contact p R x n)
    (a : x ∈ R) (e : EqOn p.frame p'.frame R) : Contact p' R x n where
  smooth := h.smooth
  tangent := h.tangent.trans (e a)
  vanish := by
    filter_upwards [h.vanish, self_mem_nhdsWithin] with y hy g
    rwa [← p'.frame_ne, ← e g, p.frame_ne]

/-- Ratio comparison at x in support in R. -/
def NormalCompatibleAt (p : FramedSubmanifold E M d) (R : Set M) (x : M) : Prop :=
  ∀ ⦃n m⦄, Contact p R x n → Contact p R x m →
    ContinuousWithinAt ((unitDirection ∘ n) / (unitDirection ∘ m)) R x

/-- Region allows comparison all the way to its boundary. -/
def NormalCompatible (p : FramedSubmanifold E M d) (R : Set M) : Prop :=
  ∀ ⦃x⦄, x ∈ R → x ∈ p.support → NormalCompatibleAt p R x

section Chart
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  (c : Manifold.SmoothPartialEquiv E (A × Euclidean 2) M (A × Euclidean 2))

def flatBase (u : A × Euclidean 2) : A × Euclidean 2 := (u.1, 0)

abbrev projection : M → M := c.symm ∘ flatBase ∘ c

omit [NormedSpace ℝ A] in
lemma cont_flatBase {u : A × Euclidean 2} (z : u.2 = 0) :
    Tendsto flatBase (𝓝 u) (𝓝 u) := by
  have h : ContinuousAt flatBase u :=
    continuous_fst.continuousAt.prodMk_nhds continuous_const.continuousAt
  change Tendsto flatBase _ (𝓝 (flatBase u)) at h
  rwa [show flatBase u = u from Prod.ext rfl z.symm] at h

lemma cont_projection (s : x ∈ c.source) (z : (c x).2 = 0) :
    Tendsto (projection c) (𝓝 x) (𝓝 x) := by
  have g := (c.symm.continuousAt (c.mem_target s)).tendsto.comp
    ((cont_flatBase z).comp (c.continuousAt s).tendsto)
  rwa [c.symm_apply_apply s] at g

lemma projection_coords (s : x ∈ c.source) (z : (c x).2 = 0) :
    ∀ᶠ y in 𝓝 x, c (projection c y) = ((c y).1, 0) :=
  ((cont_flatBase z).comp (c.continuousAt s)).eventually (c.comp_symm_eventuallyEq_id
      (c.mem_target s))

-- Assumptions on c used locally around x.
variable (s : x ∈ c.source) (z : (c x).2 = 0)
  (adapt : p.frame x = (ContinuousLinearMap.snd ℝ A (Euclidean 2)).comp (c.tangent x))
  (maps : ∀ᶠ y in 𝓝[R] x, projection c y ∈ R ∩ p.support)

include s adapt in
lemma read_normal (h : Contact p R x n) :
    HasStrictFDerivAt (n ∘ c.symm) (ContinuousLinearMap.snd ℝ A (Euclidean 2)) (c x) := by

  have hp := c.mem_target s
  have hh : ContDiffAt ℝ ∞ (n ∘ c.symm) (c x) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (show ContMDiffAt _ _ ∞ n (c.symm (c x)) by
      rw [c.symm_apply_apply s]; exact h.smooth).comp _ (c.symm.contMDiffAt hp)
  have h1 : MDifferentiableAt 𝓘(ℝ, E) (𝓡 2) n (c.symm (c x)) := by
    rw [c.symm_apply_apply s]; exact h.smooth.mdifferentiableAt (by simp)
  have e := mfderiv_comp _ h1 (c.symm.mdifferentiableAt (by simp) hp)
  rw [c.symm_apply_apply s, h.tangent, adapt, mfderiv_eq_fderiv] at e
  let D := ContinuousLinearMap.snd ℝ A (Euclidean 2)
  change fderiv ℝ _ _ = D.comp ((c.tangent x).comp (c.symm.tangent (c x))) at e
  rw [c.tangent_comp_symm s,
    ContinuousLinearMap.comp_id] at e
  change HasStrictFDerivAt _ D _
  rw [← e]
  exact hh.hasStrictFDerivAt (by simp)

include s z adapt maps in
lemma close_normal (h : Contact p R x n)
    {r : ℝ} (g : 0 < r) :
    ∀ᶠ y in 𝓝[R] x, ‖n y - (c y).2‖ ≤ r * ‖(c y).2‖ := by
  have v : ∀ᶠ y in 𝓝[R] x, n (projection c y) = 0 :=
    ((tendsto_nhdsWithin_iff.mpr
      ⟨(cont_projection c s z).mono_left nhdsWithin_le_nhds, maps.mono fun _ hy => hy.1⟩).eventually
        h.vanish).mp (maps.mono fun _ hy g => g hy.2)
  have t : Tendsto (fun y => (c y, flatBase (c y))) (𝓝[R] x) (𝓝 (c x, c x)) :=
    ((c.continuousAt s).tendsto.prodMk_nhds ((cont_flatBase z).comp (c.continuousAt s))).mono_left nhdsWithin_le_nhds
  filter_upwards [t.eventually ((read_normal c s adapt h).isLittleO.def g), v,
    mem_nhdsWithin_of_mem_nhds (c.symm_comp_eventuallyEq_id s)] with y hy vy ly
  change ‖n (c.symm (c y)) - n (projection c y) - ((c y).2 - 0)‖ ≤
      r * ‖c y - ((c y).1, 0)‖ at hy
  rw [vy, show c.symm (c y) = y from ly] at hy
  simpa [Prod.norm_def] using hy

include s z adapt maps
lemma unitDirection_cont (h : Contact p R x n) (h0 : n x = 0) :
    ContinuousWithinAt ((unitDirection ∘ n) / (unitDirection ∘ Prod.snd ∘ c)) R x := by
  change Tendsto ((unitDirection ∘ n) / (unitDirection ∘ Prod.snd ∘ c)) _
    (𝓝 (unitDirection (n x) / unitDirection (c x).2))
  rw [z, h0, div_self', Metric.tendsto_nhds]
  intro ε he
  have b : 0 < ε / 3 := by linarith
  exact (close_normal c s z adapt maps h b).mono fun y hy =>
    (unitDirection_near b hy).trans_lt (by linarith)

lemma normalCompatibleAt_of_chart (a : x ∈ R) (b : x ∈ p.support) : NormalCompatibleAt p R x := by
  intro n m h g
  have w := (unitDirection_cont c s z adapt maps h (h.zero a b)).div'
    (unitDirection_cont c s z adapt maps g (g.zero a b))
  rwa [div_div_div_cancel_right] at w

end Chart

lemma normalCompatibleAt_interior (b : x ∈ p.support) (a : R ∈ 𝓝 x) :
    NormalCompatibleAt p R x := by
  obtain ⟨c, s, h⟩ := p.exists_flattening_chart x b
  have z := (h _ s).1.mpr b
  refine normalCompatibleAt_of_chart c s z ((h _ s).2 b) ?_ (mem_of_mem_nhds a) b
  apply mem_nhdsWithin_of_mem_nhds
  have g := (cont_projection c s z).eventually
    (inter_mem a (c.open_source.mem_nhds s))
  filter_upwards [g, projection_coords c s z] with y hy ey
  exact ⟨hy.1, (h _ hy.2).1.mp (congrArg Prod.snd ey)⟩

lemma ambient_ratio (b : x ∈ p.support) {m}
    (h : Normal p x n) (g : Normal p x m) (R : Set M) :
    ContinuousWithinAt ((unitDirection ∘ n) / (unitDirection ∘ m)) R x :=
  (normalCompatibleAt_interior b univ_mem (R := univ) h g).mono (subset_univ _)

-- Select normals from chart on entire chart source.
variable (c : Manifold.SmoothPartialEquiv E (SliceModel d) M (SliceModel d))

def normalProjection : M → Euclidean 2 := Prod.snd ∘ c

/-- Normal read by the chart. -/
lemma from_chart
    (a : ∀ y ∈ c.source, ((c y).2 = 0 ↔ y ∈ p.support) ∧
      (y ∈ p.support → p.frame y = (Skein.normalProjection d).comp (c.tangent y)))
    (s : x ∈ c.source) (b : x ∈ p.support) :
    Normal p x (Phases.normalProjection c) where
  smooth := contDiff_snd.contMDiff.contMDiffAt.comp x (c.contMDiffAt s)
  tangent := by
    unfold Phases.normalProjection
    let D := Skein.normalProjection d
    change mfderiv _ _ (D ∘ c) _ = _
    rw [mfderiv_comp _ (D.contMDiff.mdifferentiable (n := ∞) (by simp) _) (c.mdifferentiableAt (by simp) s),
      mfderiv_eq_fderiv, D.hasFDerivAt.fderiv]
    exact ((a _ s).2 b).symm
  vanish := mem_nhdsWithin_of_mem_nhds
    ((eventually_mem_nhds_iff.mpr (c.open_source.mem_nhds s)).mono fun y hy => (a y (mem_of_mem_nhds hy)).1.mpr)

lemma some_normal (b : x ∈ p.support) : ∃ m, Normal p x m := by
  obtain ⟨c, s, h⟩ := p.exists_flattening_chart x b
  exact ⟨_, from_chart c h s b⟩

end

end OAI.Geometry.Skein.SeparatingCut.Phases

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace OppositeFramings
open Phases
open scoped ComplexConjugate

abbrev MatrixR := Euclidean 2 ≃L[ℝ] Euclidean 2

def conjugateMap (D : MatrixR) : ℂ →ₗ[ℝ] ℂ :=
  let E := inPlane.toLinearEquiv
  E.toLinearMap.comp ((D.toLinearEquiv.toLinearMap).comp E.symm.toLinearMap)

def scaledConj (u : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  ((LinearMap.mul ℝ ℂ) u).comp Complex.conjAe.toLinearEquiv.toLinearMap

lemma scaledConj_apply (u z : ℂ) : scaledConj u z = u * conj z := rfl

variable (D : MatrixR)

@[simp] lemma conjugateMap_apply (z : ℂ) :
    conjugateMap D z = inPlane (D (inPlane.symm z)) := rfl

lemma conjugateMap_det : (conjugateMap D).det = D.toContinuousLinearMap.det :=
  LinearMap.det_conj ..

abbrev firstColumn := conjugateMap D 1

def interpolate (r : ℝ) : ℂ →ₗ[ℝ] ℂ :=
  r • conjugateMap D + (1-r) • scaledConj (firstColumn D)

lemma det (a : ℂ →ₗ[ℝ] ℂ) :
    a.det = (a 1).re * (a .I).im - (a .I).re * (a 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma firstColumn_ne : firstColumn D ≠ 0 := by
  rw [firstColumn, conjugateMap_apply, map_ne_zero_iff _ inPlane.injective,
      map_ne_zero_iff _ D.injective,
    map_ne_zero_iff _ inPlane.symm.injective]
  exact one_ne_zero

lemma det_interpolate (r : ℝ) :
    (interpolate D r).det =
      r * D.toContinuousLinearMap.det + (1-r) * (-Complex.normSq (firstColumn D)) := by
  rw [← conjugateMap_det, det, det]
  unfold interpolate firstColumn
  simp only [LinearMap.add_apply, LinearMap.smul_apply, scaledConj_apply,
    Complex.normSq_apply, map_one, mul_one, Complex.conj_I,
    mul_neg, Complex.add_im, Complex.neg_im, Complex.add_re, Complex.neg_re,
    Complex.smul_im, Complex.smul_re, Complex.mul_I_re, Complex.mul_I_im, smul_eq_mul]
  ring

variable {D} (h : D.toContinuousLinearMap.det < 0)

include h in
lemma interpolate_nonzero {r} (a : r ∈ Icc (0 : ℝ) 1)
    {w} (hw : w ≠ 0) : interpolate D r w ≠ 0 := by
  have v := Complex.normSq_pos.mpr (firstColumn_ne D)
  have b : (interpolate D r).det < 0 := by
    rw [det_interpolate D]
    rcases a.1.eq_or_lt with e|e
    · subst r; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr a.2) v.le]
  simpa only [LinearMap.equivOfIsUnitDet_apply] using (LinearEquiv.map_ne_zero_iff
    (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr b.ne))).mpr hw

variable (D)

def unitColumn : Circle := unitDirection (inPlane.symm (firstColumn D))

def interpolatePlane (r : ℝ) (x : Euclidean 2) := inPlane.symm (interpolate D r (inPlane x))

lemma interpolatePlane_one x : interpolatePlane D 1 x = D x := by
  rw [interpolatePlane, interpolate, one_smul, sub_self, zero_smul, add_zero, conjugateMap_apply]
  rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

lemma interpolatePlane_cont :
    Continuous (fun p : ℝ × Euclidean 2 => interpolatePlane D p.1 p.2) := by
  have g (f : ℂ →ₗ[ℝ] ℂ) :=
    f.continuous_of_finiteDimensional.comp
      (inPlane.continuous.comp (continuous_snd (X := ℝ)))
  exact inPlane.symm.continuous.comp
    ((continuous_fst.smul (g (conjugateMap D))).add
      ((continuous_const.sub continuous_fst).smul (g (scaledConj (firstColumn D)))))

include h in
lemma interpolatePlane_ne {r x} (a : r ∈ Icc (0 : ℝ) 1) (e : x ≠ 0) : interpolatePlane D r x ≠ 0 :=
  (map_ne_zero_iff _ inPlane.symm.injective).2 <| interpolate_nonzero h a <|
    (map_ne_zero_iff _ inPlane.injective).2 e

lemma cancel {x} (e : x ≠ 0) :
    unitDirection x * unitDirection (interpolatePlane D 0 x) = unitColumn D := by
  let u := firstColumn D
  have z : inPlane x ≠ 0 := (map_ne_zero_iff _ inPlane.injective).2 e
  have f : inPlane (interpolatePlane D 0 x) = u * conj (inPlane x) := by
    rw [interpolatePlane, inPlane.apply_symm_apply, interpolate, zero_smul, zero_add, sub_zero,
        one_smul,
      scaledConj_apply]
  have j : interpolatePlane D 0 x ≠ 0 := by
    rw [← map_ne_zero_iff _ inPlane.injective, f]
    exact mul_ne_zero (firstColumn_ne D) (map_ne_zero (conj : ℂ →+* ℂ) |>.2 z)
  have k := (map_ne_zero_iff _ inPlane.symm.injective).2 (firstColumn_ne D)
  apply Subtype.ext
  rw [Circle.coe_mul, coe_unitDirection e, coe_unitDirection j]
  change _ = (unitDirection (inPlane.symm (firstColumn D)) : ℂ)
  rw [coe_unitDirection k, inPlane.apply_symm_apply, inPlane.symm.norm_map,
    ← inPlane.norm_map x, ← inPlane.norm_map (interpolatePlane D 0 x),
    f, norm_mul, Complex.norm_conj, mul_inv]
  generalize inPlane x = w at *
  calc
    _ = (‖w‖⁻¹ * (‖u‖⁻¹ * ‖w‖⁻¹)) • (u * (w * conj w)) := by
      simp only [Complex.real_smul, Complex.ofReal_mul]
      ring
    _ = ‖u‖⁻¹ • u := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.real_smul, Complex.real_smul]
      have a : (↑‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr z
      push_cast
      field_simp

end OppositeFramings

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Phase for two reversely framed points in a disk -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace OppositeFramings
open Phases

abbrev outRadius : ℝ := 4/5

abbrev inRadius : ℝ := 3/5

def cutoff (x : Euclidean 2) : ℝ := max 0 (min 1 (4 - 5*‖x‖))

lemma cutoff_in {x} (a : ‖x‖ ≤ inRadius) : cutoff x = 1 := by
  unfold inRadius at a
  rw [cutoff, min_eq_left (by linarith : 1 ≤ 4 - 5*‖x‖), max_eq_right zero_le_one]

lemma cutoff_out {x} (a : outRadius ≤ ‖x‖) : cutoff x = 0 := by
  unfold outRadius at a
  rw [cutoff, max_eq_left (le_trans (min_le_right ..) (by linarith))]

lemma cutoff_bound (x) : cutoff x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

@[fun_prop]
lemma continuous_cutoff : Continuous cutoff := by unfold cutoff; fun_prop

variable (D : MatrixR)

def ccw (a x : Euclidean 2) := x - cutoff x • a

def cw (b x : Euclidean 2) := interpolatePlane D (cutoff x) (ccw b x)

def pairPhase (a b x : Euclidean 2) : Circle :=
  unitDirection (ccw a x) * unitDirection (cw D b x) / unitColumn D

lemma continuous_ccw (a) : Continuous (ccw a) :=
  continuous_id.sub (continuous_cutoff.smul continuous_const)

lemma continuous_cw (b) : Continuous (cw D b) :=
by
  change Continuous ((fun p : ℝ × Euclidean 2 => interpolatePlane D p.1 p.2) ∘
    fun x => (cutoff x, ccw b x))
  exact (interpolatePlane_cont D).comp (continuous_cutoff.prodMk (continuous_ccw b))

lemma ccw_ne {x a} (g : ‖a‖ < inRadius) (e : x ≠ a) : ccw a x ≠ 0 := by
  intro y
  have h : ‖x‖ ≤ ‖a‖ := by
    calc
      _ = ‖cutoff x • a‖ := congrArg _ (sub_eq_zero.mp y)
      _ = cutoff x * ‖a‖ := by rw [norm_smul,Real.norm_of_nonneg (cutoff_bound x).1]
      _ ≤ ‖a‖ := mul_le_of_le_one_left (by positivity) (cutoff_bound x).2
  unfold ccw at y
  rw [cutoff_in (h.trans g.le), one_smul] at y
  exact e (sub_eq_zero.mp y)

lemma continuous_left {x a} (g : ‖a‖ < inRadius) (e : x ≠ a) :
    ContinuousAt (unitDirection ∘ ccw a) x :=
  (contAt_unitDirection (ccw_ne g e)).comp (continuous_ccw _).continuousAt

lemma pairPhase_eq {x a b} (h : outRadius ≤ ‖x‖) : pairPhase D a b x = 1 := by
  have e : x ≠ 0 := by
    have g := lt_of_lt_of_le (by norm_num [outRadius] : 0 < outRadius) h
    exact norm_pos_iff.mp g
  simp only [pairPhase, cw, ccw, cutoff_out h, zero_smul, sub_zero, cancel D e, div_self']

variable {D} (g : D.toContinuousLinearMap.det < 0)

include g in
lemma continuous_right {x b} (h : ‖b‖ < inRadius) (e : x ≠ b) :
    ContinuousAt (unitDirection ∘ cw D b) x :=
  (contAt_unitDirection (interpolatePlane_ne _ g (cutoff_bound x) (ccw_ne h e))).comp
    (f := cw D b) (continuous_cw ..).continuousAt

variable {a b x : Euclidean 2} (l : ‖a‖ < inRadius) (r : ‖b‖ < inRadius)

include g l r in
lemma continuous_pairPhase (p : x ≠ a) (n : x ≠ b) :
    ContinuousAt (pairPhase D a b) x :=
  ((continuous_left l p).mul (continuous_right g r n)).div' continuousAt_const

include g l r in
lemma continuous_pos (e : a ≠ b) :
    ContinuousAt (pairPhase D a b / fun x => unitDirection (x-a)) a := by
  refine ((continuous_right g r e).div' (continuousAt_const (y := unitColumn D))).congr ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds l)]
    with u hu
  change unitDirection (cw D b u) / _ = pairPhase _ _ _ _ / unitDirection (u-a)
  unfold pairPhase ccw
  rw [cutoff_in hu.le, one_smul, div_right_comm, mul_div_cancel_left]

include l r in
lemma continuous_neg (D : MatrixR) (e : a ≠ b) :
    ContinuousAt (pairPhase D a b / fun x => unitDirection (D (x-b))) b := by
  refine ((continuous_left l e.symm).div' (continuousAt_const (y := unitColumn D))).congr ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds r)]
    with u hu
  change unitDirection (ccw a u) / _ = pairPhase _ _ _ _ / unitDirection (D (u-b))
  unfold pairPhase cw
  rw [cutoff_in hu.le, interpolatePlane_one, div_right_comm]
  unfold ccw
  rw [cutoff_in hu.le, one_smul, one_smul, mul_div_cancel_right]

end OppositeFramings

end

end OAI.Geometry.Skein.SeparatingCut
