import OAI.Geometry.Skein.SeparatingCut.AmbientIsotopy

/-!
An isotopy contracts convex fibers in a framed torus tube while fixing the torus coordinates.
-/

/-! ## Squeezing over Tor, in a common product chart -/

namespace OAI.Geometry.Skein.NestedTubes.FiberContraction

open Function Filter Set Manifold.PartialDiffeomorph _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Skein SeparatingCut
noncomputable section

abbrev Fiber := Euclidean 2

-- a strictly positive factor no more than 1, and smoothing of such.
structure Scale where
  ratio : ℝ
  pos : 0 < ratio
  le_one : ratio ≤ 1

variable (g : Scale) (o : Fiber) (t : ℝ)
local notation "α" => Real.smoothTransition

def factor := 1 + (g.ratio-1)*(α t)

@[simp] theorem factor_zero : factor g 0 = 1 := by rw [factor, Real.smoothTransition.zero]; ring

@[simp] theorem factor_one : factor g 1 = g.ratio := by rw [factor, Real.smoothTransition.one]; ring

private lemma factor_bounds : 0 < factor g t ∧ factor g t ≤ 1 := by
  have a := Real.smoothTransition.nonneg t
  have b := Real.smoothTransition.le_one t
  have d := g.le_one; unfold factor
  constructor <;> nlinarith [g.pos]

private lemma contDiff_factor : ContDiff ℝ ∞ (factor g) :=
  contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)

def dilate (r : ℝ) (o x : Fiber) := o + r • (x - o)

theorem exists_dilate_subset (K U : Set Fiber) (c : IsCompact K) (h : U∈𝓝 o) :
    ∃ g : Scale, dilate g.ratio o '' K ⊆ U := by
  have u : Continuous (fun p : ℝ × Fiber => dilate p.1 o p.2) := by unfold dilate; fun_prop
  obtain ⟨V, v, a, b⟩ := mem_nhds_iff.mp h
  have w : {0} ×ˢ K ⊆ (fun p : ℝ × Fiber => dilate p.1 o p.2) ⁻¹' V := by
    rintro ⟨x, y⟩ ⟨(e : x = 0), _⟩; simpa only [mem_preimage, e, dilate, zero_smul, add_zero] using b
  obtain ⟨S, Z, u', _, q, i, f⟩ := generalized_tube_lemma isCompact_singleton c (a.preimage u) w
  obtain ⟨r, j, k⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds u' (singleton_subset_iff.mp q))
  let x := min (r/2) 1
  have e : 0 < x := lt_min (half_pos j) one_pos
  have k' : x ∈ S := k (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact (Real.norm_eq_abs x) ▸ (abs_of_pos e).trans_lt ((min_le_left _ _).trans_lt (half_lt_self j))))
  exact ⟨⟨x, e, min_le_right ..⟩, image_subset_iff.mpr fun y hy => v
      (f (show (x, y) ∈ S ×ˢ Z from ⟨k', i hy⟩))⟩

local notation "k" => (factor g t)
private lemma inv_dilate (w : Fiber) : dilate ((factor g t)⁻¹) o (dilate k o w) = w := by
  simp [dilate, inv_smul_smul₀ (factor_bounds g t).1.ne']

private lemma dilate_inv (w : Fiber) : dilate k o (dilate ((factor g t)⁻¹) o w) = w := by
  simp [dilate, smul_inv_smul₀ (factor_bounds g t).1.ne']

local notation "μ" => 𝓘(ℝ,TubeModel)

def contract : TorusTube ≃ₘ⟮μ, μ⟯ TorusTube where
  toFun p := (p.1, dilate k o p.2)
  invFun p := (p.1, dilate ((factor g t)⁻¹) o p.2)
  left_inv x := Prod.ext rfl (inv_dilate g o t _)
  right_inv x := Prod.ext rfl (dilate_inv g o t _)
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod]; apply contMDiff_fst.prodMk
    exact (show ContDiff ℝ ∞ (dilate k o) from by unfold dilate; fun_prop).contMDiff.comp contMDiff_snd
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod]; apply contMDiff_fst.prodMk
    exact (show ContDiff ℝ ∞ (dilate ((factor g t)⁻¹) o) from by unfold dilate; fun_prop).contMDiff.comp contMDiff_snd

lemma contMDiff_contract :
    ContMDiff (TimeProductModel TubeModel) μ ∞ (fun p : ℝ × TorusTube => contract g o p.1 p.2) := by
  let f := fun p : ℝ × Fiber => dilate (factor g p.1) o p.2
  have u : ContDiff ℝ ∞ f := by
    have x := contDiff_factor g; unfold f dilate; fun_prop
  change ContMDiff ((modelWithCornersSelf ℝ ℝ).prod _) _ _ (fun p : ℝ ×
      TorusTube => (p.2.1, f (p.1, p.2.2)))
  rw [modelWithCornersSelf_prod (F := Fiber)]
  have p :
      ContMDiff ((modelWithCornersSelf ℝ ℝ).prod ((modelWithCornersSelf ℝ TorusModel).prod (𝓡 2)))
     (modelWithCornersSelf ℝ (ℝ × Fiber)) ∞ (fun p : ℝ× TorusTube => (p.1, p.2.2)) := by
    rw [← chartedSpaceSelf_prod, modelWithCornersSelf_prod (E := ℝ) (F := Fiber)]
    exact contMDiff_fst.prodMk contMDiff_snd.snd
  have q :
      ContMDiff ((modelWithCornersSelf ℝ ℝ).prod ((modelWithCornersSelf ℝ TorusModel).prod (𝓡 2)))
      (𝓡 2) ∞ (f ∘ (fun p : ℝ × TorusTube => (p.1, p.2.2))) := u.contMDiff.comp p
  exact contMDiff_snd.fst.prodMk q

def tube (U : Set Fiber) := (univ : Set Torus) ×ˢ U

@[simp] lemma contract_zero (x : TorusTube) : contract g o 0 x = x := by
  refine Prod.ext rfl ?_; change dilate _ _ _ = _; simp [dilate]

lemma contract_mem_tube {U : Set Fiber} (u : Convex ℝ U) (v : o ∈ U) (x : TorusTube)
    (h : x ∈ tube U) :
    contract g o t x ∈ tube U := by
  refine ⟨trivial, ?_⟩
  have e : 0 ≤ 1-k := sub_nonneg.mpr (factor_bounds g t).2
  have w : (1-k) • o+k • x.2 ∈ U := u v h.2 e (factor_bounds g t).1.le (by ring)
  change o + k • (x.2-o) ∈ U
  rw [smul_sub, ← add_sub_assoc]; rwa [sub_smul, one_smul, sub_add_eq_add_sub] at w

variable {S : Ambient} (c : Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube S.X)

def isotopy {U : Set Fiber} (p : tube U ⊆ c.source) (u : Convex ℝ U) (v : o ∈ U) (w : IsOpen U) :
    ChartFamily S TubeModel TorusTube (tube U) where
 chart t := (contract g o t).toPartialDiffeomorph.trans c
 subset_source t := fun x a => ⟨trivial, p (contract_mem_tube g o t u v x a)⟩
 isOpen := isOpen_univ.prod w
 smooth t x f := (c.contMDiffAt (p (contract_mem_tube g o t u v x f))).comp (t, x) (f := fun p : ℝ × TorusTube => contract g o p.1 p.2) (contMDiff_contract g o).contMDiffAt

end

end OAI.Geometry.Skein.NestedTubes.FiberContraction

/-! ## Log on the edge of the rectangle -/

namespace OAI.Geometry.Skein.NestedTubes.Boundary

open Function Set _root_.Topology TopologicalSpace Manifold.PartialDiffeomorph _root_.Manifold
open scoped ContDiff _root_.Topology _root_.Manifold Function
open Skein SeparatingCut

noncomputable section

lemma isPreconnected_rectangle (a b c d : ℝ) (h : a ≤ b) (g : c ≤ d) :
    IsPreconnected (Icc a b ×ˢ Icc c d \ (Ioo a b ×ˢ Ioo c d)) := by
  let A : Set (ℝ × ℝ) := {a} ×ˢ Icc c d
  let B : Set (ℝ × ℝ) := {b} ×ˢ Icc c d
  let C : Set (ℝ × ℝ) := Icc a b ×ˢ {c}
  let D : Set (ℝ × ℝ) := Icc a b ×ˢ {d}
  have v : Icc a b ×ˢ Icc c d \ (Ioo a b ×ˢ Ioo c d) = A ∪ C ∪ B ∪ D := by
    ext ⟨x, y⟩
    simp only [A, B, C, D, mem_sdiff, mem_union, mem_prod, mem_singleton_iff, mem_Icc, mem_Ioo]
    grind
  rw [v]
  refine (((isPreconnected_singleton (x := a)).prod (isPreconnected_Icc (a := c) (b := d))).union'
      ?_
    (isPreconnected_Icc.prod (isPreconnected_singleton (x := c))) |>.union' ?_
    (isPreconnected_singleton.prod isPreconnected_Icc) |>.union' ?_
    (isPreconnected_Icc.prod isPreconnected_singleton))
  · exact ⟨(a, c), ⟨rfl, le_rfl, g⟩, ⟨le_rfl, h⟩, rfl⟩
  · exact ⟨(b, c), Or.inr ⟨⟨h, le_rfl⟩, rfl⟩, rfl, le_rfl, g⟩
  exact ⟨(a, d), Or.inl (Or.inl ⟨rfl, g, le_rfl⟩), ⟨le_rfl, h⟩, rfl⟩

open FiberContraction

lemma isPreconnected_tube {S : Ambient} (χ : Manifold.SmoothPartialEquiv TubeModel AmbientSpace
      TorusTube S.X)
    (T : Euclidean 2 ≃ₜ ℝ×ℝ) (a b c d : ℝ) (h : a ≤ b) (g : c ≤ d)
    (p : tube (T ⁻¹' (Icc a b ×ˢ Icc c d)) ⊆ χ.source) :
    IsPreconnected (χ '' tube (T ⁻¹' (Icc a b ×ˢ Icc c d)) \
        (χ '' tube (T ⁻¹' (Ioo a b ×ˢ Ioo c d)))) := by
  let A := Icc a b ×ˢ Icc c d; let B := Ioo a b ×ˢ Ioo c d
  have t : tube (T ⁻¹' B) ⊆ tube (T ⁻¹' A) :=
    Set.prod_mono subset_rfl (Set.preimage_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have k : tube (T ⁻¹' A) \ tube (T ⁻¹' B) = tube (T ⁻¹' (A\B)) := by
    ext x
    simp only [tube, mem_sdiff, mem_prod, mem_univ, true_and, mem_preimage]
  suffices v : χ '' (tube (T ⁻¹' A) \ tube (T ⁻¹' B)) =
      χ '' tube (T ⁻¹' A) \ (χ '' tube (T ⁻¹' B)) by
    rw [← v]; apply IsPreconnected.image _ _ (χ.continuousOn.mono (sdiff_subset.trans p))
    rw [k]; apply isPreconnected_univ.prod
    rw [← T.image_symm]; exact (isPreconnected_rectangle a b c d h g).image T.symm T.symm.continuous.continuousOn
  ext x
  constructor
  · rintro ⟨y, i, rfl⟩; refine ⟨mem_image_of_mem _ i.1, ?_⟩; rintro ⟨z, j, e⟩
    exact i.2 (χ.injOn_source (p (t j)) (p i.1) e ▸ j)
  rintro ⟨⟨z, i, rfl⟩, j⟩; exact mem_image_of_mem _ ⟨i, fun u => j (mem_image_of_mem _ u)⟩

end

end OAI.Geometry.Skein.NestedTubes.Boundary
