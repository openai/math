import OAI.Geometry.ExoticSphere.Lattice.Pants

/-!
Squaring maps the four-holed sphere onto the base pair of pants. Two puncture centers indexed by
this cover and a third center stay separated and are constant along the base collars.
-/

/-! ## The two-sheeted cover of the base -/

namespace OAI.Geometry.ExoticSphere.Lattice.DoubleCover

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring
noncomputable section
abbrev portB : Fin 4 := 0

abbrev portPlus : Fin 4 := 1

abbrev portMinus : Fin 4 := 2

abbrev portA : Fin 4 := 3

abbrev diskB := halfRound (1/8) (by norm_num)

abbrev diskA := halfRound (1/4) (by norm_num)

private lemma disjoint_root_ends (H : DiskChart smoothStructure)
    (w : ∀ x ∈ range H.map, ∃ z : ℂ, ofComplex z = x ∧ 3/4 < ‖z‖ ∧ ‖z‖ < 5/4) :
    Disjoint (range (DoubleCover.diskB.affineChart 0).map) (range H.map) ∧
      Disjoint (range DoubleCover.diskA.infinityChart.map) (range H.map) := by
  constructor <;> apply disjoint_left.mpr
  · intro x h k; obtain ⟨z, rfl, P, _⟩ := w _ k; have I := (DoubleCover.diskB.mem_range_affineChart z 0).1 h; rw [sub_zero] at I
    exact not_lt_of_gt P (I.trans (by dsimp only [DoubleCover.diskB, halfRound, chartRadius]; norm_num))
  intro x h k
  obtain ⟨z, rfl, _, P⟩ := w _ k
  have bound : (5 : ℝ) / 4 < (DoubleCover.diskA.scale * DoubleCover.diskA.radius)⁻¹ := by
    dsimp only [DoubleCover.diskA, halfRound, chartRadius]
    norm_num
  exact lt_asymm P (bound.trans ((DoubleCover.diskA.mem_range_infinityChart z).1 h))

def fourHoledSphere : Manifold.Surface.DiskFamily smoothStructure (Fin 4) where
  chart := ![DoubleCover.diskB.affineChart 0, positiveRootChart, negativeRootChart, DoubleCover.diskA.infinityChart]
  pairwise_disjoint := by
    obtain ⟨p, q⟩ :=
      disjoint_root_ends positiveRootChart (fun x ⟨t, h⟩ => ⟨_, h, root_norm_bounds t⟩)
    obtain ⟨s, t⟩ := disjoint_root_ends negativeRootChart (fun x ⟨t, h⟩ =>
      ⟨-rootAtC t,h, by rw [norm_neg]; exact root_norm_bounds t⟩)
    have B := DoubleCover.diskB.disjoint_affine_infinity DoubleCover.diskA 0 (by dsimp only [DoubleCover.diskB, DoubleCover.diskA, halfRound, chartRadius]; norm_num)
    intro x y H; fin_cases x <;> fin_cases y <;> first
    | exact B | exact B.symm | exact disjoint_root_charts | exact disjoint_root_charts.symm
    | exact p | exact q | exact s | exact t | exact p.symm | exact q.symm | exact s.symm | exact t.symm | exact (H rfl).elim

lemma regular : Pants.HolomorphicCharts fourHoledSphere := by
  intro x; fin_cases x
  · exact DoubleCover.diskB.holomorphic_affineChart _
  · change IsLocalBiholomorph (ofComplex ∘ rootAtC); exact localBiholomorph_comp rootAtC_local localBiholomorph_ofComplex
  · change IsLocalBiholomorph (ofComplex ∘ (negatePlane ∘ rootAtC)); exact localBiholomorph_comp (localBiholomorph_comp rootAtC_local negatePlane.isLocalDiffeomorph) localBiholomorph_ofComplex
  exact DoubleCover.diskA.holomorphic_infinityChart

lemma preimage_diskC (x : ℂ) :
    ofComplex (square x) ∈ (diskC.affineChart 1).openImage ↔ ofComplex x ∈
      positiveRootChart.openImage ∨ ofComplex x ∈ negativeRootChart.openImage := by
  constructor
  · rintro ⟨t, E, e⟩
    have k : square x = square (rootAtC t) :=
      (isOpenEmbedding_ofComplex.injective e).symm.trans (root_sq t).symm
    rcases square_eq_iff.mp k with a|a
    · exact Or.inl ⟨t, E, congrArg ofComplex a.symm⟩
    exact Or.inr ⟨t, E, congrArg ofComplex a.symm⟩
  rintro (⟨v,k,e⟩|⟨v,k,e⟩)
  · exact ⟨v, k, congrArg ofComplex ((root_sq v).symm.trans (congrArg square
            (isOpenEmbedding_ofComplex.injective e)))⟩
  exact ⟨v, k, congrArg ofComplex ((root_sq v).symm.trans ((square_neg _).symm.trans
          (congrArg square (isOpenEmbedding_ofComplex.injective e))))⟩

lemma mem_iff_sq (x : ℂ) :
    ofComplex x ∈ fourHoledSphere.complement ↔ ofComplex (square x) ∈ pants.complement := by
  rw [mem_iff]
  have A : ofComplex x ∈ (fourHoledSphere.chart portB).openImage ↔ ‖square x‖ < 1/64 := Iff.trans
    (show _ from DoubleCover.diskB.mem_affine_openImage 0 x) (by rw [square, norm_pow, sub_zero]; change ‖x‖ < 1/8 ↔ _; constructor <;> intro h <;> nlinarith [norm_nonneg x])
  have D : ofComplex x ∈ (fourHoledSphere.chart portA).openImage ↔ 16 < ‖square x‖ := Iff.trans
    (show _ from DoubleCover.diskA.mem_infinity_openImage x) (by rw [square, norm_pow]; dsimp only [DoubleCover.diskA, halfRound]; norm_num; constructor <;> intro h <;> nlinarith [norm_nonneg x])
  have E :
      ‖square x-1‖ < 1/16 ↔ ofComplex x ∈ (fourHoledSphere.chart portPlus).openImage ∨ ofComplex x ∈
        (fourHoledSphere.chart portMinus).openImage :=
    (diskC.mem_affine_openImage 1 _).symm.trans (preimage_diskC x)
  constructor
  · intro H; have P (i) : ofComplex x ∉ (fourHoledSphere.chart i).openImage := fun k => H (mem_iUnion.2 ⟨_, k⟩)
    exact ⟨le_of_not_gt (P _ ∘ A.mpr), le_of_not_gt (P _ ∘ D.mpr),
        le_of_not_gt (fun h => E.mp h |>.elim (P _) (P _))⟩
  rintro ⟨L, M, U⟩ h; obtain ⟨i, k⟩ := mem_iUnion.1 h; fin_cases i
  · exact L.not_gt (A.mp k)
  · exact U.not_gt (E.mpr (Or.inl k))
  · exact U.not_gt (E.mpr (Or.inr k))
  exact M.not_gt (D.mp k)

lemma infinity_notMem : infty ∉ fourHoledSphere.complement :=
  fun e => e (mem_iUnion.2 ⟨portA, DoubleCover.diskA.infty_mem_openImage⟩)

def coverCoord (x : fourHoledSphere.complement) := fourHoledSphere.planeCoord x

def baseCoord (x : pants.complement) := pants.planeCoord x

lemma coverCoord_mem (x : fourHoledSphere.complement) :
    ofComplex (coverCoord x) ∈ fourHoledSphere.complement :=
  (fourHoledSphere.ofComplex_planeCoord DoubleCover.infinity_notMem x).symm ▸ x.2

lemma baseCoord_mem (x : pants.complement) : ofComplex (baseCoord x) ∈ pants.complement :=
  (pants.ofComplex_planeCoord Pants.infinity_notMem x).symm ▸ x.2

lemma baseCoord_ne_zero (x : pants.complement) : baseCoord x ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/64).trans_le ((mem_iff _).1 (baseCoord_mem x)).1)

lemma baseCoord_sub_one_ne_zero (x : pants.complement) : baseCoord x - 1 ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/16).trans_le ((mem_iff _).1 (baseCoord_mem x)).2.2)

lemma baseCoord_closedEmbedding : IsClosedEmbedding baseCoord :=
  pants.isClosedEmbedding_planeCoord Pants.infinity_notMem

lemma coverCoord_closedEmbedding : IsClosedEmbedding coverCoord :=
  fourHoledSphere.isClosedEmbedding_planeCoord DoubleCover.infinity_notMem

def project (x : fourHoledSphere.complement) : pants.complement :=
  ⟨ofComplex (square (coverCoord x)), (mem_iff_sq _).1 (coverCoord_mem x)⟩

lemma project_coord (x : fourHoledSphere.complement) :
    baseCoord (project x) = square (coverCoord x) :=
  affineCoord_ofComplex _

lemma coverCoord_ne_zero (x : fourHoledSphere.complement) : coverCoord x ≠ 0 :=
  fun e => baseCoord_ne_zero (project x) (by rw [project_coord, e]; simp [square])

lemma project_eq_iff (x y : fourHoledSphere.complement) :
    project x = project y ↔ coverCoord x = coverCoord y ∨ coverCoord x = -coverCoord y := by
  rw [← baseCoord_closedEmbedding.injective.eq_iff, project_coord, project_coord, square_eq_iff]

lemma exists_lift (x : pants.complement) (z : ℂ) (w : square z = baseCoord x) :
    ∃ v : fourHoledSphere.complement, coverCoord v = z ∧ project v = x := by
  have I : ofComplex z ∈ fourHoledSphere.complement := (mem_iff_sq z).2 (w.symm ▸ baseCoord_mem x)
  let v := Subtype.mk (ofComplex z) I; have k : coverCoord v = z := affineCoord_ofComplex z
  exact ⟨v, k, baseCoord_closedEmbedding.injective (by rw [project_coord, k, w])⟩

lemma exists_opposite (x : fourHoledSphere.complement) :
    ∃ v : fourHoledSphere.complement, coverCoord v = -coverCoord x ∧ project v = project x :=
  exists_lift _ _ ((square_neg _).trans (project_coord x).symm)

lemma project_surjective : Surjective project := by
  intro x; obtain ⟨v, _, hv⟩ := exists_lift x _ (square_sqrt (baseCoord x)); exact ⟨v, hv⟩

end

end OAI.Geometry.ExoticSphere.Lattice.DoubleCover

namespace OAI.Geometry.ExoticSphere.Lattice.DoubleCover

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring
noncomputable section

abbrev coverCollar (i : Fin 4) (u : Circle) (t : Half) :=
  fourHoledSphere.collaredSurface.collar.map ((i, u), t)

abbrev baseCollar (i : Fin 3) (u : Circle) (t : Half) :=
  pants.collaredSurface.collar.map ((i, u), t)

def radial (T : Manifold.Surface.CollarWidth) (c : ℝ) (u : Circle) (t : Half) :=
  c • T.outward (u, Band.pos t)

lemma radial_ne_zero (T : Manifold.Surface.CollarWidth) (c : ℝ) (h : 0 < c) (u t) :
    radial T c u t ≠ 0 :=
  smul_ne_zero h.ne'
  (logPolar_ne_zero _)

lemma norm_radial (T : Manifold.Surface.CollarWidth) (c : ℝ) (h : 0 < c) (u t) :
    ‖radial T c u t‖ = c*Real.exp (T.width*t.val) := by rw [radial,norm_smul,Real.norm_eq_abs,abs_of_pos h,T.norm_outward]; rfl

lemma radial_neg (T : Manifold.Surface.CollarWidth) (c : ℝ) (u t) :
    radial T c (-u) t = -(radial T c u t) := by
  simp [radial, CollarWidth.outward, logPolar]

private lemma zeroChart_apply (R : Pants.RoundDisk) (u t) :
    R.affineEquiv 0 (R.collarWidth.outward (u, Band.pos t)) = radial R.collarWidth R.scale u t :=
      zero_add _

private lemma infinityChart_apply (R : Pants.RoundDisk) (u t) :
    R.infinityChart.collar (u, Band.pos t) = ofComplex (radial R.collarWidth R.scale u t)⁻¹ := by
  change ofReciprocal (R.affineEquiv 0 (R.collarWidth.outward (u, Band.pos t))) = _
  rw [zeroChart_apply, ofReciprocal_eq_ofComplex_inv _ (radial_ne_zero R.collarWidth R.scale
        R.scale_pos u t)]

lemma coverCoord_B (u t) :
    coverCoord (coverCollar portB u t) = radial half DoubleCover.diskB.scale u t := by
  change affineCoord ((fourHoledSphere.collaredSurface.collar.map _).val) = _
  rw [DiskFamily.coe_collar]; change affineCoord (ofComplex (DoubleCover.diskB.affineEquiv 0 (half.outward (u, Band.pos t)))) = _; rw [affineCoord_ofComplex]; exact zeroChart_apply ..

lemma coverCoord_A (u t) :
    coverCoord (coverCollar portA u t) = (radial half DoubleCover.diskA.scale u t)⁻¹ := by
  change affineCoord (DoubleCover.diskA.infinityChart.collar (u, Band.pos t)) = _
  rw [infinityChart_apply, affineCoord_ofComplex]; rfl

lemma coverCoord_pos (u t) :
    coverCoord (coverCollar portPlus u t) = rootAtC (diskWidth.annulusChart (u, Band.pos t)) :=
  affineCoord_ofComplex _

lemma coverCoord_neg (u t) :
    coverCoord (coverCollar portMinus u t) = -(rootAtC (diskWidth.annulusChart (u, Band.pos t))) :=
  affineCoord_ofComplex _

lemma baseCoord_B (u t) :
    baseCoord (baseCollar B u t) = radial thickness Pants.diskB.scale u t := by
  change affineCoord (ofComplex (Pants.diskB.affineEquiv 0 (Pants.diskB.collarWidth.outward
          (u, Band.pos t)))) = _
  rw [affineCoord_ofComplex, zeroChart_apply]; rfl

lemma baseCoord_A (u t) :
    baseCoord (baseCollar A u t) = (radial thickness Pants.diskA.scale u t)⁻¹ := by
  change affineCoord (Pants.diskA.infinityChart.collar (u, Band.pos t)) = _
  rw [infinityChart_apply, affineCoord_ofComplex]; rfl

lemma baseCoord_C (u t) : baseCoord (baseCollar C u t) = 1 + radial thickness diskC.scale u t :=
  affineCoord_ofComplex _

theorem radial_sq (u t r) :
    square (radial half r u t) = radial thickness (r^2) (circleSquare u) t := by
  have h := square_logPolar u (half.width * t.val)
  rw [show half.width * t.val + half.width * t.val = thickness.width * t.val by dsimp [half]; ring] at h
  change square (r • half.outward (u, Band.pos t)) = _; unfold radial
  rw [real_smul_eq_mul, real_smul_eq_mul, Complex.ofReal_pow]; unfold square; rw [mul_pow]; exact congrArg (fun x => (r : ℂ)^2*x) h

theorem inv_radial_sq (u t) :
    square ((radial half DoubleCover.diskA.scale u t)⁻¹) = (radial thickness Pants.diskA.scale
        (circleSquare u) t)⁻¹ := by
  rw [show square ((radial half DoubleCover.diskA.scale u t)⁻¹) = _ from inv_pow _ (n := 2)]
  change (square (radial half DoubleCover.diskA.scale u t))⁻¹ = _
  rw [radial_sq]
  rw [show DoubleCover.diskA.scale^2 = Pants.diskA.scale by dsimp only [Pants.diskA, DoubleCover.diskA, CollarWidth.round, halfRound]; norm_num]

abbrev coverBoundary := DiskFamily.boundaryCircles (Fin 4)

abbrev baseBoundary := DiskFamily.boundaryCircles (Fin 3)

def boundaryIndex : Fin 4 → Fin 3 := ![B, C, C, A]

def boundaryMap (x : Fin 4 × Circle) : Fin 3 × Circle :=
  (boundaryIndex x.1, ![circleSquare, id, id, circleSquare] x.1 x.2)

lemma project_collar (v : Fin 4 × Circle) (t : Half) :
    project (fourHoledSphere.collaredSurface.collar.map (v, t)) = pants.collaredSurface.collar.map
      (boundaryMap v, t) := by
  obtain ⟨i, u⟩ := (show Fin 4 × Circle from v)
  apply baseCoord_closedEmbedding.injective
  rw [project_coord]
  fin_cases i
  · change square (coverCoord (coverCollar portB u t)) = baseCoord (baseCollar B (circleSquare u) t); rw [coverCoord_B, baseCoord_B, radial_sq]
    rw [show DoubleCover.diskB.scale^2 = Pants.diskB.scale by dsimp only [Pants.diskB, DoubleCover.diskB, CollarWidth.round, halfRound]; norm_num]
  · change square (coverCoord (coverCollar portPlus u t)) = baseCoord (baseCollar C u t); rw [coverCoord_pos, baseCoord_C]; exact root_sq _
  · change square (coverCoord (coverCollar portMinus u t)) = baseCoord (baseCollar C u t); rw [coverCoord_neg, baseCoord_C, square_neg]; exact root_sq _
  change square (coverCoord (coverCollar portA u t)) = baseCoord (baseCollar A (circleSquare u) t); rw [coverCoord_A, baseCoord_A, inv_radial_sq]

lemma boundaryMap_local : coverBoundary.atlas.LocalDiffeo baseBoundary.atlas boundaryMap := by
  apply DiscreteProduct.local_of_fibers
  intro i; fin_cases i
  · exact SmoothStructure.LocalDiffeo.comp localDiffeomorph_circleSquare
      (DiscreteProduct.includeFiber_local circleStructure B)
  · exact DiscreteProduct.includeFiber_local circleStructure C
  · exact DiscreteProduct.includeFiber_local circleStructure C
  exact SmoothStructure.LocalDiffeo.comp localDiffeomorph_circleSquare
    (DiscreteProduct.includeFiber_local circleStructure A)

lemma boundaryMap_surjective : Surjective boundaryMap := by
  rintro ⟨i, x⟩; obtain ⟨t, rfl⟩ := mem_range_circleSquare x; fin_cases i
  · exact ⟨(portB, t), rfl⟩
  · exact ⟨(portPlus, circleSquare t), rfl⟩
  exact ⟨(portA, t), rfl⟩

lemma opposite_in_collar (i u t) :
    ∃ j v, coverCoord (coverCollar j v t) = -(coverCoord (coverCollar i u t)) := by
  fin_cases i
  · exact ⟨portB, -u, (coverCoord_B ..).trans ((radial_neg ..).trans
          (congrArg Neg.neg (coverCoord_B u t)).symm)⟩
  · exact ⟨portMinus, u, (coverCoord_neg ..).trans (congrArg Neg.neg (coverCoord_pos u t)).symm⟩
  · exact ⟨portPlus, u, by change coverCoord (coverCollar portPlus u t) = -(coverCoord (coverCollar portMinus u t)); rw [coverCoord_pos, coverCoord_neg, neg_neg]⟩
  exact ⟨portA, -u, by change coverCoord (coverCollar portA (-u) t) = -(coverCoord (coverCollar portA u t)); rw [coverCoord_A, coverCoord_A, radial_neg, inv_neg]⟩

lemma preimage_collar :
    ∀ x a t, project x = pants.collaredSurface.collar.map (a, t) → ∃ w, x =
      fourHoledSphere.collaredSurface.collar.map (w, t) := by
  intro x p t h
  obtain ⟨⟨i, u⟩, rfl⟩ := boundaryMap_surjective p
  rcases (project_eq_iff x _).mp (h.trans (project_collar (i,u) t).symm) with a|a
  · exact ⟨(i, u), coverCoord_closedEmbedding.injective a⟩
  obtain ⟨j, v, l⟩ := opposite_in_collar i u t; exact ⟨(j, v), coverCoord_closedEmbedding.injective (a.trans l.symm)⟩

lemma project_mem_interior (x : fourHoledSphere.collaredSurface.inner.domain.X) :
    project (fourHoledSphere.collaredSurface.inner.f x) ∈ range pants.collaredSurface.inner.f := by
  rw [pants.collaredSurface.mem_inner_iff]; rintro ⟨v, e⟩; obtain ⟨w, h⟩ := preimage_collar _ v 0 e.symm; exact fourHoledSphere.collaredSurface.inner_not_boundary x ⟨w, h.symm⟩

def interiorMap :
    fourHoledSphere.collaredSurface.inner.domain.X → pants.collaredSurface.inner.domain.X :=
  pants.collaredSurface.inner.pull (project ∘ fourHoledSphere.collaredSurface.inner.f)
    project_mem_interior

theorem interiorMap_local :
    fourHoledSphere.collaredSurface.inner.domain.atlas.LocalDiffeo
      pants.collaredSurface.inner.domain.atlas interiorMap := by
  have E :
      (baseCoord ∘ pants.collaredSurface.inner.f) ∘ interiorMap = square ∘ coverCoord ∘
        fourHoledSphere.collaredSurface.inner.f :=
    funext fun x =>
    (congrArg baseCoord (pants.collaredSurface.inner.map_pull (f := project ∘ fourHoledSphere.collaredSurface.inner.f) project_mem_interior x)).trans (project_coord _)
  intro x; apply SmoothStructure.cancel_left (show pants.collaredSurface.inner.domain.atlas.LocalDiffeoAt planeStructure (baseCoord ∘ pants.collaredSurface.inner.f) (interiorMap x) from
      pants.localDiffeomorph_planeCoord Pants.infinity_notMem _) (baseCoord_closedEmbedding.injective.comp pants.collaredSurface.inner.open_emb.injective)
  rw [E]
  exact SmoothStructure.LocalDiffeoAt.comp (fourHoledSphere.localDiffeomorph_planeCoord
      DoubleCover.infinity_notMem x) (isLocalDiffeomorphAt_real (localBiholomorphAt_square _
        (coverCoord_ne_zero (fourHoledSphere.collaredSurface.inner.f x))))

def collaredCover : CollaredCover pants.collaredSurface fourHoledSphere.collaredSurface where
  projection := project
  boundaryMap := boundaryMap
  interiorMap := interiorMap
  boundary_local := boundaryMap_local
  interior_local := interiorMap_local
  map_collar t y := project_collar y t
  map_interior u := (pants.collaredSurface.inner.map_pull project_mem_interior u).symm
  preimage_collar := DoubleCover.preimage_collar

end

end OAI.Geometry.ExoticSphere.Lattice.DoubleCover

/-! ## Motion of the centers of the fibre holes -/

namespace OAI.Geometry.ExoticSphere.Lattice.PunctureCenters

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover Manifold.Surface.ChartExtension
noncomputable section

-- Cutoff weights and interpolation.
abbrev InUnitInterval (x : ℝ) := x ∈ Icc (0 : ℝ) 1

def cutoff (a b t : ℝ) := 1 - IsIncreasingDiffeomorph.smoothStep a b t

lemma step_mem (a b t : ℝ) : InUnitInterval (IsIncreasingDiffeomorph.smoothStep a b t) :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma one_sub_mem (t : ℝ) (h : InUnitInterval t) : InUnitInterval (1-t) :=
  ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

lemma cutoff_mem (a b t : ℝ) : InUnitInterval (cutoff a b t) := one_sub_mem _ (step_mem ..)

@[fun_prop] theorem cutoff_smooth (a b : ℝ) : ContDiff ℝ ∞ (cutoff a b) :=
  contDiff_const.sub (IsIncreasingDiffeomorph.smooth_smoothStep a b)

lemma cutoff_one (a b t : ℝ) (h : a < b) (k : t ≤ a) : cutoff a b t = 1 := by
  rw [cutoff, IsIncreasingDiffeomorph.smoothStep_eq_zero h _ k, sub_zero]

lemma cutoff_zero (a b t : ℝ) (h : a < b) (k : b ≤ t) : cutoff a b t = 0 := by
  rw [cutoff, IsIncreasingDiffeomorph.smoothStep_eq_one h _ k, sub_self]

def cutoffB (x : ℂ) := cutoff (1/32) (1/16) ‖x‖

def cutoffC (x : ℂ) := cutoff (1/12) (1/8) ‖x-1‖

def cutoffA (x : ℂ) := IsIncreasingDiffeomorph.smoothStep 4 14 ‖x‖

lemma cutoffB_one {x} (h : ‖x‖ ≤ 1/32) : cutoffB x = 1 := cutoff_one _ _ _ (by norm_num) h

lemma cutoffB_zero {x} (h : 1/16 ≤ ‖x‖) : cutoffB x = 0 := cutoff_zero _ _ _ (by norm_num) h

lemma cutoffA_zero {x} (h : ‖x‖ ≤ 4) : cutoffA x = 0 :=
  IsIncreasingDiffeomorph.smoothStep_eq_zero (by norm_num) _ h

lemma cutoffA_one {x} (h : 14 ≤ ‖x‖) : cutoffA x = 1 :=
  IsIncreasingDiffeomorph.smoothStep_eq_one (by norm_num) _ h

lemma cutoffC_one {x : ℂ} (h : ‖x-1‖ ≤ 1/12) : cutoffC x = 1 := cutoff_one _ _ _ (by norm_num) h

lemma cutoffC_zero {x : ℂ} (h : 1/8 ≤ ‖x-1‖) : cutoffC x = 0 := cutoff_zero _ _ _ (by norm_num) h

lemma cutoffB_mem (x) : InUnitInterval (cutoffB x) := cutoff_mem ..

lemma cutoffC_mem (x) : InUnitInterval (cutoffC x) := cutoff_mem ..

lemma cutoffA_mem (x) : InUnitInterval (cutoffA x) := step_mem ..

theorem cutoffC_vanishes (x : ℂ) (h : ‖x‖ ≤ 1/16 ∨ 4 ≤ ‖x‖) : cutoffC x = 0 := by
  apply cutoffC_zero
  have L := abs_norm_sub_norm_le x (1:ℂ); rw [norm_one,abs_le] at L; rcases h with h|h <;> rcases L with ⟨l,k⟩ <;> linarith

def ray (v : ℂ) := ‖v‖⁻¹ • v

lemma norm_ray (v : ℂ) (e : v ≠ 0) : ‖ray v‖ = 1 := Circle.norm_coe (normalize v e)

lemma ray_smul (r : ℝ) (h : 0 < r) (u : Circle) : ray (r • (u : ℂ)) = u :=
  congrArg Subtype.val (normalize_smul u r h)

lemma norm_smul_ray (v : ℂ) (e : v ≠ 0) : ‖v‖ • ray v = v := norm_smul_normalize v e

lemma ray_neg (v : ℂ) : ray (-v) = -(ray v) := by simp [ray]

def blend (e : ℝ) (x y : ℂ) : ℂ := (1-e) • x + e • y

@[simp] lemma blend_zero (x y) : blend 0 x y = x := by simp [blend]

@[simp] lemma blend_one (x y) : blend 1 x y = y := by simp [blend]

lemma blend_re (r : ℝ) (x y : ℂ) : (blend r x y).re = (1-r)*x.re + r*y.re := by simp [blend]

lemma norm_blend_le (r : ℝ) (x y : ℂ) (h : InUnitInterval r) : ‖blend r x y‖ ≤ (1-r)*‖x‖+r*‖y‖ := by
  have k := norm_add_le ((1-r) • x) (r • y); rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (one_sub_mem _ h).1, abs_of_nonneg h.1] at k

lemma blend_neg (r : ℝ) (x y : ℂ) : blend r (-x) (-y) = -(blend r x y) := by simp [blend, add_comm]

def radialB (v : ℂ) := blend (cutoffB (square v)) v ((1/8 : ℝ) • ray v)

def radialA (v : ℂ) := blend (cutoffA (square v)) v ((4 : ℝ) • ray v)

def radialCenter (v : ℂ) := blend (cutoffA (square v)) (radialB v) ((4 : ℝ) • ray v)

def singleA (x : ℂ) := blend (cutoffA x) 1 0

abbrev radiusC : ℝ := 1/16

def offsetC (x : ℂ) := radiusC • ray (x-1)

def limitC (v : ℂ) := if 0 < v.re then 1 + offsetC (square v) else -1

def doubleCenter (v : ℂ) := blend (cutoffC (square v)) (radialCenter v) (limitC v)

def singleCenter (x : ℂ) := blend (cutoffC x) (singleA x) (1 - offsetC x)

variable {v x : ℂ}

lemma doubleCenter_small (h : ‖square v‖ ≤ 1/16) : doubleCenter v = radialB v := by
  rw [doubleCenter, radialCenter, cutoffC_vanishes _ (Or.inl h),
      cutoffA_zero (h.trans (by norm_num)), blend_zero, blend_zero]

lemma doubleCenter_large (h : 4 ≤ ‖square v‖) : doubleCenter v = radialA v := by
  rw [doubleCenter, cutoffC_vanishes _ (Or.inr h), blend_zero, radialCenter, radialB, cutoffB_zero (le_trans (by norm_num) h), blend_zero]; rfl

lemma doubleCenter_middle (A : 1/16 ≤ ‖square v‖) (B : ‖square v‖ ≤ 4) :
    doubleCenter v = blend (cutoffC (square v)) v (limitC v) := by
  rw [doubleCenter, radialCenter, radialB, cutoffB_zero A, cutoffA_zero B, blend_zero, blend_zero]

lemma singleCenter_small (h : ‖x‖ ≤ 1/16) : singleCenter x = 1 := by
  rw [singleCenter, singleA, cutoffC_vanishes _ (Or.inl h), cutoffA_zero (h.trans (by norm_num)),
      blend_zero, blend_zero]

lemma singleCenter_large (h : 4 ≤ ‖x‖) : singleCenter x = singleA x := by
  rw [singleCenter, cutoffC_vanishes _ (Or.inr h), blend_zero]

lemma singleCenter_middle (B : ‖x‖ ≤ 4) : singleCenter x = blend (cutoffC x) 1 (1 - offsetC x) := by
  rw [singleCenter, singleA, cutoffA_zero B, blend_zero]

lemma radialB_neg (v : ℂ) : radialB (-v) = -(radialB v) := by
  unfold radialB; rw [square_neg, ray_neg, smul_neg, blend_neg]

lemma radialA_neg (v : ℂ) : radialA (-v) = -(radialA v) := by
  unfold radialA; rw [square_neg, ray_neg, smul_neg, blend_neg]

lemma ray_diff (h : x ≠ 0) : ContDiffAt ℝ ∞ ray x :=
  ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul contDiffAt_id

lemma offsetC_smooth (h : x - 1 ≠ 0) : ContDiffAt ℝ ∞ offsetC x :=
  (contDiffAt_const (c := radiusC)).smul ((ray_diff h).comp x (contDiffAt_id.sub contDiffAt_const))

lemma cutoffB_smooth (h : x ≠ 0) : ContDiffAt ℝ ∞ cutoffB x :=
  (cutoff_smooth _ _).contDiffAt.comp _ (contDiffAt_norm ℝ h)

lemma cutoffC_smooth (h : x - 1 ≠ 0) : ContDiffAt ℝ ∞ cutoffC x :=
  (cutoff_smooth _ _).contDiffAt.comp _ ((contDiffAt_norm ℝ h).comp x
      (contDiffAt_id.sub contDiffAt_const))

lemma cutoffA_smooth (h : x ≠ 0) : ContDiffAt ℝ ∞ cutoffA x :=
  (IsIncreasingDiffeomorph.smooth_smoothStep _ _).contDiffAt.comp _ (contDiffAt_norm ℝ h)

lemma blend_diff {c : ℂ → ℝ} {f g : ℂ → ℂ} (k : ContDiffAt ℝ ∞ c x) (a : ContDiffAt ℝ ∞ f x)
    (b : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun x => blend (c x) (f x) (g x)) x := ((contDiffAt_const.sub k).smul a).add
      (k.smul b)

lemma sq_smooth : ContDiff ℝ ∞ square := by change ContDiff ℝ ∞ (fun x : ℂ => x^2); fun_prop

lemma singleCenter_smooth (h : x ≠ 0) (u : x - 1 ≠ 0) : ContDiffAt ℝ ∞ singleCenter x :=
  blend_diff (cutoffC_smooth u) (blend_diff (cutoffA_smooth h) contDiffAt_const contDiffAt_const)
    (contDiffAt_const.sub (offsetC_smooth u))

lemma doubleCenter_smooth (h : x ≠ 0) (u : square x - 1 ≠ 0) : ContDiffAt ℝ ∞ doubleCenter x := by
  have e : square x ≠ 0 := pow_ne_zero _ h
  have P : ContDiffAt ℝ ∞ radialCenter x :=
    blend_diff ((cutoffA_smooth e).comp x sq_smooth.contDiffAt)
    (blend_diff ((cutoffB_smooth e).comp x sq_smooth.contDiffAt) contDiffAt_id ((contDiffAt_const (c := (1/8 : ℝ))).smul (ray_diff h))) ((contDiffAt_const (c := (4 : ℝ))).smul (ray_diff h))
  by_cases k : 0 < x.re ∨ x.re < 0
  · refine blend_diff ((cutoffC_smooth u).comp x sq_smooth.contDiffAt) P
      (show ContDiffAt ℝ ∞ limitC x from ?_)
    rcases k with k|k
    · apply (contDiffAt_const.add ((offsetC_smooth u).comp x
            sq_smooth.contDiffAt)).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds k] with v hv
      exact ite_eq_left hv
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds k] with v hv
    exact ite_eq_right hv.not_gt
  apply P.congr_of_eventuallyEq
  have K : x.re = 0 :=
    le_antisymm (le_of_not_gt fun h => k (Or.inl h)) (le_of_not_gt fun h => k (Or.inr h))
  have V : 1/8 < ‖square x-1‖ := by
    apply lt_of_lt_of_le _ (Complex.abs_re_le_norm _)
    simp [square, pow_two, K]; rw [lt_abs]; right; norm_num; nlinarith only [sq_nonneg x.im]
  filter_upwards [(isOpen_lt continuous_const (sq_smooth.continuous.sub
          continuous_const |>.norm)).mem_nhds V] with x hx
  exact by rw [doubleCenter, cutoffC_zero (show 1/8 ≤ ‖square x-1‖ from le_of_lt hx), blend_zero]

end

end OAI.Geometry.ExoticSphere.Lattice.PunctureCenters

namespace OAI.Geometry.ExoticSphere.Lattice.PunctureCenters

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover
noncomputable section

abbrev gap : ℝ := 1/1000

variable {v w x : ℂ} {t r a b c : ℝ}

abbrev OverPants (v : ℂ) : Prop := ofComplex (square v) ∈ pants.complement

lemma norm_bounds (h : OverPants v) : 1/8 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 := by
  obtain ⟨P, A, _⟩ := (mem_iff _).mp h; rw [square, norm_pow] at P A; constructor <;> nlinarith [norm_nonneg v]

lemma ne_zero (h : OverPants v) : v ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/8).trans_le (norm_bounds h).1)

lemma sq_sub_one_ne_zero (h : OverPants v) : square v - 1 ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/16).trans_le ((mem_iff _).mp h).2.2)

lemma blend_lower (h : InUnitInterval t) (l : c ≤ a) (k : c ≤ b) : c ≤ (1-t)*a+t*b := by
  have :=
    add_le_add (mul_le_mul_of_nonneg_left l (one_sub_mem _ h).1) (mul_le_mul_of_nonneg_left k h.1)
  linarith

lemma blend_upper (h : InUnitInterval t) (l : a ≤ c) (k : b ≤ c) : (1-t)*a+t*b ≤ c := by
  have :=
    add_le_add (mul_le_mul_of_nonneg_left l (one_sub_mem _ h).1) (mul_le_mul_of_nonneg_left k h.1)
  linarith

lemma norm_blend_radial (h : InUnitInterval t) (k : 0 ≤ r) (i : v ≠ 0) :
    ‖blend t v (r • ray v)‖ = (1-t)*‖v‖+t*r := by
  rw [show blend t v (r • ray v) = ((1-t)*‖v‖+t*r) • ray v from by
    rw [add_smul, mul_smul, mul_smul, norm_smul_ray _ i, blend]]
  rw [norm_smul, PunctureCenters.norm_ray v i, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (blend_lower h (norm_nonneg v) k)]

lemma opposite_separated (h : 1/8 ≤ ‖v‖) : gap ≤ ‖v-(-v)‖ := by
  rw [show v- -v = (2 : ℝ) • v from by rw [real_smul_eq_mul]; push_cast; ring, norm_smul, Real.norm_eq_abs]
  dsimp only [gap]; rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

abbrev Separated (v : ℂ) :=
  gap ≤ ‖doubleCenter v-singleCenter (square v)‖ ∧ gap ≤ ‖doubleCenter v -doubleCenter (-v)‖

lemma norm_singleA_le (x) : ‖singleA x‖ ≤ 1 :=
  (norm_blend_le (cutoffA x) 1 0 (cutoffA_mem x)).trans (blend_upper (cutoffA_mem x)
    (norm_one.le) (le_of_eq norm_zero |>.trans zero_le_one))

lemma separated_small (h : OverPants v) (k : ‖square v‖ ≤ 1/16) : Separated v := by
  unfold Separated; rw [doubleCenter_small k, doubleCenter_small (v := -v) (by rw [square_neg]; exact k), radialB_neg, singleCenter_small k]
  have E : ‖radialB v‖ = _ :=
    norm_blend_radial (cutoffB_mem (square v)) (by norm_num : (0 : ℝ) ≤ 1/8) (ne_zero h)
  refine ⟨?_, opposite_separated (E.symm ▸ blend_lower (cutoffB_mem _) (norm_bounds h).1 le_rfl)⟩
  have P : ‖v‖ ≤ 1/4 := by rw [square,norm_pow] at k; nlinarith only [k]
  have L := E.trans_le (blend_upper (cutoffB_mem _) P (by norm_num))
  rw [norm_sub_rev]
  exact le_trans (by rw [norm_one]; unfold gap; linarith : gap ≤ ‖(1 : ℂ)‖ - ‖radialB v‖) (norm_sub_norm_le ..)

lemma separated_large (h : OverPants v) (k : 4 ≤ ‖square v‖) : Separated v := by
  unfold Separated; rw [doubleCenter_large k, doubleCenter_large (v := -v) (by rw [square_neg]; exact k), radialA_neg, singleCenter_large k]
  have E : ‖radialA v‖ = _ :=
    norm_blend_radial (cutoffA_mem (square v)) (by norm_num : (0 : ℝ) ≤ 4) (ne_zero h)
  have P : 2 ≤ ‖v‖ := by rw [square,norm_pow] at k; nlinarith [norm_nonneg v]
  have L := (blend_lower (cutoffA_mem _) P (by norm_num : (2 : ℝ) ≤ 4)).trans_eq E.symm
  refine ⟨?_, opposite_separated (le_trans (by norm_num) L)⟩
  refine le_trans ?_ (norm_sub_norm_le _ _); dsimp [gap]; linarith [norm_singleA_le (square v)]

lemma separated_middle (A : 1/16 ≤ ‖square v‖) (B : ‖square v‖ ≤ 4) (h : OverPants v)
    (E : cutoffC (square v) = 0) :
    Separated v := by
  unfold Separated; rw [doubleCenter_middle A B, doubleCenter_middle (v := -v) (by rw [square_neg]; exact A) (by rw [square_neg]; exact B), singleCenter_middle B, square_neg, E, blend_zero, blend_zero, blend_zero]
  refine ⟨?_, opposite_separated (norm_bounds h).1⟩
  have I : ‖square v-1‖ ≤ ‖v-1‖*5 := calc
    _ = ‖v-1‖ * ‖v+1‖ := by rw [← norm_mul]; unfold square; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (by rw [norm_one]; linarith only [(norm_bounds h).2])) (norm_nonneg _)
  have H := ((mem_iff _).1 h).2.2; unfold gap; linarith

lemma norm_offsetC (h : x - 1 ≠ 0) : ‖offsetC x‖ = radiusC := by
  rw [offsetC, norm_smul, PunctureCenters.norm_ray _ h, mul_one, Real.norm_eq_abs,
      abs_of_pos (by norm_num [radiusC])]

theorem norm_doubleCenter_le (h : OverPants v) : ‖doubleCenter v‖ ≤ 6 := by
  have H : ‖v‖ ≤ 6 := (norm_bounds h).2.trans (by norm_num)
  have J := ne_zero h
  refine (norm_blend_le _ _ _ (cutoffC_mem _)).trans (blend_upper (cutoffC_mem _) ?_ ?_)
  · refine (norm_blend_le _ _ _ (cutoffA_mem _)).trans (blend_upper (cutoffA_mem _)
      ((norm_blend_le _ _ _ (cutoffB_mem _)).trans (blend_upper (cutoffB_mem _) H ?_)) ?_) <;>
      rw [norm_smul, PunctureCenters.norm_ray _ J, Real.norm_eq_abs] <;> norm_num
  rw [limitC]; split
  · refine (norm_add_le ..).trans ?_; rw [norm_one, norm_offsetC (sq_sub_one_ne_zero h)]; norm_num [radiusC]
  norm_num

lemma norm_singleCenter_le (h : ofComplex x ∈ pants.complement) : ‖singleCenter x‖ ≤ 2 := by
  have I : 0 < ‖x-1‖ := lt_of_lt_of_le (by norm_num) ((mem_iff _).mp h).2.2
  refine (norm_blend_le _ _ _ (cutoffC_mem _)).trans (blend_upper (cutoffC_mem _)
      ((norm_singleA_le _).trans one_le_two) ((norm_sub_le ..).trans ?_))
  rw [norm_offsetC (norm_pos_iff.mp I), norm_one]; norm_num [radiusC]

-- Sector at C.
lemma segment_re (h : ‖square v-1‖ ≤ 1/8) : 3/4 ≤ v.re ∨ 3/4 ≤ (-v).re := by
  have k := (Complex.abs_re_le_norm (square v-1)).trans h
  rw [square, abs_le, pow_two, Complex.sub_re, Complex.mul_re, Complex.one_re] at k; have I := k.1
  rw [Complex.neg_re]; by_contra e; push Not at e; rcases e with ⟨E, F⟩; nlinarith only [I, E, F, sq_nonneg v.im]

lemma shift_re (L : OverPants v) :
    (-(1/16 : ℝ) ≤ (offsetC (square v)).re ∧ (offsetC (square v)).re ≤ 1/16) :=
  abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (norm_offsetC (sq_sub_one_ne_zero L)))

lemma right_half (A : 1/16 ≤ ‖square v‖) (B : ‖square v‖ ≤ 4) (L : OverPants v) (U : 3/4 ≤ v.re) :
    3/4 ≤ (doubleCenter v).re ∧ (doubleCenter (-v)).re ≤ -(3/4 : ℝ) ∧ 3/4 ≤
      (singleCenter (square v)).re := by
  have H : 0 < v.re := by linarith only [U]
  rw [doubleCenter_middle A B, doubleCenter_middle (v := -v) (by rw [square_neg]; exact A) (by rw [square_neg]; exact B), singleCenter_middle B,
    square_neg, limitC, limitC, ite_eq_left H, ite_eq_right (by simp [H.le]), blend_re, blend_re, blend_re]
  simp only [Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.one_re]
  exact ⟨blend_lower (cutoffC_mem _) U (by linarith only [(shift_re L).1]),
      blend_upper (cutoffC_mem _) (by linarith only [U]) (by norm_num),
    blend_lower (cutoffC_mem _) (by norm_num) (by linarith only [(shift_re L).2])⟩

lemma blend_separated (L : OverPants v) (x : ℂ) (u : square v = x) (Z : ‖x-1‖ ≤ 1/8)
    (H : 3/4 ≤ v.re) :
    gap ≤ ‖blend (cutoffC x) v (1+offsetC x) - blend (cutoffC x) 1 (1-offsetC x)‖ := by
  subst x
  let x := square v; let t := ‖x-1‖; let κ := cutoffC x
  have W : 1/16 ≤ t := ((mem_iff _).1 L).2.2; have T : 0 < t := by linarith only [W]
  let p : ℂ := v+1; let σ : ℝ := 2*radiusC/t
  let ξ : ℂ := blend κ p⁻¹ (σ : ℂ)
  have P : 1 ≤ p.re := by change 1 ≤ (v+1).re; simp; linarith
  have ppos : p ≠ 0 := fun h => not_lt_of_ge P (by rw [h]; norm_num)
  have p_sz : ‖p‖ ≤ 5 := (norm_add_le ..).trans (by rw [norm_one]; linarith only [(norm_bounds L).2])
  have stem : 1/25 ≤ (p⁻¹).re := by
    rw [Complex.inv_re, ← Complex.sq_norm, le_div_iff₀ (pow_pos (norm_pos_iff.mpr ppos) _)]
    nlinarith only [P, p_sz, norm_nonneg p]
  have tok : κ ∈ Icc (0 : ℝ) 1 := cutoffC_mem _
  have D : 1/25 ≤ σ := by
    refine le_trans (by norm_num : (1 : ℝ)/25 ≤ 1) ((le_div_iff₀ T).2 ?_)
    dsimp only [t, radiusC, x]; linarith only [Z]
  have yrs : 1/25 ≤ ‖ξ‖ := by
    refine le_trans ?_ ((le_abs_self ξ.re).trans (Complex.abs_re_le_norm ξ)); change _ ≤ (blend _ p⁻¹ ↑σ).re
    rw [blend_re, Complex.ofReal_re]; exact blend_lower tok stem D
  have V : v-1 = p⁻¹ * (x-1) := by
    rw [show x-1 = p*(v-1) from by dsimp only [x, p, square]; ring, inv_mul_cancel_left₀ ppos]
  have W' : (σ : ℂ) * (x-1) = 2*offsetC x := by
    dsimp only [σ, offsetC, ray]
    rw [real_smul_eq_mul, real_smul_eq_mul, div_eq_mul_inv]; push_cast; dsimp only [t]; ring
  have K : blend κ v (1+offsetC x) - blend κ 1 (1-offsetC x) = ξ*(x-1) := by
    dsimp only [ξ, blend]; simp_rw [real_smul_eq_mul]; rw [add_mul, mul_assoc, mul_assoc _ _ (x-1), ← V, W']; ring
  change gap ≤ ‖blend κ v _ - blend κ 1 (1-offsetC x)‖
  rw [K, norm_mul]
  exact le_trans (by norm_num [gap] : gap ≤ (1/25)*(1/16)) (mul_le_mul yrs W (by norm_num)
      (norm_nonneg _))

lemma dist_re (U : 3/4 ≤ v.re) (D : x.re ≤ -(3/4 : ℝ)) : gap ≤ ‖v-x‖ := by
  refine le_trans ?_ ((le_abs_self (v-x).re).trans (Complex.abs_re_le_norm _)); rw [Complex.sub_re]; linarith [show gap ≤ 1 by norm_num [gap]]

lemma separated_both (A : 1/16 ≤ ‖square v‖) (B : ‖square v‖ ≤ 4) (L : OverPants v) (U : 3/4 ≤ v.re)
    (Z : ‖square v-1‖ ≤ 1/8) : Separated v ∧ Separated (-v) := by
  unfold Separated; rw [square_neg, neg_neg]
  obtain ⟨H, W, I⟩ := right_half A B L U
  refine ⟨⟨?_, dist_re H W⟩, ⟨norm_sub_rev (doubleCenter (-v)) (singleCenter (square v)) |>.symm ▸
        dist_re I W,
    Eq.symm (norm_sub_rev (doubleCenter (-v)) (doubleCenter v)) ▸ dist_re H W⟩⟩
  rw [doubleCenter_middle A B, singleCenter_middle B, limitC, ite_eq_left (show 0 < v.re by linarith only [U])]; exact blend_separated L _ rfl Z U

lemma separated (h : OverPants v) : Separated v := by
  rcases le_or_gt ‖square v‖ (1/16) with t|A; exact separated_small h t
  rcases le_or_gt 4 ‖square v‖ with t|B; exact separated_large h t
  rcases le_or_gt (1/8) ‖square v-1‖ with t|t; exact separated_middle A.le B.le h (cutoffC_zero t)
  rcases segment_re t.le with u|u; exact (separated_both A.le B.le h u t.le).1
  have e := (separated_both (v := -v) ((square_neg _).symm ▸ A.le) ((square_neg _).symm ▸ B.le)
    (show OverPants (-v) from by rw [OverPants,square_neg]; exact h) u ((square_neg _).symm ▸ t.le)).2
  rwa [neg_neg] at e

end

end OAI.Geometry.ExoticSphere.Lattice.PunctureCenters

/-! ## Motions on each cusp, constant in *all* collar heights -/

namespace OAI.Geometry.ExoticSphere.Lattice.PunctureCenters

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover
noncomputable section
variable (u : Circle) (t : Half)

private lemma radial_eq_smul (d : Manifold.Surface.CollarWidth) (c : ℝ) :
    radial d c u t = (c*Real.exp (d.width*t.val)) • (u : ℂ) := by
  rw [mul_smul]; rfl

lemma ray_radial (d : Manifold.Surface.CollarWidth) (c : ℝ) (h : 0 < c) :
    ray (radial d c u t) = u := by
  rw [radial_eq_smul]; exact ray_smul _ (by positivity) u

lemma ray_inv_radial (d : Manifold.Surface.CollarWidth) (c : ℝ) (h : 0 < c) :
    ray (radial d c u t)⁻¹ = (↑(u⁻¹) : ℂ) := by
  rw [radial_eq_smul, show ((c*Real.exp (d.width*t.val)) • (u : ℂ))⁻¹ =
      (c*Real.exp (d.width*t.val))⁻¹ • (↑(u⁻¹) : ℂ) from by
    rw [real_smul_eq_mul, real_smul_eq_mul, Complex.ofReal_inv, mul_inv] ; simp]
  exact ray_smul _ (by positivity) _

lemma exp_width_lt (x : Half) : Real.exp (thickness.width*x.val) < 9/8 := by
  rw [← breadth_eq]; exact Real.exp_lt_exp.mpr (by simpa using mul_lt_mul_of_pos_left x.2.2 thickness.positive)

lemma collarB_bound : ‖baseCoord (baseCollar B u t)‖ ≤ 1/32 := by
  rw [baseCoord_B, norm_radial _ _ Pants.diskB.scale_pos]; dsimp only [Pants.diskB, CollarWidth.round]; linarith [exp_width_lt t]

lemma collarC_bound : ‖baseCoord (baseCollar C u t)-1‖ ≤ 1/12 := by
  rw [baseCoord_C, add_sub_cancel_left, norm_radial _ _ diskC.scale_pos]; dsimp only [diskC, CollarWidth.round]; linarith [exp_width_lt t]

lemma collarA_bound : 14 ≤ ‖baseCoord (baseCollar A u t)‖ := by
  have V : 0 < Pants.diskA.scale * Real.exp (thickness.width*t.val) :=
    mul_pos Pants.diskA.scale_pos (Real.exp_pos _)
  rw [baseCoord_A, norm_inv, norm_radial _ _ Pants.diskA.scale_pos, ← one_div, le_div_iff₀ V]
  dsimp only [Pants.diskA, CollarWidth.round]; linarith [exp_width_lt t]

def coverCenter (x : fourHoledSphere.complement) := doubleCenter (coverCoord x)

def baseCenter (x : pants.complement) := singleCenter (baseCoord x)

abbrev radiusB : ℝ := 1/8

private lemma sq_coverCoord (i : Fin 4) (t u) :
    square (coverCoord (coverCollar i u t)) = baseCoord (pants.collaredSurface.collar.map
        (boundaryMap (i, u), t)) :=
  (project_coord _).symm.trans (congrArg baseCoord (project_collar (i, u) t))

theorem coverCenter_B : coverCenter (coverCollar portB u t) = radiusB • (u : ℂ) := by
  have e := sq_coverCoord portB t u; have l := collarB_bound (circleSquare u) t
  change square _ = baseCoord (baseCollar B (circleSquare u) t) at e
  rw [coverCenter, doubleCenter_small (show ‖square (coverCoord (coverCollar portB u t))‖ ≤ 1/16 from by rw [e]; linarith only [l]),
    radialB, e, cutoffB_one l, blend_one, coverCoord_B, ray_radial u t half _ DoubleCover.diskB.scale_pos]

theorem coverCenter_A : coverCenter (coverCollar portA u t) = (4 : ℝ) • (↑(u⁻¹) : ℂ) := by
  have e := sq_coverCoord portA t u; have l := collarA_bound (circleSquare u) t
  change square _ = baseCoord (baseCollar A (circleSquare u) t) at e
  rw [coverCenter, doubleCenter_large (show 4 ≤ ‖square (coverCoord (coverCollar portA u t))‖ from by rw [e]; linarith only [l]),
    radialA, e, cutoffA_one l, blend_one, coverCoord_A, ray_inv_radial u t half _ DoubleCover.diskA.scale_pos]

theorem offsetC_collar : offsetC (baseCoord (baseCollar C u t)) = radiusC • (u : ℂ) := by
  rw [offsetC, baseCoord_C, add_sub_cancel_left, ray_radial u t _ _ diskC.scale_pos]

theorem coverCenter_pos : coverCenter (coverCollar portPlus u t) = 1+ radiusC • (u : ℂ) := by
  have e : square (coverCoord (coverCollar portPlus u t)) = baseCoord (baseCollar C u t) :=
    sq_coverCoord portPlus t u
  have p : 0 < (coverCoord (coverCollar portPlus u t)).re := by rw [coverCoord_pos]; exact root_re_pos _
  rw [coverCenter, doubleCenter, e, cutoffC_one (collarC_bound u t), blend_one, limitC,
      ite_eq_left p, e, offsetC_collar]

theorem coverCenter_neg : coverCenter (coverCollar portMinus u t) = -1 := by
  have e : square (coverCoord (coverCollar portMinus u t)) = baseCoord (baseCollar C u t) :=
    sq_coverCoord portMinus t u
  have p : ¬ 0 < (coverCoord (coverCollar portMinus u t)).re := by rw [coverCoord_neg,Complex.neg_re]; linarith only [root_re_pos (diskWidth.annulusChart (u,Band.pos t))]
  rw [coverCenter, doubleCenter, e, cutoffC_one (collarC_bound u t), blend_one, limitC,
      ite_eq_right p]

theorem baseCenter_B : baseCenter (baseCollar B u t) = 1 := singleCenter_small <| (collarB_bound u t).trans (by norm_num)

theorem baseCenter_C : baseCenter (baseCollar C u t) = 1-radiusC • (u : ℂ) := by
  rw [baseCenter, singleCenter, cutoffC_one (collarC_bound u t), blend_one, offsetC_collar]

theorem baseCenter_A : baseCenter (baseCollar A u t) = 0 := by
  have h := collarA_bound u t; rw [baseCenter, singleCenter_large (show 4 ≤ ‖baseCoord (baseCollar A u t)‖ from by linarith only [h]), singleA, cutoffA_one h, blend_one]

lemma coverCenter_collar (a : coverBoundary.X) (t) :
    coverCenter (fourHoledSphere.collaredSurface.collar.map (a, t)) =
      coverCenter (fourHoledSphere.collaredSurface.collar.boundary a) := by
  obtain ⟨i, u⟩ := (show Fin 4 × Circle from a); fin_cases i <;>
  first
  | exact (coverCenter_B u t).trans (coverCenter_B u 0).symm
  | exact (coverCenter_pos u t).trans (coverCenter_pos u 0).symm
  | exact (coverCenter_neg u t).trans (coverCenter_neg u 0).symm
  | exact (coverCenter_A u t).trans (coverCenter_A u 0).symm

lemma baseCenter_collar (a : baseBoundary.X) (t) :
    baseCenter (pants.collaredSurface.collar.map (a, t)) = baseCenter
      (pants.collaredSurface.collar.boundary a) := by
  obtain ⟨i,u⟩ := (show Fin 3 × Circle from a); fin_cases i <;> first
  | exact (baseCenter_B u t).trans (baseCenter_B u 0).symm
  | exact (baseCenter_C u t).trans (baseCenter_C u 0).symm
  | exact (baseCenter_A u t).trans (baseCenter_A u 0).symm

variable (x : fourHoledSphere.complement) (y : pants.complement)

lemma coverCoord_overPants : OverPants (coverCoord x) := (project x).2

lemma smoothAt_coverCoord : ContDiffAt ℝ ∞ doubleCenter (coverCoord x) :=
  doubleCenter_smooth (ne_zero (coverCoord_overPants x)) (sq_sub_one_ne_zero
      (coverCoord_overPants x))

lemma smoothAt_baseCoord : ContDiffAt ℝ ∞ singleCenter (baseCoord y) :=
  singleCenter_smooth (baseCoord_ne_zero y) (baseCoord_sub_one_ne_zero y)

lemma continuous_coverCenter : Continuous coverCenter :=
  continuous_iff_continuousAt.mpr fun x => (smoothAt_coverCoord x).continuousAt.comp
    coverCoord_closedEmbedding.continuous.continuousAt

lemma continuous_baseCenter : Continuous baseCenter :=
  continuous_iff_continuousAt.mpr fun x => (smoothAt_baseCoord x).continuousAt.comp
    baseCoord_closedEmbedding.continuous.continuousAt

lemma coverCenter_smooth_interior :
    fourHoledSphere.collaredSurface.inner.domain.atlas.SmoothMap planeStructure
      (coverCenter ∘ fourHoledSphere.collaredSurface.inner.f) := fun x =>
  (smoothAt_coverCoord (fourHoledSphere.collaredSurface.inner.f x)).contMDiffAt.comp
    (f := coverCoord ∘ fourHoledSphere.collaredSurface.inner.f) x (IsLocalDiffeomorphAt.contMDiffAt
      (fourHoledSphere.localDiffeomorph_planeCoord DoubleCover.infinity_notMem x))

lemma baseCenter_smooth_interior :
    pants.collaredSurface.inner.domain.atlas.SmoothMap planeStructure (baseCenter ∘
        pants.collaredSurface.inner.f) := fun x =>
  (smoothAt_baseCoord (pants.collaredSurface.inner.f x)).contMDiffAt.comp (f := baseCoord ∘
      pants.collaredSurface.inner.f) x (IsLocalDiffeomorphAt.contMDiffAt
      (pants.localDiffeomorph_planeCoord Pants.infinity_notMem x))

end

end OAI.Geometry.ExoticSphere.Lattice.PunctureCenters
