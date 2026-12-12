import OAI.Geometry.Manifold.RadialOrientation

/-!
Boundary orientations of cylinders and punctured surfaces are computed in product and holomorphic
charts.
-/

/-! ## Surface signs -/

namespace OAI.Geometry.Manifold.Orientation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting
open Set Function Filter _root_.Topology

open TangentOrientation Surface Surface.RiemannSphere Surface.Holomorphic
open scoped _root_.Manifold ContDiff

section curve
variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {f : X → Y} {x : X}

private lemma Surface.curve_holomorphic_shift
    (c : MDifferentiableAt complexModel complexModel f x)
    (L : ℂ ≃L[ℝ] ℂ) (e : (L : ℂ →L[ℝ] ℂ) = mfderiv realModel realModel f x) :
    map L 2 Complex.basisOneI.orientation = Complex.basisOneI.orientation := by
  rw [RightFirst.shift_basis, Module.Basis.orientation_comp_linearEquiv_eq_iff_det_pos]
  have nz : L.toLinearEquiv.toLinearMap.det ≠ 0 := by
    simpa using L.toLinearEquiv.det.ne_zero
  refine lt_of_le_of_ne ?_ nz.symm
  let d : ℂ →L[ℂ] ℂ := mfderiv complexModel complexModel f x
  have r : HasMFDerivAt realModel realModel f x (d.restrictScalars ℝ) :=
    ⟨c.continuousAt, c.hasMFDerivAt.2.restrictScalars ℝ⟩
  have h (z : ℂ) : d z = z * d 1 := by simpa using d.map_smul z (1 : ℂ)
  change 0 ≤ (L : ℂ →L[ℝ] ℂ).det
  have e' : (L : ℂ →L[ℝ] ℂ) = d.restrictScalars ℝ := e.trans r.mfderiv
  rw [e', det_complex]
  simp only [ContinuousLinearMap.coe_restrictScalars', h Complex.I]
  rw [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  nlinarith [sq_nonneg (d 1).re, sq_nonneg (d 1).im]

variable [IsManifold complexModel ∞ X] [IsManifold complexModel ∞ Y]

abbrev Surface.complexCurve (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold complexModel ∞ X] : OpenManifold 2 := ⟨X, Holomorphic.realStructure X⟩

variable (X) in
def Surface.complexOrientation : Orientation.Field (Surface.complexCurve X) :=
  AtlasOrientation.ofLocal Complex.finrank_real_complex
    (fun _ => Complex.basisOneI.orientation) (by
      intro x
      refine ⟨x, mem_extChartAt_source x, Eventually.of_forall fun y hy => ?_⟩
      rw [AtlasOrientation.map_toChart_self]
      refine Surface.curve_holomorphic_shift (X := X) (Y := ℂ) (f := chartAt ℂ x) ?_ _
        (toChart_eq_mfderiv hy)
      rw [chartDomain, extChartAt_source] at hy
      exact (mdifferentiable_chart x).mdifferentiableAt hy)

lemma Surface.positiveAt_of_holomorphicChart (c : IsLocalBiholomorphAt f x) :
    PreservesOrientationAt (Surface.complexOrientation X) (Surface.complexOrientation Y) f x :=
  ⟨isLocalDiffeomorphAt_real c, Surface.curve_holomorphic_shift (c.mdifferentiableAt (by decide)) _
      rfl⟩

lemma Surface.positive_of_holomorphicChart (c : IsLocalBiholomorph f) :
    PreservesOrientation (Surface.complexOrientation X) (Surface.complexOrientation Y) f :=
  positive_of fun x => Surface.positiveAt_of_holomorphicChart (c x)

end curve

/-- Complex orientation of sphere. -/
def Surface.sphereOrientation : Orientation.Field smoothSphere :=
  Surface.complexOrientation RiemannSphere

lemma Surface.positive_sphereChart :
    PreservesOrientation Orientation.complexOrientation Surface.sphereOrientation ofComplex :=
  Surface.positive_of_holomorphicChart localBiholomorph_ofComplex

lemma Surface.orb_secondCountable : SecondCountableTopology RiemannSphere :=
  ChartedSpace.secondCountable_of_sigmaCompact ℂ RiemannSphere

lemma Products.positive_intervalIncl :
    PreservesOrientation openIntervalOrientation bandOrientation posBand :=
  positive_band_val.of_comp_left Subtype.val_injective positive_pos_val

lemma Products.negative_band_reflect :
    PreservesOrientation bandOrientation bandOrientation.neg Band.reflect :=
  positive_band_val.neg.of_comp_left Subtype.val_injective
    (positive_band_val.comp (negative_real (f := Neg.neg) contDiff_id.neg
      (fun _ => by simp)))

section test
variable {n : ℕ} {A B : OpenManifold n} (M : RegionOver B)
  (u : Orientation.Field A) (v : Orientation.Field M.manifold.inner.domain)
  {f : A.X → B.X} {x : A.X} {t : OpenUnit}

lemma Boundary.positiveAt_boundary_iff (rf : A.atlas.LocalDiffeoAt B.atlas f x) :
    PreservesOrientationAt u (Orientation.boundary M v) f x ↔
    PreservesOrientationAt (rightFirst u openIntervalOrientation).neg v (M.manifold.innerCollar ∘
        Prod.map f id) (x, t) := by
  have a := positive_innerCollar M v
  rw [withOpenInterval_eq] at a
  constructor
  · intro h
    exact (h.prod ((PreservesOrientation.identity openIntervalOrientation).pointwise t)).neg.comp
      (a.pointwise _)
  intro h
  have p := ((a.pointwise _).of_comp_left_regular (A := A.prod openUnitInterval)
    (rf.prod (unitIntervalAtlas.id_local t)) h).neg
  rw [AtlasOrientation.neg_neg, AtlasOrientation.neg_neg] at p
  exact p.of_prod_left ((PreservesOrientation.identity openIntervalOrientation).pointwise t) rf

def Products.halfHeight : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩

lemma Boundary.positive_boundary_iff (rf : A.atlas.LocalDiffeo B.atlas f) :
    PreservesOrientation u (Orientation.boundary M v) f ↔
    PreservesOrientation (rightFirst u openIntervalOrientation).neg v (M.manifold.innerCollar ∘
        Prod.map f id) :=
  ⟨fun h => positive_of fun _ => (Boundary.positiveAt_boundary_iff M u v (rf _)).mp (h.pointwise _),
   fun h => positive_of fun x =>
     (Boundary.positiveAt_boundary_iff M u v (rf x)).mpr (h.pointwise (x, Products.halfHeight))⟩

lemma Boundary.boundaryOrientation_eq_of_collar (w : Orientation.Field B)
    (h : PreservesOrientation (rightFirst w openIntervalOrientation).neg v M.manifold.innerCollar) :
    Orientation.boundary M v = w :=
  (PreservesOrientation.identity _).uniq ((Boundary.positive_boundary_iff M w v
        B.atlas.id_local).mpr h)

end test

section product
variable {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}
  [T2Space A.X] [SecondCountableTopology A.X]

def Products.productBody (A : OpenManifold m) [T2Space A.X] [SecondCountableTopology A.X]
    (M : RegionOver B) : RegionOver (A.prod B) :=
  ⟨_, CollaredManifold.prodLeft A M.manifold⟩

lemma Products.productBody_rise (M : RegionOver B) :
    (Products.productBody A M).manifold.innerCollar =
      Prod.map id M.manifold.innerCollar ∘ Equiv.prodAssoc A.X B.X OpenUnit := by
  funext z
  apply (Products.productBody A M).manifold.inner.open_emb.injective
  rw [(Products.productBody A M).manifold.map_innerCollar]
  exact Prod.ext rfl (M.manifold.map_innerCollar (z.1.2, z.2)).symm

lemma Products.boundaryOrientation_rightFirst (u : Orientation.Field A) (M : RegionOver B)
    (w : Orientation.Field M.manifold.inner.domain) :
    Orientation.boundary (Products.productBody A M) (rightFirst u w) =
      rightFirst u (Orientation.boundary M w) := by
  apply Boundary.boundaryOrientation_eq_of_collar
  rw [Products.productBody_rise]
  have h := (PreservesOrientation.identity u).prod (positive_innerCollar M w)
  rw [withOpenInterval_eq, rightFirst_neg_right] at h
  exact (positive_assoc u (Orientation.boundary M w) openIntervalOrientation).neg.comp h

lemma Products.boundaryOrientation_leftFirst (u : Orientation.Field A) (M : RegionOver B)
    (w : Orientation.Field M.manifold.inner.domain) :
    Orientation.boundary (Products.productBody A M) (leftFirst u w) =
      withSign (Even m) (leftFirst u (Orientation.boundary M w)) := by
  apply Boundary.boundaryOrientation_eq_of_collar
  rw [Products.productBody_rise, rightFirst_withSign_left]
  have h := (PreservesOrientation.identity u).leftProd (positive_innerCollar M w)
  rw [withOpenInterval_eq, leftFirst_neg_right] at h
  have e := positive_assoc_mixed u (Orientation.boundary M w) openIntervalOrientation
  rw [Nat.mul_one] at e
  exact (e.withSignL _).neg.comp h

end product

lemma Surface.positive_slab (D : CollarWidth) :
    PreservesOrientation (rightFirst circleOrientation bandOrientation) Orientation.complexOrientation
      D.outward := by
  have scale := positive_real_scale D.positive.ne'
  rw [withSign_yes _ D.positive] at scale
  exact ((PreservesOrientation.identity circleOrientation).prod
    (positive_band_val.comp scale)).comp positive_spin

lemma Surface.negative_ring (D : CollarWidth) :
    PreservesOrientation (rightFirst circleOrientation bandOrientation).neg Orientation.complexOrientation
      D.inward := by
  have a := (PreservesOrientation.identity circleOrientation).prod Products.negative_band_reflect
  rw [rightFirst_neg_right] at a
  exact a.negL.comp (Surface.positive_slab D)

section disk
variable (D : CollarWidth)

abbrev Surface.discBody : RegionOver smoothCircle := ⟨_, D.collaredDisk⟩

abbrev Surface.disc_inner (x : D.collaredDisk.inner.domain.X) : ℂ := (D.collaredDisk.inner.f x).val

lemma Surface.disc_inner_emb : IsOpenEmbedding (Surface.disc_inner D) :=
  D.oneSidedRegion.inside.isOpen.isOpenEmbedding_subtypeVal

def Surface.discOrientation : Orientation.Field D.collaredDisk.inner.domain :=
  pullOrientation (B := smoothPlane) (f := Surface.disc_inner D)
    (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) D.oneSidedRegion.inside)
    Orientation.complexOrientation

lemma Surface.positive_disc :
    PreservesOrientation (Surface.discOrientation D) Orientation.complexOrientation (Surface.disc_inner D) :=
  positive_pullOrientation _ _

lemma Surface.disc_boundaryOrientation :
    Orientation.boundary (Surface.discBody D) (Surface.discOrientation D) = circleOrientation := by
  apply Boundary.boundaryOrientation_eq_of_collar
  apply (Surface.positive_disc D).of_comp_left (Surface.disc_inner_emb D).injective
  have e : Surface.disc_inner D ∘ (Surface.discBody D).manifold.innerCollar =
      D.inward ∘ Prod.map id posBand := by
    funext z
    exact congrArg Subtype.val (D.collaredDisk.map_innerCollar z)
  rw [e]
  exact ((PreservesOrientation.identity circleOrientation).prod
      Products.positive_intervalIncl).neg.comp (Surface.negative_ring D)

end disk

section sphere

lemma Surface.positive_chart (C : DiskChart smoothStructure) (h : IsLocalBiholomorph C.map) :
    PreservesOrientation (Surface.complexOrientation (openDisk C.radius)) Surface.sphereOrientation
      C.map :=
  Surface.positive_of_holomorphicChart h

lemma Surface.positive_frame (C : DiskChart smoothStructure) (h : IsLocalBiholomorph C.map) :
    PreservesOrientation (rightFirst circleOrientation bandOrientation) Surface.sphereOrientation
      C.collar := by
  have v :=
    Surface.positive_of_holomorphicChart (localBiholomorph_open_inclusion (openDisk C.radius))
  have hr :
      PreservesOrientation (rightFirst circleOrientation bandOrientation)
        (Surface.complexOrientation _) C.annulusMap :=
    v.of_comp_left Subtype.val_injective (Surface.positive_slab C.collarWidth)
  exact hr.comp (Surface.positive_chart C h)

variable {ι : Type} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
  (P : DiskFamily smoothStructure ι)

attribute [local instance] Surface.orb_secondCountable

abbrev Surface.puncturedSphereBody : RegionOver (DiskFamily.boundaryCircles ι) :=
  ⟨_, P.collaredSurface⟩

abbrev Surface.punch_inner (x : P.collaredSurface.inner.domain.X) : RiemannSphere :=
  (P.collaredSurface.inner.f x).val

lemma Surface.punch_inner_emb : IsOpenEmbedding (Surface.punch_inner P) :=
  P.oneSidedRegion.inside.isOpen.isOpenEmbedding_subtypeVal

def Surface.puncturedSphereOrientation : Orientation.Field P.collaredSurface.inner.domain :=
  pullOrientation (B := smoothSphere) (f := Surface.punch_inner P)
    (SmoothStructure.localDiffeoAt_inclusion (A := smoothStructure) P.oneSidedRegion.inside)
      Surface.sphereOrientation

lemma Surface.positive_punch :
    PreservesOrientation (Surface.puncturedSphereOrientation P) Surface.sphereOrientation
      (Surface.punch_inner P) :=
  positive_pullOrientation _ _

lemma Surface.negative_punch_leg (h : Pants.HolomorphicCharts P) (i : ι) :
    PreservesOrientation circleOrientation.neg (Orientation.boundary (Surface.puncturedSphereBody P)
        (Surface.puncturedSphereOrientation P)) (Prod.mk i) := by
  apply (Boundary.positive_boundary_iff _ _ _ (DiscreteProduct.includeFiber_local circleStructure
        i)).mpr
  apply (Surface.positive_punch P).of_comp_left (Surface.punch_inner_emb P).injective
  have e :
      Surface.punch_inner P ∘ (Surface.puncturedSphereBody P).manifold.innerCollar ∘
        Prod.map (DiscreteProduct.includeFiber Circle i) id =
      (P.chart i).collar ∘ Prod.map id posBand := by
    funext z
    exact congrArg Subtype.val (P.collaredSurface.map_innerCollar _)
  rw [e, rightFirst_neg_left, AtlasOrientation.neg_neg]
  exact ((PreservesOrientation.identity circleOrientation).prod Products.positive_intervalIncl).comp
    (Surface.positive_frame _ (h i))

end sphere

/-! ## Port sign propagation -/

section pipe
variable {n : ℕ} {T : OpenManifold n}

lemma Products.pipe_riseL :
    (Cylinder.manifold T).innerCollar ∘ Prod.map Sum.inl id = Prod.map id ClosedBand.innerLeft := by
  funext z
  apply (Cylinder.manifold T).inner.open_emb.injective
  exact (Cylinder.manifold T).map_innerCollar _

lemma Products.pipe_riseR :
    (Cylinder.manifold T).innerCollar ∘ Prod.map Sum.inr id =
      Prod.map id ClosedBand.innerRight := by
  funext z
  apply (Cylinder.manifold T).inner.open_emb.injective
  exact (Cylinder.manifold T).map_innerCollar _

lemma Products.positive_lowerCollar :
    PreservesOrientation openIntervalOrientation bandOrientation ClosedBand.innerLeft :=
  positive_band_val.of_comp_left Subtype.val_injective
    (positive_pos_val.comp
      (positive_real (f := fun x => x-1) (contDiff_id.sub contDiff_const)
        (fun _ => by simp)))

lemma Products.negative_upperCollar :
    PreservesOrientation openIntervalOrientation bandOrientation.neg ClosedBand.innerRight :=
  Products.positive_lowerCollar.comp Products.negative_band_reflect

abbrev Products.cylinderBody (T : OpenManifold n) [T2Space T.X] [SecondCountableTopology T.X] :
    RegionOver (Cylinder.boundary T) :=
  ⟨_, Cylinder.manifold T⟩

variable [T2Space T.X] [SecondCountableTopology T.X]

lemma Products.negative_pipe_left (u : Orientation.Field T) :
    PreservesOrientation u.neg (Orientation.boundary (Products.cylinderBody T) (withBand u))
      Sum.inl := by
  apply (Boundary.positive_boundary_iff _ _ _ (T.atlas.localDiffeo_inl T.atlas)).mpr
  rw [rightFirst_neg_left, AtlasOrientation.neg_neg]
  change PreservesOrientation _ _ ((Cylinder.manifold T).innerCollar ∘ _)
  rw [Products.pipe_riseL, withBand_eq]
  exact (PreservesOrientation.identity u).prod Products.positive_lowerCollar

lemma Products.positive_pipe_right (u : Orientation.Field T) :
    PreservesOrientation u (Orientation.boundary (Products.cylinderBody T) (withBand u))
      Sum.inr := by
  apply (Boundary.positive_boundary_iff _ _ _ (T.atlas.localDiffeo_inr T.atlas)).mpr

  change PreservesOrientation _ _ ((Cylinder.manifold T).innerCollar ∘ _)
  rw [Products.pipe_riseR, withBand_eq, ← rightFirst_neg_right]
  exact (PreservesOrientation.identity u).prod Products.negative_upperCollar.negL

end pipe

lemma Boundary.positive_iff_on_boundary {n : ℕ} {A B T : OpenManifold n} (M : RegionOver A)
    (N : RegionOver B)
    {u : Orientation.Field M.manifold.inner.domain} {v : Orientation.Field N.manifold.inner.domain}
      {w : Orientation.Field T}
    {f : T.X → A.X} {g : T.X → B.X} {j : M.manifold.inner.domain.X → N.manifold.inner.domain.X}
    (conn : PreconnectedSpace M.manifold.inner.domain.X) (nt : Nonempty T.X)
    (hf : PreservesOrientation w (Orientation.boundary M u) f)
    (rg : T.atlas.LocalDiffeo B.atlas g)
    (rj : M.manifold.inner.domain.atlas.LocalDiffeo N.manifold.inner.domain.atlas j)
    (e : ∀ x t, N.manifold.innerCollar (g x, t) = j (M.manifold.innerCollar (f x, t))) :
    PreservesOrientation u v j ↔ PreservesOrientation w (Orientation.boundary N v) g := by
  have hp := (Boundary.positive_boundary_iff M w u hf.regular).mp hf
  have eq : N.manifold.innerCollar ∘ Prod.map g id = j ∘ M.manifold.innerCollar ∘ Prod.map f id :=
    funext fun _ => e _ _
  rw [Boundary.positive_boundary_iff N w v rg, eq]
  constructor
  · exact hp.comp
  intro h
  obtain ⟨x⟩ := nt
  exact ((hp.pointwise (x, Products.halfHeight)).of_comp_right (h.pointwise _)).everywhere rj conn

lemma Boundary.positive_comp_iff {n : ℕ} {A B C : OpenManifold n}
    {u : Orientation.Field A} {v : Orientation.Field B} {w : Orientation.Field C}
    {f : A.X → B.X} {g : B.X → C.X}

    (rf : A.atlas.LocalDiffeo B.atlas f) (hg : PreservesOrientation v w g) :
    PreservesOrientation u v f ↔ PreservesOrientation u w (g ∘ f) :=
  ⟨fun hf => hf.comp hg, fun h => positive_of fun x =>
    (hg.pointwise _).of_comp_left_regular (rf x) (h.pointwise x)⟩

lemma Boundary.positive_neg_iff {n : ℕ} {A B : OpenManifold n}
    {u : Orientation.Field A} {v : Orientation.Field B} {f : A.X → B.X} :
    PreservesOrientation u.neg v.neg f ↔ PreservesOrientation u v f := by
  refine ⟨fun h => ?_, PreservesOrientation.neg⟩
  simpa only [AtlasOrientation.neg_neg] using h.neg

end

end OAI.Geometry.Manifold.Orientation

namespace OAI.Geometry.Manifold.Surface.PunctureCharts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology Metric
open Gluing Cutting
open Surface RiemannSphere Holomorphic ChartExtension

open scoped _root_.Manifold ContDiff

private lemma deploy {p : ℂ → RiemannSphere} (inj : Injective p) (hp : IsLocalBiholomorph p)
    {f : planeStructure.Diffeo planeStructure} {r : ℝ} (hf : FixesExterior f r) :
    ∃ g, Orientation.PreservesOrientation Orientation.Surface.sphereOrientation
      Orientation.Surface.sphereOrientation g ∧ Bijective g ∧
      g ∘ p = p ∘ f ∧
      ∀ x ∉ p '' closedBall 0 r, g =ᶠ[𝓝 x] id := by
  let g := extend p (p ∘ f) id
  have val (z) : g (p z) = p (f z) := inj.extend_apply ..
  have off {x} (hx : x ∉ range p) : g x = x := by
    unfold g extend; rw [dite_eq_right (show ¬ ∃ a, p a = x from hx)]; rfl
  have out {x} (hx : x ∉ p '' closedBall 0 r) : g =ᶠ[𝓝 x] id := by
    have ct : Continuous p :=
      continuous_iff_continuousAt.mpr fun z => (hp z).contMDiffAt.continuousAt
    filter_upwards [((isCompact_closedBall (0 : ℂ) r).image ct).isClosed.isOpen_compl.mem_nhds hx]
      with y hy
    by_cases h : y ∈ range p
    · obtain ⟨z, rfl⟩ := h
      have k : z ∉ closedBall (0 : ℂ) r := fun l => hy ⟨z, l, rfl⟩
      rw [mem_closedBall, dist_zero_right, not_le] at k
      rw [val, hf z k.le, id_eq]
    exact off h

  have pf :
      Orientation.PreservesOrientation Orientation.complexOrientation Orientation.complexOrientation
        f := by
    let z : ℂ := Complex.ofReal (r+1)
    have hz : r < ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact (lt_add_one r).trans_le (le_abs_self _)
    have h :
        Orientation.PreservesOrientationAt Orientation.complexOrientation
          Orientation.complexOrientation f z := by
      apply ((Orientation.PreservesOrientation.identity _).pointwise _).germ
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
      exact (hf y (le_of_lt hy)).symm
    exact h.everywhere f.isLocalDiffeomorph (inferInstanceAs (PreconnectedSpace ℂ))
  have pp :
      Orientation.PreservesOrientation Orientation.complexOrientation
        Orientation.Surface.sphereOrientation p :=
    Orientation.Surface.positive_of_holomorphicChart hp
  refine ⟨g, Orientation.positive_of fun x => ?_, ⟨?_, ?_⟩, funext val, fun _ h => out h⟩
  · by_cases h : x ∈ range p
    · obtain ⟨z, rfl⟩ := h
      apply (pp.pointwise z).of_comp_right
      rw [show g ∘ p = p ∘ f from funext val]
      exact (pf.comp pp).pointwise _
    exact ((Orientation.PreservesOrientation.identity _).pointwise _).germ
      (out (fun h' => h (image_subset_range _ _ h'))).symm
  · apply LeftInverse.injective (g := extend p (p ∘ f.symm) id)
    intro x
    by_cases h : x ∈ range p
    · obtain ⟨z, rfl⟩ := h
      rw [val, inj.extend_apply, comp_apply, Diffeomorph.symm_apply_apply]
    rw [off h]
    unfold extend; rw [dite_eq_right (show ¬ ∃ a, p a = x from h)]; rfl
  · intro x
    by_cases h : x ∈ range p
    · obtain ⟨z, rfl⟩ := h
      exact ⟨p (f.symm z), by rw [val, Diffeomorph.apply_symm_apply]⟩
    exact ⟨x, off h⟩

lemma centered (x : RiemannSphere) :
    ∃ p : ℂ → RiemannSphere, IsLocalBiholomorph p ∧ Injective p ∧ p 0 = x := by
  obtain ⟨f, h⟩ := RiemannSphere.exists_aut_to_infty x
  exact ⟨f.symm ∘ ofReciprocal, localBiholomorph_comp localBiholomorph_ofReciprocal
      f.symm.isLocalDiffeomorph,
    f.symm.injective.comp isOpenEmbedding_ofReciprocal.injective, by rw [comp_apply, ofReciprocal_zero, ← h,
      Diffeomorph.symm_apply_apply]⟩

lemma clear_connected {s : Set RiemannSphere} (hs : s.Finite) :
    IsPreconnected sᶜ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · rw [compl_empty]; exact isPreconnected_univ
  obtain ⟨f, h⟩ := RiemannSphere.exists_aut_to_infty x
  let p := f.symm ∘ ofComplex
  have cont : Continuous p :=
    f.symm.continuous.comp isOpenEmbedding_ofComplex.continuous
  have fin := hs.preimage (f.symm.injective.comp isOpenEmbedding_ofComplex.injective).injOn
  have e : p '' (p ⁻¹' s)ᶜ = sᶜ := by
    refine Subset.antisymm (image_preimage_subset p sᶜ) fun y hy => ?_
    obtain ⟨z, hz⟩ := (eq_infty_or_mem_range (f y)).resolve_left fun l =>
      hy ((f.injective (l.trans h.symm)).symm ▸ hx)
    have v : p z = y := by simp [p,hz]
    exact ⟨z, show p z ∈ sᶜ from v.symm ▸ hy, v⟩
  rw [← e]
  exact (fin.countable.isConnected_compl_of_one_lt_rank (by simp)).2.image p cont.continuousOn

def affineDiffeo (c k : ℂ) (h : k ≠ 0) : Diffeomorph complexModel complexModel ℂ ℂ ∞ where
  toFun z := c + k*z
  invFun z := (z-c)/k
  left_inv := by intro z; dsimp only; field_simp; ring
  right_inv := by intro z; dsimp only; field_simp; ring
  contMDiff_toFun := by
    change ContMDiff complexModel complexModel ∞ (fun z : ℂ => c + k*z)
    apply ContDiff.contMDiff; fun_prop
  contMDiff_invFun := by
    change ContMDiff complexModel complexModel ∞ (fun z : ℂ => (z-c)/k)
    apply ContDiff.contMDiff; fun_prop

lemma holomorphic_affine (c : ℂ) {k : ℂ} (h : k ≠ 0) :
    IsLocalBiholomorph (fun z : ℂ => c + k*z) := (affineDiffeo c k h).isLocalDiffeomorph

lemma holomorphic_shift (c : ℂ) : IsLocalBiholomorph (fun z : ℂ => c+z) := by
  simpa using holomorphic_affine c one_ne_zero

private def MovableAway (s : Set RiemannSphere) (x y : RiemannSphere) : Prop :=
  ∃ g, Orientation.PreservesOrientation Orientation.Surface.sphereOrientation
    Orientation.Surface.sphereOrientation g ∧ Bijective g ∧
    (∀ z ∈ s, g =ᶠ[𝓝 z] id) ∧ g x = y ∧ IsLocalBiholomorphAt g x

private lemma MovableAway.trans {s} {x y z} (a : MovableAway s x y) (b : MovableAway s y z) :
    MovableAway s x z := by
  obtain ⟨g, p, i, k, rfl, h⟩ := a
  obtain ⟨g', p', i', k', rfl, h'⟩ := b
  refine ⟨_, p.comp p', i'.comp i, fun z hz => ?_, rfl, localBiholomorphAt_comp h h'⟩
  filter_upwards [k z hz, k' z hz] with u e e'
  rw [comp_apply, e, id_eq, e', id_eq]

private lemma near_movableAway {s : Set RiemannSphere} (hs : s.Finite) {x} (hx : x ∉ s) :
    ∀ᶠ y in 𝓝 x, MovableAway s x y ∧ MovableAway s y x := by
  obtain ⟨p, hp, ip, rfl⟩ := centered x
  obtain ⟨R, pos, gap⟩ := Metric.mem_nhds_iff.mp
    ((hp 0).contMDiffAt.continuousAt
      (hs.isClosed.isOpen_compl.mem_nhds (show p 0 ∈ sᶜ from hx)))
  have hr : 0 < R/2 := by positivity
  obtain ⟨f, still, germ⟩ := extend_scalar (-1) (by norm_num) (R/2) hr
  have neg : IsLocalBiholomorph (Neg.neg : ℂ → ℂ) := by
    have := holomorphic_affine 0 (show (-1 : ℂ) ≠ 0 by norm_num)
    simpa using this
  have close : ∀ᶠ c in 𝓝 (0 : ℂ), f =ᶠ[𝓝 c] Neg.neg := by
    have ff : f =ᶠ[𝓝 (0:ℂ)] Neg.neg := by simpa using germ
    exact eventually_eventually_nhds.mpr ff
  have tend : Tendsto Neg.neg (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa [ContinuousAt] using continuous_neg.continuousAt (x := (0 : ℂ))
  let m := fun c : ℂ => c+c
  have om : IsOpenMap m := by
    have l := holomorphic_affine 0 (show (2 : ℂ) ≠ 0 by norm_num)
    simpa only [zero_add, two_mul] using l.isOpenMap

  have l : 𝓝 (p 0) ≤ Filter.map (p ∘ m) (𝓝 0) := by
    simpa only [comp_apply, m, add_zero] using (hp.isOpenMap.comp om).nhds_le 0
  apply l
  rw [Filter.mem_map]
  filter_upwards [ball_mem_nhds (0 : ℂ) hr, close, tend close] with c hc h k
  let q := p ∘ (c + ·)
  have hq : IsLocalBiholomorph q := localBiholomorph_comp (holomorphic_shift c) hp
  obtain ⟨g, a, b, e, u⟩ := deploy (ip.comp (add_right_injective _)) hq still
  have avoids (x) (hx : x ∈ s) : g =ᶠ[𝓝 x] id := by
    apply u
    rintro ⟨z, hz, rfl⟩
    exact gap (show c+z ∈ ball (0 : ℂ) R by
      rw [mem_ball, dist_zero_right] at hc ⊢
      rw [mem_closedBall, dist_zero_right] at hz
      linarith [norm_add_le c z]) hx
  have way (d : ℂ) (hd : f =ᶠ[𝓝 d] Neg.neg) : MovableAway s (q d) (q (-d)) := by
    refine ⟨g, a, b, avoids, ?_, localBiholomorphAt_of_comp (hq d) ?_⟩
    · rw [← comp_apply (f := g) (g := q), e, comp_apply, hd.eq_of_nhds]
    · rw [e]
      exact localBiholomorphAt_comp (localBiholomorphAt_congr (neg d) hd.symm) (hq _)
  change MovableAway s (p 0) (q c) ∧ MovableAway s (q c) (p 0)
  rw [show p 0 = q (-c) from congrArg p (add_neg_cancel c).symm]
  exact ⟨by simpa using way (-c) k, way c h⟩

private lemma movableAway {s : Set RiemannSphere} (hs : s.Finite) {x y} (hx : x ∉ s) (hy : y ∉ s) :
    MovableAway s x y :=
  ((clear_connected hs).induction₂ (fun x y => MovableAway s x y ∧ MovableAway s y x)
    (fun _ h => (near_movableAway hs h).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ a b => ⟨a.1.trans b.1, b.2.trans a.2⟩)
    (fun _ _ _ _ => And.symm) hx hy).1

private lemma fix_germ {s : Set RiemannSphere} (hs : s.Finite) {x : RiemannSphere} (hx : x ∉ s)
    {l : RiemannSphere → RiemannSphere} (hl : IsLocalBiholomorphAt l x) (fix : l x = x) :
    ∃ g, Orientation.PreservesOrientation Orientation.Surface.sphereOrientation
      Orientation.Surface.sphereOrientation g ∧ Bijective g ∧
      (∀ z ∈ s, g =ᶠ[𝓝 z] id) ∧ g =ᶠ[𝓝 x] l := by
  obtain ⟨p, hp, ip, rfl⟩ := centered x
  let ip0 := (hp 0).localInverse
  have hi : IsLocalBiholomorphAt ip0 (p 0) := (hp 0).localInverse_isLocalDiffeomorphAt
  have right : p ∘ ip0 =ᶠ[𝓝 (p 0)] id := (hp 0).localInverse_eventuallyEq_right
  let f := ip0 ∘ l ∘ p
  have hf : IsLocalBiholomorphAt f 0 :=
    localBiholomorphAt_comp (localBiholomorphAt_comp (hp 0) hl) (by rw [comp_apply, fix]; exact hi)

  have fzero : f 0 = 0 := by
    dsimp only [f, comp_apply]
    rw [fix]
    exact ip right.eq_of_nhds
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hp 0).contMDiffAt.continuousAt (hs.isClosed.isOpen_compl.mem_nhds hx))
  have df : HasDerivAt f (deriv f 0) 0 :=
    (hf.contMDiffAt.contDiffAt.differentiableAt (by simp)).hasDerivAt
  obtain ⟨φ, a, b⟩ := isLocalDiffeomorphAt_real hf
  obtain ⟨w, still, germ⟩ := Bump.extend_germ f φ.source (φ.open_source.mem_nhds a)
    (fun z hz => ((φ.contMDiffOn.congr b).contMDiffAt
      (φ.open_source.mem_nhds hz)).contDiffAt)
    (deriv_ne_zero hf) fzero df r hr
  obtain ⟨g, d, e, v, out⟩ := deploy ip hp still
  refine ⟨g, d, e, fun z hz => out z ?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩; exact h hy hz
  apply hp.isOpenMap.nhds_le 0
  have tend : Tendsto (l ∘ p) (𝓝 0) (𝓝 (p 0)) :=
    (show (l ∘ p) 0 = p 0 from fix) ▸ (localBiholomorphAt_comp (hp 0) hl).contMDiffAt.continuousAt
  rw [mem_map]
  filter_upwards [germ, tend right] with t et rt
  change (g ∘ p) t = l (p t)
  rw [v, comp_apply, et]
  exact rt

private lemma direct {s : Set RiemannSphere} (hs : s.Finite)
    {p q : ℂ → RiemannSphere} (hp : IsLocalBiholomorphAt p 0) (hq : IsLocalBiholomorphAt q 0)
    (hx : p 0 ∉ s) (hy : q 0 ∉ s) :
    ∃ g, Orientation.PreservesOrientation Orientation.Surface.sphereOrientation
      Orientation.Surface.sphereOrientation g ∧ Bijective g ∧
      (∀ z ∈ s, g =ᶠ[𝓝 z] id) ∧ g ∘ p =ᶠ[𝓝 0] q := by
  obtain ⟨g, a, b, u, e, h⟩ := movableAway hs hx hy
  let c := g ∘ p
  have hc : IsLocalBiholomorphAt c 0 := localBiholomorphAt_comp hp h
  let r := hc.localInverse
  have left : r ∘ c =ᶠ[𝓝 0] id := hc.localInverse_eventuallyEq_left
  have z : r (c 0) = 0 := left.eq_of_nhds
  have reg : IsLocalBiholomorphAt (q ∘ r) (c 0) :=
    localBiholomorphAt_comp hc.localInverse_isLocalDiffeomorphAt (by rw [z]; exact hq)
  obtain ⟨k, a', b', u', v⟩ := fix_germ hs
    ((show c 0 = q 0 from e).symm ▸ hy) reg (by rw [comp_apply, z]; exact e.symm)
  refine ⟨_, a.comp a', b'.comp b, fun z hz => ?_, ?_⟩
  · filter_upwards [u z hz, u' z hz] with w i j
    simpa only [comp_apply, i, id_eq] using j
  · change k ∘ c =ᶠ[𝓝 0] q
    exact (v.comp_tendsto hc.contMDiffAt.continuousAt).trans (left.fun_comp q)

variable {ι : Type} [Finite ι]
  {p q : ι → ℂ → RiemannSphere}

private lemma disjoint_align (hp : ∀ i, IsLocalBiholomorphAt (p i) 0)
    (hq : ∀ i, IsLocalBiholomorphAt (q i) 0)
    (ip : Injective fun i => p i 0) (iq : Injective fun i => q i 0)
    (d : ∀ i j, p i 0 ≠ q j 0) :
    ∃ g, Orientation.PreservesOrientation Orientation.Surface.sphereOrientation
      Orientation.Surface.sphereOrientation g ∧ Bijective g ∧
      ∀ i, g ∘ p i =ᶠ[𝓝 0] q i := by
  suffices h :
      ∀ s : Set ι, ∃ g, Orientation.PreservesOrientation Orientation.Surface.sphereOrientation
        Orientation.Surface.sphereOrientation g ∧ Bijective g ∧
      (∀ i ∈ s, g ∘ p i =ᶠ[𝓝 0] q i) ∧
      (∀ i ∉ s, g ∘ p i =ᶠ[𝓝 0] p i) by
    obtain ⟨g, a, b, c, _⟩ := h univ
    exact ⟨g, a, b, fun i => c i trivial⟩
  intro s
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty =>
    exact ⟨id, .identity _, bijective_id, fun _ h => h.elim, fun _ _ => .rfl⟩
  | @insert i s hi hs ih =>
    obtain ⟨g, a, b, c, e⟩ := ih
    let t := ((fun j => q j 0) '' s) ∪
      ((fun j => p j 0) '' (insert i s)ᶜ)
    have ft : t.Finite := (hs.image _).union ((toFinite _).image _)

    have xp : p i 0 ∉ t := by
      rintro (⟨j,_,E⟩|⟨j,hj,E⟩)
      · exact d _ _ E.symm
      · exact hj (Or.inl (ip E))
    have xq : q i 0 ∉ t := by
      rintro (⟨j,hj,E⟩|⟨j,_,E⟩)
      · exact hi (iq E ▸ hj)
      · exact d _ _ E
    obtain ⟨k, a', b', u, v⟩ := direct ft (hp i) (hq i) xp xq
    refine ⟨_, a.comp a', b'.comp b, ?_, fun j hj => ?_⟩
    · rintro j (rfl|hj)
      · exact ((e _ hi).fun_comp k).trans v
      exact ((c _ hj).fun_comp k).trans
        ((u (q j 0) (Or.inl ⟨_, hj, rfl⟩)).comp_tendsto
          (hq j).contMDiffAt.continuousAt)
    · exact ((e j (fun l => hj (Or.inr l))).fun_comp k).trans
        ((u (p j 0) (Or.inr ⟨_, hj, rfl⟩)).comp_tendsto
          (hp j).contMDiffAt.continuousAt)

lemma align (hp : ∀ i, IsLocalBiholomorphAt (p i) 0) (hq : ∀ i, IsLocalBiholomorphAt (q i) 0)
    (ip : Injective fun i => p i 0) (iq : Injective fun i => q i 0) :
    ∃ g, Orientation.PreservesOrientation Orientation.Surface.sphereOrientation
      Orientation.Surface.sphereOrientation g ∧ Bijective g ∧
      ∀ i, g ∘ p i =ᶠ[𝓝 0] q i := by
  let s := range (fun i => p i 0) ∪ range (fun i => q i 0)
  let a : ℕ ↪ ↥(sᶜ) :=
    ((finite_range _).union (finite_range _)).infinite_compl.natEmbedding _
  obtain ⟨b, hb⟩ := Countable.exists_injective_nat ι
  choose r hr _ e using fun i => centered (a (b i))
  have inj : Injective (fun i => r i 0) := fun i j h =>
    hb (a.injective (Subtype.ext ((e i).symm.trans (h.trans (e j)))))
  obtain ⟨g, d, f, v⟩ := disjoint_align hp (fun i => hr i _) ip inj fun i j h =>
    (a (b j)).property (Or.inl ⟨i, h.trans (e j)⟩)
  obtain ⟨k, d', f', v'⟩ := disjoint_align (fun i => hr i _) hq inj iq fun i j h =>
    (a (b i)).property (Or.inr ⟨j, h.symm.trans (e i)⟩)
  exact ⟨_, d.comp d', f'.comp f, fun i => ((v i).fun_comp k).trans (v' i)⟩

end

end OAI.Geometry.Manifold.Surface.PunctureCharts
