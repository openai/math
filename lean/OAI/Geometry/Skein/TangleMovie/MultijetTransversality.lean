import OAI.Geometry.Manifold.Transversality
import OAI.Geometry.Skein.Projection.Subdivision
import OAI.Geometry.Skein.TangleMovie.JetInterpolation

/-!
A finite-dimensional family of perturbations supported in a prescribed region realizes independent
jets. Almost every perturbation makes the jet tests transverse to zero.
-/

/-! ## Allowed motion -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

structure PerturbationRegion where
  a : ℝ
  b : ℝ
  times : Set ℝ
  positions : Set ℝ
  times_subset : times ⊆ Ioo a b
  isOpen_times : IsOpen times
  isOpen_positions : IsOpen positions

def PerturbationRegion.region (A : PerturbationRegion) : Set SpaceTime :=
  (Prod.fst ⁻¹' A.times) ∩ (dx ⁻¹' A.positions)

lemma PerturbationRegion.isOpen_region (A : PerturbationRegion) : IsOpen A.region :=
  (A.isOpen_times.preimage continuous_fst).inter (A.isOpen_positions.preimage dx.continuous)

structure RegularOutside (W : FramedSurface) (A : PerturbationRegion) : Prop where
  movie : AdmissibleMovie W A.a A.b
  regular_slice (t : ℝ) (u : t ∈ Icc A.a A.b) (i : t ∉ A.times) : W.genericSlice t
  regular_seam (x : ℝ) (w : x ∉ A.positions) : W.regularSide A.a A.b x

structure SupportedIsotopy (A : PerturbationRegion) (f : ℝ→SpaceTime→SpaceTime) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry f)
  diffeomorphism(t : ℝ) : SmoothInvertible (f t)
  fixes_outside(t : ℝ) (p : SpaceTime) (d : p ∉ A.region) :
    f t p = p ∧ fderiv ℝ (f t) p = .id ℝ SpaceTime
  compact_support : ∃K : Set SpaceTime, IsCompact K ∧ ∀ t p, p ∉ K→ f t p = p
  at_zero : f 0 = id

variable {A : PerturbationRegion} {W : FramedSurface} {f : ℝ→SpaceTime→SpaceTime}

namespace SupportedIsotopy

lemma regularMovie (r : SupportedIsotopy A f) (h : RegularOutside W A) (t : ℝ) :
    RegularMovie (fun u => W.pullback (f u)) t A.a A.b := by
  obtain ⟨K, k, m⟩ := r.compact_support
  apply RegularMovie.pullback_spatial (σ := fun _ : ℝ => W) h.movie.sits r.smooth
    (r.diffeomorphism _)
    (fun p e => (r.fixes_outside _ _ fun k => e (A.times_subset k.1)).1)
  exact ⟨_, k.image continuous_snd, Eventually.of_forall fun u p e => m _ _ fun y => e
      (mem_image_of_mem _ y)⟩

lemma regular_slice (r : SupportedIsotopy A f) (h : RegularOutside W A) (t : ℝ) (p : ℝ)
    (u : p ∈ Icc A.a A.b) (i : p ∉ A.times) :
    (W.pullback (f t)).genericSlice p := by
  rw [FramedSurface.genericSlice, slice_pullback_eq _ r.smooth
      (fun _ => (r.fixes_outside _ _ fun z => i z.1).1)]
  exact h.regular_slice p u i

lemma regular_seam (r : SupportedIsotopy A f) (h : RegularOutside W A) (t : ℝ) (x : ℝ)
    (w : x ∉ A.positions) :
    (W.pullback (f t)).regularSide A.a A.b x := by
  intro u a
  obtain ⟨D, p, g⟩ := h.regular_seam x w u a
  refine ⟨D, p, ?_, g.strictMono_y, ?_⟩
  · rw [←g.range_eq_fiber]
    exact Set.ext fun v => show f t (u, x, v) ∈ W.support ↔ (u, x, v) ∈ W.support from by
      rw [(r.fixes_outside _ _ fun e => w e.2).1]
  intro j
  apply Eq.trans _ (g.directions j)
  change signOption (vx (((W.conormal (f t _) ∘L fderiv ℝ (f t) (u, x, p j)) ∘L _))) = _
  rw [(r.fixes_outside _ _ fun e => w e.2).1, (r.fixes_outside _ _ fun e => w e.2).2]
  rfl

lemma regularOutside (r : SupportedIsotopy A f) (h : RegularOutside W A) (t : ℝ) :
    RegularOutside (W.pullback (f t)) A where
  movie := PathCondition.single (P := movieCondition ..) (r.regularMovie h t)
  regular_slice := r.regular_slice h t
  regular_seam := r.regular_seam h t

lemma comp {g : ℝ→SpaceTime→SpaceTime} (r : SupportedIsotopy A f) (s : SupportedIsotopy A g) :
    SupportedIsotopy A (fun t => f t ∘ g t) where
  smooth := r.smooth.comp (contDiff_fst.prodMk s.smooth)
  diffeomorphism t :=
    { smooth := (r.diffeomorphism t).smooth.comp (s.diffeomorphism t).smooth
      bijective := (r.diffeomorphism t).bijective.comp (s.diffeomorphism t).bijective
      surjective_fderiv := fun x => by
        rw [fderiv_comp x ((r.diffeomorphism t).smooth.differentiable (by simp) _)
          ((s.diffeomorphism t).smooth.differentiable (by simp) _)]
        exact ((r.diffeomorphism t).surjective_fderiv _).comp ((s.diffeomorphism t).surjective_fderiv _) }
  fixes_outside t p h := by
    rw [fderiv_comp p ((r.diffeomorphism t).smooth.differentiable (by simp) _)
          ((s.diffeomorphism t).smooth.differentiable (by simp) _),
      comp_apply, (s.fixes_outside t _ h).2, (s.fixes_outside t _ h).1, (r.fixes_outside t _ h).2]
    exact ⟨(r.fixes_outside t _ h).1, rfl⟩
  compact_support := by
    obtain ⟨K, k, m⟩ := r.compact_support; obtain ⟨J, j, n⟩ := s.compact_support
    exact ⟨K ∪ J, k.union j,
        fun t p e => by rw [comp_apply, n _ _ (fun i => e (.inr i)), m _ _ (fun i => e (.inl i))]⟩
  at_zero := by rw [r.at_zero,s.at_zero,id_comp]

lemma pullback_comp {g : ℝ→SpaceTime→SpaceTime} (r : SupportedIsotopy A f)
    (s : SupportedIsotopy A g) (t : ℝ) :
    (W.pullback (f t)).pullback (g t) = W.pullback (f t ∘ g t) := by
  unfold FramedSurface.pullback
  refine congrArg (FramedSurface.mk _) ?_
  funext x
  rw [fderiv_comp x ((r.diffeomorphism t).smooth.differentiable (by simp) _)
          ((s.diffeomorphism t).smooth.differentiable (by simp) _)]
  rfl

lemma total_diffeomorphism (r : SupportedIsotopy A f) :
    SmoothInvertible (fun p : ℝ×SpaceTime => (p.1, f p.1 p.2)) where
  smooth := contDiff_fst.prodMk r.smooth
  bijective := by
    constructor
    · rintro ⟨t, p⟩ ⟨s, q⟩ e
      obtain ⟨rfl, k⟩ := Prod.mk.inj e
      exact Prod.ext rfl ((r.diffeomorphism _).bijective.1 k)
    rintro ⟨t, p⟩
    obtain ⟨p, rfl⟩ := (r.diffeomorphism t).bijective.2 p
    exact ⟨(t, p), rfl⟩
  surjective_fderiv := by
    intro x
    have h := r.smooth.differentiable (by simp) x
    erw [(hasFDerivAt_fst.prodMk h.hasFDerivAt).fderiv]
    apply LinearMap.injective_iff_surjective.mp
    rw [←LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, v⟩ e
    cases show u = 0 from congrArg Prod.fst e
    refine Prod.ext rfl ?_
    change v = 0
    apply LinearMap.injective_iff_surjective.mpr (show Surjective
      (fderiv ℝ (f x.1) x.2).toLinearMap from (r.diffeomorphism _).surjective_fderiv _)

    rw [map_zero]
    change fiberDeriv (uncurry f) x v = 0
    rw [fiberDeriv_eq h]
    exact congrArg Prod.snd e

protected def invMap (r : SupportedIsotopy A f) (t : ℝ) := (r.diffeomorphism t).inverse

lemma deriv_invMap (r : SupportedIsotopy A f) (t : ℝ) (p : SpaceTime) :
    fderiv ℝ (r.invMap t) (f t p) ∘L fderiv ℝ (f t) p = .id ℝ SpaceTime := by
  unfold SupportedIsotopy.invMap
  rw [← fderiv_comp p ((r.diffeomorphism _).smooth_inverse.differentiable (by simp) _)
    ((r.diffeomorphism _).smooth.differentiable (by simp) _),
    show (r.diffeomorphism t).inverse ∘ f t = id from funext (r.diffeomorphism t).left_inv, fderiv_id]

lemma inverse (r : SupportedIsotopy A f) : SupportedIsotopy A r.invMap where
  smooth := by
    have e : uncurry r.invMap = fun w => (r.total_diffeomorphism.inverse w).2 := by
      funext w
      obtain ⟨p, rfl⟩ := r.total_diffeomorphism.bijective.2 w
      exact ((r.diffeomorphism _).left_inv _).trans (congrArg Prod.snd
          (r.total_diffeomorphism.left_inv p)).symm
    rw [e]
    exact r.total_diffeomorphism.smooth_inverse.snd
  diffeomorphism t :=
    { smooth := (r.diffeomorphism _).smooth_inverse
      bijective := (Equiv.ofBijective _ (r.diffeomorphism t).bijective).symm.bijective
      surjective_fderiv := by
        intro p y
        obtain ⟨v, rfl⟩ := (r.diffeomorphism t).bijective.2 p
        exact ⟨_, DFunLike.congr_fun (r.deriv_invMap t v) y⟩ }

  fixes_outside t p a := by
    have e := (r.diffeomorphism t).left_inv p
    have i := r.deriv_invMap t p
    rw [(r.fixes_outside _ _ a).2, (r.fixes_outside _ _ a).1] at i
    simp only [ContinuousLinearMap.comp_id] at i
    rw [(r.fixes_outside _ _ a).1] at e
    exact ⟨e, i⟩
  compact_support := by
    obtain ⟨K, k, m⟩ := r.compact_support
    refine ⟨_, k, fun t p d => ?_⟩
    have e := (r.diffeomorphism t).left_inv p
    rwa [m _ _ d] at e
  at_zero := by
    funext p
    have e := (r.diffeomorphism 0).left_inv p

    exact (congrArg (r.invMap 0) (congrFun r.at_zero p).symm).trans e

abbrev imageSurface (r : SupportedIsotopy A f) (W : FramedSurface) := W.pullback (r.invMap 1)

lemma mem_region_iff (r : SupportedIsotopy A f) (t : ℝ) (p : SpaceTime) :
    f t p ∈ A.region ↔ p ∈ A.region :=
  not_iff_not.mp ⟨fun e => (show p = f t p from
    (r.diffeomorphism t).bijective.1 (r.fixes_outside t _ e).1.symm).symm ▸ e, fun e=>by rw [(r.fixes_outside t _ e).1];exact e⟩

lemma mem_imageSurface (r : SupportedIsotopy A f) (p : SpaceTime) :
    f 1 p ∈ (r.imageSurface W).support ↔ p ∈ W.support := by
  change r.invMap 1 (f 1 p) ∈ W.support ↔ _
  rw [SupportedIsotopy.invMap, (r.diffeomorphism _).left_inv]

def pushChart (r : SupportedIsotopy A f) (c : GenericProjection.SurfaceChart W) :
    GenericProjection.SurfaceChart (r.imageSurface W) where
  domain := c.domain
  parametrization := f 1 ∘ c.parametrization
  coord := c.coord ∘ r.invMap 1
  isOpen_domain := c.isOpen_domain
  smooth_parametrization _ e := (r.diffeomorphism 1).smooth.comp_contDiffAt _ (c.smooth_parametrization _ e)
  smooth_coord q e := ContDiffAt.comp _ ((show c.parametrization q = r.invMap 1 (f 1 (c.parametrization q)) from
    ((r.diffeomorphism 1).left_inv _).symm) ▸ c.smooth_coord _ e) (r.diffeomorphism 1).smooth_inverse.contDiffAt
  mapsTo q e := (r.mem_imageSurface _).mpr (c.mapsTo _ e)
  left_inv q e := (congrArg c.coord ((r.diffeomorphism 1).left_inv _)).trans (c.left_inv _ e)
  eventually_right_inv q e := by
    have t : Tendsto (r.invMap 1) (𝓝 (f 1 (c.parametrization q))) (𝓝 (c.parametrization q)) :=
      (r.diffeomorphism 1).smooth_inverse.continuous.continuousAt.tendsto.mono_right
        (le_of_eq (congrArg nhds ((r.diffeomorphism 1).left_inv _)))
    exact (t.eventually (c.eventually_right_inv _ e)).mono fun v i a =>
      (congrArg (f 1) (i a)).trans ((r.diffeomorphism 1).right_inv v)

  rank q e := (show Surjective (W.conormal (r.invMap 1 (f 1 (c.parametrization q)))) from
    (show _ = r.invMap 1 (f 1 (c.parametrization q)) from ((r.diffeomorphism 1).left_inv _).symm) ▸ c.rank _ e).comp
     ((r.inverse.diffeomorphism 1).surjective_fderiv _)
  tangent q e m := by
    change W.conormal (r.invMap 1 (f 1 (c.parametrization q))) (fderiv ℝ (r.invMap 1) _ _) = 0
    rw [dAlong, fderiv_comp q ((r.diffeomorphism 1).smooth.differentiable (by simp) _)
      ((c.smooth_parametrization _ e).differentiableAt (by simp))]
    rw [ContinuousLinearMap.comp_apply, comp_apply,
      show fderiv ℝ (r.invMap 1) _ (fderiv ℝ (f 1) (c.parametrization q) _) = _ from
        DFunLike.congr_fun (r.deriv_invMap 1 _) _, show r.invMap 1 (f 1 (c.parametrization q)) = _ from (r.diffeomorphism 1).left_inv _]
    exact c.tangent _ e m

end SupportedIsotopy

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

/-- Parameter space $Θ$, parameterizing displacements along the chosen directions. -/
structure JetPerturbation (W : FramedSurface) (A : PerturbationRegion) (Θ E : Type)
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  displacement : Θ→SpaceTime→E
  smooth : ContDiff ℝ ∞ (uncurry displacement)
  add (x y) : displacement (x+y) = displacement x+displacement y
  smul (r : ℝ) (x) : displacement (r • x) = r • displacement x
  compact_support : ∃ K : Set SpaceTime, IsCompact K ∧ ∀ p ∉ K, ∀ θ, displacement θ p = 0
  vanishes_outside (p) (x : p ∉ A.region) (θ) : displacement θ p = 0 ∧ fderiv ℝ (displacement θ) p = 0
  jets_surjective {k : ℕ} (h : k ≤ 6) (c : Fin k→GenericProjection.SurfaceChart W) (l : ∀i, (c i).Linear)
    (v : Fin k→TransversePlane) (e : ∀i, v i ∈ (c i).domain) (k : ∀i, (c i).parametrization (v i) ∈ A.region)
    (d : Injective fun i => (c i).parametrization (v i)) : Surjective (fun θ i => jet (displacement θ ∘ (c i).parametrization) (v i))

namespace JetPerturbation
variable {W : FramedSurface} {A : PerturbationRegion}

lemma exists_family (x : RegularOutside W A)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ (Θ : Type) (_ : NormedAddCommGroup Θ) (_ : NormedSpace ℝ Θ),
      FiniteDimensional ℝ Θ ∧ Nonempty (JetPerturbation W A Θ E) := by
  have k : IsCompact (W.slab A.a A.b) := (RegularMovie.regularSlab x.movie).compact_slab.compact
  obtain ⟨ψ, g, y, e, m, v⟩ := cutoff k A.isOpen_region
  obtain ⟨Θ, i, h, u, ⟨p⟩⟩ := PolynomialFamily.exists_family E 24
  let f := fun θ z => ψ z • p.eval θ z
  refine ⟨Θ, i, h, u, ⟨{
    displacement := f
    smooth := (g.comp contDiff_snd).smul p.smooth
    add:=fun a b=>funext fun z=>by simp [f,p.add,smul_add]
    smul:=fun r a=>funext fun z=>by simp [f,p.smul,smul_comm r]
    compact_support := ⟨_, m, fun z l θ => by
      rw [show f θ z = ψ z • _ from rfl,
        show ψ z = 0 from by_contra fun j => l (subset_closure j), zero_smul]⟩
    vanishes_outside := ?_
    jets_surjective := ?_
  }⟩⟩

  · intro z l θ
    have w : ψ z = 0 := by_contra fun j => l (e j)
    have d := IsLocalMin.fderiv_eq_zero (f := ψ) (a := z)
      (Eventually.of_forall fun u => w.symm ▸ v u)
    dsimp only [f]
    erw [((g.differentiable (by simp) z).hasFDerivAt.smul
      ((p.smooth.comp (g := uncurry p.eval) (f := fun v => (θ, v)) (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) z).hasFDerivAt).fderiv,d,w]
    simp
  intro n o c a b u l r t
  obtain ⟨G, j, q⟩ :=
    interpolate_jets g c b t a u (fun i => y ⟨⟨Ioo_subset_Icc_self (A.times_subset (l i).1),
    (c i).mapsTo _ (u i)⟩, l i⟩) r
  obtain ⟨θ, z⟩ := p.represents (j.mono (by omega))
  exact ⟨θ, funext fun i => by simpa only [f, z] using q i⟩

variable {Θ E : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (p : JetPerturbation W A Θ E)

def perturb (j : E→L[ℝ]SpaceTime) (θ : Θ) := fun z => z+j (p.displacement θ z)

open Real

def isotopy (j : E→L[ℝ]SpaceTime) (θ : Θ) : ℝ→SpaceTime→SpaceTime :=
  fun t => p.perturb j (smoothTransition t • θ)

@[simp] lemma isotopy_one (j : E→L[ℝ]SpaceTime) (θ : Θ) :
    p.isotopy j θ 1=p.perturb j θ:=by simp [isotopy]

@[simp] lemma zero : p.displacement 0 = 0 := by
  have t := p.smul 0 0
  simpa using t

lemma eventually_isotopy (j : E→L[ℝ]SpaceTime) :
    ∀ᶠ θ in 𝓝 0, SupportedIsotopy A (p.isotopy j θ) := by
  obtain ⟨K, k, m⟩ := p.compact_support
  have w : ∀ᶠ θ in 𝓝 (0 : Θ), SmoothInvertible (p.perturb j θ) :=
    SmoothInvertible.supported (F := j ∘ uncurry p.displacement) (j.contDiff.comp p.smooth) (by simp)
      k (by simp only [comp_apply, uncurry]; intro t x e; rw [m _ e, map_zero])
  have z : ∀ᶠ θ in 𝓝 (0 : Θ), ∀ r ∈ Icc (0 : ℝ) 1, SmoothInvertible (p.perturb j (r • θ)) :=
    UpperCompactAt.near_uniform isCompact_Icc fun r _ =>
      (show Tendsto (fun p : Θ×ℝ => p.2 • p.1) (𝓝 (0, r)) (𝓝 0) from
        (continuousAt_snd.smul continuousAt_fst (b := ((0 : Θ), r))).tendsto.mono_right
          (le_of_eq (congrArg nhds (smul_zero r)))).eventually w

  refine z.mono fun θ l =>
    { smooth := contDiff_snd.add (j.contDiff.comp (p.smooth.comp
        (((smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const).prodMk contDiff_snd)))
      diffeomorphism := fun t => l _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
      fixes_outside := ?_
      compact_support := ⟨_, k, fun t x y => by simp [isotopy, JetPerturbation.perturb, m x y]⟩
      at_zero:=by funext; simp [isotopy,JetPerturbation.perturb] }
  intro t x i
  refine ⟨by simp [isotopy, JetPerturbation.perturb, (p.vanishes_outside _ i _).1], ?_⟩
  let u := smoothTransition t • θ
  have d : DifferentiableAt ℝ (p.displacement u) x :=
    (p.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
  change fderiv ℝ (id + j ∘ p.displacement u) x = _
  rw [(hasFDerivAt_id x|>.add (j.hasFDerivAt.comp x d.hasFDerivAt)).fderiv,
    (p.vanishes_outside _ i u).2]
  simp

/-- Shifted coordinates. -/
def projectedPerturbation (L : SpaceTime→L[ℝ]E) (θ : Θ) := fun z => L z + p.displacement θ z

lemma projection_isotopy {L : SpaceTime→L[ℝ]E} {j : E→L[ℝ]SpaceTime} (h : LeftInverse L j)
    (θ : Θ) : L ∘ p.isotopy j θ 1 = p.projectedPerturbation L θ := by
  funext z
  simp [JetPerturbation.perturb, h _, projectedPerturbation]

lemma smooth_projection (L : SpaceTime→L[ℝ]E) :
    ContDiff ℝ ∞ (uncurry (p.projectedPerturbation L)) :=
  (L.contDiff.comp contDiff_snd).add p.smooth

def perturbedJet (L : SpaceTime→L[ℝ]E) (θ : Θ) (c : GenericProjection.SurfaceChart W) :
    TransversePlane→Jet E :=
  jet (p.projectedPerturbation L θ ∘ c.parametrization)

def displacementJet (θ : Θ) (c : GenericProjection.SurfaceChart W) : TransversePlane→Jet E :=
  jet (p.displacement θ ∘ c.parametrization)

lemma smooth_perturbedJet (L : SpaceTime→L[ℝ]E) {θ : Θ} {c : GenericProjection.SurfaceChart W}
    {v : TransversePlane} (e : v ∈ c.domain) :
    ContDiffAt ℝ ∞ (uncurry (fun y => p.perturbedJet L y c)) (θ, v) :=
  contDiffAt_jet ((p.smooth_projection L).comp_contDiffAt _
    (contDiffAt_fst.prodMk ((c.smooth_parametrization _ e).comp _ contDiffAt_snd)))

lemma perturbedJet_add_smul {L : SpaceTime→L[ℝ]E} {θ τ : Θ} {r : ℝ}
    {c : GenericProjection.SurfaceChart W} {v : TransversePlane}
    (e : v ∈ c.domain) :
    p.perturbedJet L (θ+r•τ) c v = p.perturbedJet L θ c v+r•p.displacementJet τ c v := by
  have b := smoothAt_comp_chart (show ContDiff ℝ ∞ (p.projectedPerturbation L θ) from
    (p.smooth_projection L).comp (contDiff_const.prodMk contDiff_id)) e
  have d := smoothAt_comp_chart (show ContDiff ℝ ∞ (p.displacement τ) from
    p.smooth.comp (contDiff_const.prodMk contDiff_id)) e
  unfold perturbedJet displacementJet
  rw [←jet_const_smul r d,
    ←jet_add b (smoothAt_smul (Eventually.of_forall fun _ => contDiffAt_const) d)]
  congr 1
  funext
  simp [projectedPerturbation, p.add, p.smul, add_assoc]

end JetPerturbation

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open Module MeasureTheory

/-- A system of equations using k jets. $E$ coefficient space (movement), $J$ variables, $M$
equations. -/
structure JetTest (k : ℕ) (E J M : Type) where
  points : J→Fin k→TransversePlane
  condition : J→(Fin k→Jet E)→M

namespace JetTest
variable {k : ℕ} {E J M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  {W : FramedSurface} (A : PerturbationRegion) (L : SpaceTime→L[ℝ]E)
    (C : Set (GenericProjection.SurfaceChart W))
  (t : JetTest k E J M)

/-- k≤6 (simultaneous separated interpolation cap), smooth equations with good rank (very easy
to check provided linear/affine in the jet variables). -/
structure Regular : Prop where
  arity_le : k ≤ 6
  smooth_points : ∀i, ContDiff ℝ ∞ (fun w => t.points w i)
  smooth_condition : ContDiff ℝ ∞ (uncurry t.condition)
  lifts_lines (w : J) (m : M) : ∃ x, ∀(r : ℝ) y, t.condition w (y+r•x) = t.condition w y+r•m

def eval (c : Fin k→GenericProjection.SurfaceChart W) (w : J) : M :=
  t.condition w (fun i => jet (L ∘ (c i).parametrization) (t.points w i))

def ValidPoints (v : Fin k→TransversePlane) (c : Fin k→GenericProjection.SurfaceChart W) : Prop :=
  (∀i, c i ∈ C ∧ v i ∈ (c i).domain ∧ (c i).parametrization (v i) ∈ A.region) ∧
  Injective (fun i => (c i).parametrization (v i))

/-- Regular (tested when #variables=#equations). -/
def Transverse : Prop := ∀ (c : Fin k→GenericProjection.SurfaceChart W) (w : J),
  ValidPoints A C (t.points w) c→t.eval L c w = 0→Injective (fderiv ℝ (t.eval L c) w)

/-- No solutions (when #variables<#equations). -/
def AvoidsZero : Prop := ∀ (c : Fin k→GenericProjection.SurfaceChart W) (w : J),
  ValidPoints A C (t.points w) c→t.eval L c w ≠ 0

variable {A} {t} {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  (p : JetPerturbation W A Θ E)

variable (t) in
def perturbedEval (c : Fin k→GenericProjection.SurfaceChart W) (w : J) (θ : Θ) : M :=
  t.condition w (fun i => p.perturbedJet L θ (c i) (t.points w i))

lemma smooth_perturbedEval {C : Set (GenericProjection.SurfaceChart W)}
    (h : t.Regular) {w : J} {c : Fin k→GenericProjection.SurfaceChart W}
    (θ : Θ) (u : ValidPoints A C (t.points w) c) :
    ContDiffAt ℝ ∞ (uncurry (t.perturbedEval L p c)) (w, θ) := by
  let v := fun y : J×Θ => fun i => p.perturbedJet L y.2 (c i) (t.points y.1 i)
  have x : ContDiffAt ℝ ∞ v (w, θ) :=
    contDiffAt_pi.mpr fun i =>
      (p.smooth_perturbedJet L (θ := θ) (u.1 i).2.1).comp (w, θ)
        (f := fun y : J×Θ => (y.2, t.points y.1 i))
        (contDiffAt_snd.prodMk ((h.smooth_points i).comp contDiff_fst |>.contDiffAt))
  exact h.smooth_condition.comp_contDiffAt _ (contDiffAt_fst.prodMk x)

lemma surjective_deriv {C : Set (GenericProjection.SurfaceChart W)}
    (h : t.Regular) {w : J} {c : Fin k→GenericProjection.SurfaceChart W} (l : ∀i, (c i).Linear)
    (θ : Θ) (u : ValidPoints A C (t.points w) c) :
    Surjective (fderiv ℝ (uncurry (t.perturbedEval L p c)) (w, θ)) := by
  intro y
  obtain ⟨x, e⟩ := h.lifts_lines w y
  obtain ⟨s, rfl⟩ := p.jets_surjective h.arity_le c l (t.points w)
    (fun i => (u.1 i).2.1) (fun i => (u.1 i).2.2) u.2 x
  refine ⟨(0, s), GenericProjection.fderiv_apply_eq ((smooth_perturbedEval L p h θ u).of_le
        (by simp)) _ _ ?_⟩
  intro r
  simp only [perturbedEval, uncurry, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_zero, add_zero]

  exact (congrArg (t.condition w) (funext fun i =>
    p.perturbedJet_add_smul (θ := θ) (τ := s) (r := r) (u.1 i).2.1)).trans (e r _)

variable [FiniteDimensional ℝ J] [FiniteDimensional ℝ M]
  [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  (μ : Measure Θ) [Measure.IsAddHaarMeasure μ]
  {C} {L}

lemma ae_transverse (h : t.Regular) (b : finrank ℝ J ≤ finrank ℝ M)
    (ct : C.Countable) (l : ∀c ∈ C, SurfaceChart.Linear c) :
    ∀ᵐ θ ∂μ, ∀ (c : Fin k→GenericProjection.SurfaceChart W) (w : J), ValidPoints A C (t.points w) c→
      t.perturbedEval L p c w θ = 0→Surjective (fderiv ℝ (fun z => t.perturbedEval L p c z θ)
          w) := by
  have := ct.to_subtype
  have m := ae_all_iff.mpr (fun c : Fin k→ C =>
     Manifold.Transversality.ae_slices_regular μ b
       (uncurry (t.perturbedEval L p (fun i => c i)))
       (s:={z|ValidPoints A C (t.points z.1) (fun i=>c i)}) fun z u _=>
       ⟨(smooth_perturbedEval L p h z.2 u).of_le (by simp),
        surjective_deriv L p h (l := fun i => l _ (c i).prop) z.2 u⟩)
  exact m.mono fun _ g c w h => g (fun i => ⟨_, (h.1 i).1⟩) w h

lemma ae_transverse_image {j : E→L[ℝ]SpaceTime} (x : LeftInverse L j) (h : t.Regular)
    (b : finrank ℝ J ≤ finrank ℝ M)
    (ct : C.Countable) (l : ∀c ∈ C, SurfaceChart.Linear c) :
    ∀ᵐ θ ∂μ, ∀ r : SupportedIsotopy A (p.isotopy j θ), ∀ (c : Fin k→GenericProjection.SurfaceChart
        (r.imageSurface W)) (w : J),
      ValidPoints A (r.pushChart '' C) (t.points w) c→
        t.eval L c w = 0→Surjective (fderiv ℝ (t.eval L c) w) := by
  filter_upwards [ae_transverse (L := L) p μ h b ct l] with θ g
  intro r c w u
  choose d e z using fun i => (u.1 i).1
  have m : ValidPoints A C (t.points w) d := by
    rw [← funext z] at u
    exact ⟨fun i => ⟨e i, (u.1 i).2.1, (r.mem_region_iff 1 _).mp (u.1 i).2.2⟩, fun i j h =>
      u.2 (congrArg (p.isotopy _ _ 1) h)⟩
  have y : (fun v => t.perturbedEval L p d v θ) = t.eval L c := by
    rw [← funext z]
    funext
    simp [eval, perturbedEval, JetPerturbation.perturbedJet, SupportedIsotopy.pushChart,
        ← p.projection_isotopy x, Function.comp_assoc]
  rw [←y]
  exact g _ _ m

end JetTest

variable {W : FramedSurface} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : PerturbationRegion) (L : SpaceTime→L[ℝ]E) (C : Set (GenericProjection.SurfaceChart W))

abbrev AtlasProperty := ∀ (W : FramedSurface), Set (GenericProjection.SurfaceChart W) →Prop

structure AlmostEveryPerturbation (G : AtlasProperty) : Prop where
  ae : ∀ {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (p : JetPerturbation W A Θ E) (μ : Measure Θ)
    [Measure.IsAddHaarMeasure μ] {j : E→L[ℝ] SpaceTime} (_ : LeftInverse L j),
    C.Countable → (∀ c ∈ C, SurfaceChart.Linear c) →
    ∀ᵐ θ ∂μ, ∀ r : SupportedIsotopy A (p.isotopy j θ), G (r.imageSurface W) (r.pushChart '' C)

variable {A} {C} {L}

namespace AlmostEveryPerturbation
variable {G H B : AtlasProperty}

lemma mono (g : AlmostEveryPerturbation A L C G) (h : ∀W C, G W C→H W C) :
    AlmostEveryPerturbation A L C H := by
  constructor
  intro _ _ _ _ _ _ p μ m j x u l
  filter_upwards [g.ae p μ x u l] with _ q r
  exact h _ _ (q r)

lemma and (g : AlmostEveryPerturbation A L C G) (h : AlmostEveryPerturbation A L C H) :
    AlmostEveryPerturbation A L C (fun W D => G W D ∧ H W D) := by
  constructor
  intro _ _ _ _ _ _ p μ m j x u l
  filter_upwards [g.ae p μ x u l, h.ae p μ x u l] with _ q y r
  exact ⟨q r, y r⟩

lemma forall_countable {ι : Type*} [Countable ι] {G : ι→AtlasProperty}
    (h : ∀i, AlmostEveryPerturbation A L C (G i)) :
    AlmostEveryPerturbation A L C (fun W D => ∀i, G i W D) := by
  constructor
  intro _ _ _ _ _ _ p μ m j x u l
  filter_upwards [ae_all_iff.mpr (fun i => (h i).ae p μ x u l)] with _ q r
  exact fun i => q i r

end AlmostEveryPerturbation

namespace JetTest

variable {k : ℕ} {J M : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [FiniteDimensional ℝ J] [FiniteDimensional ℝ M]
  {t : JetTest k E J M}

variable (t) (A) (L)

def transverseProperty : AtlasProperty := fun _ D => t.Transverse A L D

def avoidanceProperty : AtlasProperty := fun _ D => t.AvoidsZero A L D

variable {t} {A} {L}

lemma Regular.generic_transverse (h : t.Regular) (b : finrank ℝ J = finrank ℝ M) :
    AlmostEveryPerturbation A L C (t.transverseProperty A L) := by
  constructor
  intro _ _ _ _ _ _ p μ m j x u l
  filter_upwards [t.ae_transverse_image p μ x h b.le u l] with _ q r d w y e
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank b).mpr (q r d w y e)

lemma Regular.generic_avoidance (h : t.Regular) (b : finrank ℝ J < finrank ℝ M) :
    AlmostEveryPerturbation A L C (t.avoidanceProperty A L) := by
  constructor
  intro _ _ _ _ _ _ p μ m j x u l
  filter_upwards [t.ae_transverse_image p μ x h b.le u l] with _ q r d w y e
  exact b.not_ge (LinearMap.finrank_le_finrank_of_surjective (q r d w y e))

end JetTest

theorem AlmostEveryPerturbation.exists_isotopy [FiniteDimensional ℝ E] {G : AtlasProperty}
    (v : RegularOutside W A)
    (ct : C.Countable) (l : ∀c ∈ C, SurfaceChart.Linear c)
    {j : E→L[ℝ]SpaceTime} (x : LeftInverse L j) (h : AlmostEveryPerturbation A L C G) :
    ∃ (f : ℝ→SpaceTime→SpaceTime) (r : SupportedIsotopy A f),
      G (r.imageSurface W) (r.pushChart '' C) ∧
       (∀ t y, f t y-y ∈ Set.range j) := by
  obtain ⟨Θ, _, _, _, ⟨p⟩⟩ := JetPerturbation.exists_family v E
  let := borel Θ
  let : BorelSpace Θ := ⟨rfl⟩
  let μ : Measure Θ := Measure.addHaar
  have w :
      ∃ᶠ θ in 𝓝 0, ∀r : SupportedIsotopy A (p.isotopy j θ), G (r.imageSurface W)
        (r.pushChart '' C) := by
    intro e
    obtain ⟨U, m, o, y⟩ := mem_nhds_iff.mp e
    exact (o.measure_pos μ ⟨_, y⟩).ne'
      (measure_mono_null m (ae_iff.mp (h.ae p μ x ct l)))
  obtain ⟨θ, q, r⟩ := (w.and_eventually (p.eventually_isotopy j)).exists
  exact ⟨_, r, q r, fun t y => ⟨_, (add_sub_cancel_left ..).symm⟩⟩

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection
