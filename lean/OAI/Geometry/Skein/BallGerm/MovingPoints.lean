import OAI.Geometry.Skein.BallGerm.LabeledBalls
import OAI.Geometry.Skein.FramedFamily.FrameIsotopy

/-!
Local motions combine to give an ambient isotopy carrying a prescribed finite set of points into a
dense set.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily PhasedTangle

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4}
    {L : W.X → LocalPhases} {D : BoundaryCondition h W}

namespace AmbientIsotopy

variable (f : AmbientIsotopy W)

def diffeomorphAt (t : ℝ) : Diffeo W.toOpenManifold W.toOpenManifold :=
  IsLocalDiffeomorph.diffeomorphOfBijective (f.e t).preservesOrientation.regular ⟨(f.e t).inj,
      f.onto t⟩

def roll : CompactIsotopy W.toOpenManifold where
  f := f.diffeomorphAt
  start := f.start
  smooth z := (f.smooth z).atPoint
  support :=
    let ⟨_, cp, h⟩ := mem_cocompact.mp f.small
    ⟨_, cp, fun t _ hx => h hx t⟩

def ofRoll (W : Manifold.Collars.OrientedManifold 4) (g : CompactIsotopy W.toOpenManifold) :
    AmbientIsotopy W where
  e t := ⟨g.f t,
    Manifold.Orientation.PreservesOrientation.along (P := R) (fun t => g.f t) (isPreconnected_univ (α := ℝ))
      (fun p _ x => g.smooth (p, x))
      (fun p _ => (g.f p).isLocalDiffeomorph)
      (mem_univ 0) (mem_univ t) (by rw [g.start]; exact Manifold.Orientation.PreservesOrientation.identity _),
    (g.f t).injective⟩
  onto t := (g.f t).surjective
  start := g.start
  smooth := g.smoothAt
  small :=
    let ⟨_, cp, h⟩ := g.support
    mem_of_superset cp.compl_mem_cocompact (fun _ hx t => h t hx)

def refl (W : Manifold.Collars.OrientedManifold 4) : AmbientIsotopy W :=
  ofRoll W (CompactIsotopy.refl _)

def trans (g : AmbientIsotopy W) : AmbientIsotopy W := ofRoll W (f.roll.trans g.roll)

def symm : AmbientIsotopy W := ofRoll W f.roll.symm

lemma left (t x) : (f.symm.e t).f ((f.e t).f x) = x :=
  (f.diffeomorphAt t).symm_apply_apply x

def along (W : Manifold.Collars.OrientedManifold 4)
    (g : ℝ → Diffeo W.toOpenManifold W.toOpenManifold)
    (start : (g 0 : W.X → W.X) = id)
    (flex : ∀ t, SmoothDiffeoFamily R W.toOpenManifold W.toOpenManifold univ g t)
    (small : ∃ J : Set W.X, IsCompact J ∧ ∀ t, ∀ x ∉ J, g t x = x) :
    AmbientIsotopy W :=
  ofRoll W { f := g
             start := start
             smooth := fun z => ((flex z.1 z.2).smoothAt univ_mem).atPoint
             support :=
               let ⟨_, cp, h⟩ := small; ⟨_, cp, fun t _ hx => h t _ hx⟩ }

end AmbientIsotopy

open scoped unitInterval

/-- If a space can be deformed into a closed subset, preserving that subset along the way, a
section on the subset extends. -/
lemma section_deform {X : Type} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    {L : Line X} {s : Set X} {u : X → Circle} (hL : L.LocallyTrivial)
    (hs : IsClosed s) (hu : L.SectionOn u s)
    (r : I × X → X) (hr : Continuous r)
    (h0 : ∀ x, r (0, x) ∈ s) (h1 : ∀ x, r (1, x) = x)
    (mem : ∀ t, ∀ x ∈ s, r (t, x) ∈ s) :
    ∃ v, L.IsSection v ∧ EqOn v u s := by
  let w : Set (I × X) := (Prod.fst ⁻¹' {0}) ∪ (Prod.snd ⁻¹' s)
  have hw : IsClosed w := (isClosed_singleton.preimage continuous_fst).union
    (hs.preimage continuous_snd)
  have star (t : I) : MapsTo (fun z => (t * z.1, z.2)) w w := by
    rintro ⟨_,x⟩ (rfl|h)
    · left; exact mul_zero t
    · right; exact h
  have hm : MapsTo r w s := by
    rintro ⟨_,x⟩ (rfl|h)
    · exact h0 x
    · exact mem _ _ h

  obtain ⟨v, hv, e⟩ := (hL.pull hr).homotopy hw (fun _ => Or.inl rfl) star
    (hu.pull hr.continuousOn hm)
  let i (x : X) := ((1 : I), x)
  have ci : Continuous i := continuous_const.prodMk continuous_id
  have p := hv.pull ci
  rw [← L.pull_comp _ ci, show r ∘ i = id from funext h1, L.pull_id] at p
  exact ⟨_, p, fun x hx =>
    (e (show i x ∈ w from Or.inr hx)).trans (congrArg u (h1 x))⟩

lemma AmbientIsotopy.gauge_fixed (f : AmbientIsotopy W) (hL : RegularBackground h L univ) :
    ∃ g : ℝ → W.X → Circle, g 0 = 1 ∧
      GaugeOn h (L ∘ Prod.snd) (fun z => L ((f.e z.1).f z.2)) (uncurry g) univ ∧
      ∀ x, (∀ t, (f.e t).f x = x) → ∀ t, g t x = 1 := by
  cases h with
  | bare => exact ⟨1,rfl,⟨fun _ _ _ => rfl,by simp⟩,fun _ _ _ => rfl⟩
  | lifted =>
    let a (z : ℝ × W.X) := (f.e z.1).f z.2
    have ca : Continuous a := continuous_iff_continuousAt.mpr (fun z => (f.smooth z).continuous)
    let M := line (L ∘ a) / line (L ∘ Prod.snd)
    have hM : M.LocallyTrivial := (hL.reg.comp ca.continuousOn (mapsTo_univ ..)).locallyTrivial.div
      (hL.reg.comp continuousOn_snd (mapsTo_univ ..)).locallyTrivial
    have := locallyCompact W.toOpenManifold
    let s : Set (ℝ × W.X) := Prod.fst ⁻¹' {0} ∪ {z | ∀ t, a (t,z.2) = z.2}

    have cs : IsClosed s := by
      apply (isClosed_singleton.preimage continuous_fst).union
      rw [ofPred_forall]
      exact isClosed_iInter (fun t =>
        isClosed_eq (ca.comp (continuous_const.prodMk continuous_snd)) continuous_snd)
    have e : EqOn (L ∘ Prod.snd) (L ∘ a) s := by
      rintro ⟨t,x⟩ (rfl|h)
      · exact congrArg L (congrFun f.start x).symm
      · exact congrArg L (h t).symm
    have u : GaugeOn .lifted (L ∘ Prod.snd) (L ∘ a) 1 s :=
      GaugeOn.refl.congr (fun _ _ => rfl) e (fun _ _ => rfl)
    let r (z : I × (ℝ × W.X)) := ((z.1 : ℝ) * z.2.1, z.2.2)
    have rm : ∀ t, ∀ x ∈ s, r (t, x) ∈ s := by
      rintro t ⟨_,x⟩ (rfl|h)
      · left; exact mul_zero _
      · right; exact h
    obtain ⟨g, hg, eg⟩ := section_deform hM cs (u.phased rfl) r (by unfold r; fun_prop)
      (fun z => Or.inl (zero_mul _)) (by simp [r]) rm
    exact ⟨curry g, funext fun x => eg (show (0, x) ∈ s from Or.inl rfl),
      ⟨by simp,fun _ => hg.on univ⟩,fun x h t => eg (show (t,x) ∈ s from Or.inr h)⟩

lemma AmbientIsotopy.gauge (f : AmbientIsotopy W) (hL : RegularBackground h L univ) :
    ∃ g : ℝ → W.X → Circle, g 0 = 1 ∧
      GaugeOn h (L ∘ Prod.snd) (fun z => L ((f.e z.1).f z.2)) (uncurry g) univ ∧
      ∀ᶠ x in cocompact W.X, ∀ t, g t x = 1 :=
  let ⟨g, g0, hg, e⟩ := f.gauge_fixed hL
  ⟨g, g0, hg, f.small.mono e⟩

open scoped ContDiff

lemma ambientIsotopy_point {U : Set W.X} (ho : IsOpen U) {x} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∃ f : AmbientIsotopy W,
      (f.e 1).f x = y ∧ ∀ t, ∀ z ∉ U, (f.e t).f z = z := by
  obtain ⟨c, hc⟩ :
      ∃ c : PartialDiffeo W.toOpenManifold (TangleCategory.Euclidean 4), x ∈ c.source :=
    W.atlas.exists_euclidean_chart x
  let r (z : AmbientSpace × W.X) := z.1 + c z.2
  let b := c.symm ∘ r
  have hs :
      SmoothAt ((TangleCategory.Euclidean 4).prod W.toOpenManifold) W.toOpenManifold b (0, x) := by
    have s :
        SmoothAt ((TangleCategory.Euclidean 4).prod W.toOpenManifold) (TangleCategory.Euclidean 4) r
          (0, x) :=
      SmoothAt.add smoothAt_fst ((localDiffeoAt_partialDiffeo c hc).smoothAt.comp smoothAt_snd)
    exact (localDiffeoAt_partialDiffeo c.symm (by change 0 + c x ∈ c.target; rw [zero_add]; exact c.map_source hc)).smoothAt.comp s

  have base : ∀ᶠ y in 𝓝 x, b (0, y) = y := by
    filter_upwards [c.open_source.mem_nhds hc] with y hy
    change c.symm (0 + c y) = y
    rw [zero_add]
    exact c.left_inv hy
  obtain ⟨J, cp, sub, g, g0, out, fl, eqn⟩ :=
    diffeoNearId_extend isCompact_singleton ho (singleton_subset_iff.mpr hx) (mem_univ 0)
      (P := TangleCategory.Euclidean 4) (A := W.toOpenManifold) (f := b)
      (by rintro _ rfl; exact hs.smoothGermWithin) (by rintro _ rfl; exact base)
  change SmoothDiffeoFamily (TangleCategory.Euclidean 4) W.toOpenManifold W.toOpenManifold univ g
    0 at fl
  have v := fl.near cp (Eventually.of_forall out)
  rw [nhdsWithin_univ] at v
  obtain ⟨ε, hε, fu⟩ := Metric.mem_nhds_iff.mp v
  let q y := c y - c x
  have hq : Tendsto q (𝓝 x) (𝓝 0) := by
    simpa [q] using ((localDiffeoAt_partialDiffeo c hc).continuous.sub_const (c x))
  have he := eqn x rfl
  simp only [fiberNhds, preimage_univ, nhdsWithin_univ] at he
  filter_upwards [hq (Metric.ball_mem_nhds _ hε),
    (hq.prodMk_nhds (tendsto_const_nhds (x := x))).eventually he,
    c.open_source.mem_nhds hc] with y hy e cy
  let r (t : ℝ) := t.smoothTransition • q y
  have r0 : r 0 = 0 := by simp [r]
  have r1 : r 1 = q y := by simp [r]
  have sr : ContDiff ℝ ∞ r := Real.smoothTransition.contDiff.smul contDiff_const

  have sm t : SmoothAt R (TangleCategory.Euclidean 4) r t := smoothAt_of_global sr.contMDiff _
  have flex t : SmoothDiffeoFamily R W.toOpenManifold W.toOpenManifold univ (g ∘ r) t := by
    have rt : r t ∈ Metric.ball (0 : AmbientSpace) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      unfold r
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (Real.smoothTransition.le_one t)) (by simpa using hy)
    exact SmoothDiffeoFamily.reparam (fu rt) (sm t).smoothGermWithin trivial
      (Eventually.of_forall (fun _ => trivial))
  refine ⟨AmbientIsotopy.along W (g ∘ r) ?_ flex ⟨_, cp, fun t => out _⟩, ?_,
    fun _ _ hz => out _ _ (fun hj => hz (sub hj))⟩
  · rw [comp_apply, r0]; exact funext g0
  change g (r 1) x = y
  change g (q y) x = c.symm (c y - c x + c x) at e
  rw [r1, e, sub_add_cancel]
  exact c.left_inv cy

lemma exists_ambientIsotopy_move (A : Set W.X) (hA : Dense A) (F : Set W.X) (hF : F.Finite) :
    ∃ f : AmbientIsotopy W, MapsTo (f.e 1).f F A := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨.refl _,mapsTo_empty _ _⟩
  | @insert x F hx hF ih =>
    obtain ⟨f, hf⟩ := ih
    let b := (f.e 1).f
    have n : b x ∉ b '' F := by
      rintro ⟨y, hy, e⟩
      obtain rfl := (f.e 1).inj e
      exact hx hy
    obtain ⟨_, hy, g, e, u⟩ := hA.inter_nhds_nonempty
      (ambientIsotopy_point ((hF.image b).isClosed.isOpen_compl) n)
    refine ⟨f.trans g, ?_⟩
    intro z hz
    change (g.e 1).f (b z) ∈ A
    rcases hz with rfl|hz
    · exact e.symm ▸ hy
    · rw [u 1 _ (not_not.mpr ⟨_, hz, rfl⟩)]
      exact hf hz

end

end OAI.Geometry.Skein.BallGerm
