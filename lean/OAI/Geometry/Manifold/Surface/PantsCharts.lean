import OAI.Geometry.ExoticSphere.Pages.PlanarPages
import OAI.Geometry.Manifold.Surface.PunctureCharts

/-!
The standard punctured plane is identified with the interior of a punctured sphere, with prescribed
angular and radial coordinates at each end.
-/

/-! ## Comparing port surfaces and the page models -/

namespace OAI.Geometry.Manifold.Surface

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology Metric
open Gluing Cutting
open Surface RiemannSphere Holomorphic ChartExtension

open scoped _root_.Manifold ContDiff

namespace PunctureCharts

variable {n : ℕ}

def standardCoord (i : Option (Fin n)) : ℂ → RiemannSphere :=
  match i with
  | none => ofReciprocal
  | some j => ofComplex ∘ ((j.val : ℂ) + ·)

lemma standardCoord_inj (i : Option (Fin n)) : Injective (standardCoord i) := by
  cases i
  · exact isOpenEmbedding_ofReciprocal.injective
  exact isOpenEmbedding_ofComplex.injective.comp (add_right_injective _)

lemma standardCoord_holomorphic (i : Option (Fin n)) : IsLocalBiholomorph (standardCoord i) := by
  cases i
  · exact localBiholomorph_ofReciprocal
  unfold standardCoord
  exact localBiholomorph_comp (holomorphic_shift _) localBiholomorph_ofComplex

lemma standardCoord_depth {i : Option (Fin n)} {z x : ℂ} (hz : ‖z‖ ≤ 1)
    (e : standardCoord i z = ofComplex x) :
    ExoticSphere.Pages.PlanarCurves.depth i x = 32 * ‖z‖ := by
  cases i with
  | none =>
    change ofReciprocal z = _ at e
    have k : z ≠ 0 := by
      rintro rfl
      rw [ofReciprocal_zero] at e
      exact ofComplex_ne_infty x e.symm
    rw [ofReciprocal_eq_ofComplex_inv z k] at e
    rw [← isOpenEmbedding_ofComplex.injective e, ExoticSphere.Pages.PlanarCurves.depth, norm_inv,
      max_eq_right ((one_le_inv₀ (norm_pos_iff.mpr k)).mpr hz)]
    rw [div_eq_mul_inv, inv_inv]
  | some j =>
    rw [← isOpenEmbedding_ofComplex.injective e, ExoticSphere.Pages.PlanarCurves.depth,
        add_sub_cancel_left]

lemma standardCoord_separate (hn : n ≤ 3)
    {i j : Option (Fin n)} {z w : ℂ} (hz : ‖z‖ < 1/4) (hw : ‖w‖ < 1/4)
    (e : standardCoord i z = standardCoord j w) : i = j := by
  rcases eq_infty_or_mem_range (standardCoord i z) with h|⟨x,h⟩
  · have h' := e.symm.trans h
    cases i with
    | some i => exact (ofComplex_ne_infty _ h).elim
    | none =>
      cases j
      · rfl
      exact (ofComplex_ne_infty _ h').elim
  apply ExoticSphere.Pages.PlanarCurves.depth_unique (z := x) hn
  · rw [standardCoord_depth (by linarith) h.symm]
    linarith
  · rw [standardCoord_depth (by linarith) (e.symm.trans h.symm)]
    linarith

def pageEmbedding :
    Collars.OrientedEmbedding (ExoticSphere.Pages.PlanarCurves.page n) orientedSphere where
  f := ofComplex ∘ Subtype.val
  preservesOrientation := (ExoticSphere.Pages.PlanarCurves.positive_val n).comp Orientation.Surface.positive_sphereChart
  inj := isOpenEmbedding_ofComplex.injective.comp Subtype.val_injective

lemma page_range : range (pageEmbedding (n := n)).f =
    (range (fun i : Option (Fin n) => standardCoord i 0))ᶜ := by
  ext x
  constructor
  · rintro ⟨x,rfl⟩ ⟨(_|i),h⟩
    · exact ofComplex_ne_infty _ (h.symm.trans ofReciprocal_zero)
    exact (ExoticSphere.Pages.PlanarCurves.puncturedPlane_iff _).mp x.2 i
      ((isOpenEmbedding_ofComplex.injective h).symm.trans (add_zero _))
  intro h
  obtain ⟨z, rfl⟩ :=
    (eq_infty_or_mem_range x).resolve_left fun e => h ⟨none, ofReciprocal_zero.trans e.symm⟩
  refine ⟨⟨z, (ExoticSphere.Pages.PlanarCurves.puncturedPlane_iff _).mpr fun i k => ?_⟩, rfl⟩
  exact h ⟨some i, congrArg ofComplex ((add_zero _).trans k.symm)⟩

variable {ι : Type}

lemma DisjointCharts.surface_eq_punctured (T : DisjointCharts ι)
    (h : ∀ i, (T.chart i).radialProfile 0 = 0) :
    T.surface = T.punctured := by
  refine Subset.antisymm T.surface_subset_punctured fun x hx i z hz e => ?_
  rw [h, norm_le_zero_iff] at hz
  subst z; exact hx ⟨i, e⟩

variable (hn : n ≤ 3) (e : ι ≃ Option (Fin n)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 8)

def standardCharts : DisjointCharts ι where
  chart i := {
    coord := standardCoord (e i)
    radius := 1/4
    injective := (standardCoord_inj _).injOn
    holomorphicAt z _ := standardCoord_holomorphic _ z
    radialProfile t := r*t/32
    nonneg_zero := by simp
    lt_radius_one := by linarith [hr.2]
    smooth := by fun_prop
    deriv_pos := by
      intro t _
      have := hr.1
      simp
      positivity
  }
  separate := fun hz hw k => e.injective (standardCoord_separate hn hz hw k)

/-- Model page, with cuff charts to depth r. -/
def standardSurface : SurfaceCharts ι (ExoticSphere.Pages.PlanarCurves.page n) where
  toDisjointCharts := standardCharts hn e hr
  embedding := pageEmbedding
  exact_range := by
    rw [page_range, DisjointCharts.surface_eq_punctured]
    · change _ = (range ((fun i => standardCoord i 0) ∘ e))ᶜ
      rw [range_comp, e.surjective.range_eq, image_univ]
    · intro i
      change r*0/32 = 0; ring

lemma standardCoord_polarCoord (i) (θ : Circle) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) :
    pageEmbedding.f (ExoticSphere.Pages.PlanarCurves.cuff (e i) (θ, r*d)) =
      ((standardSurface hn e hr).chart i).polarCoord θ
        (((standardSurface hn e hr).chart i).radialProfile d) := by
  change ofComplex (ExoticSphere.Pages.PlanarCurves.cuff _ _).val = standardCoord (e i)
    ((r*d/32) • (θ : ℂ))
  have h : 0 < r*d := mul_pos hr.1 hd.1
  rw [ExoticSphere.Pages.PlanarCurves.cuff_val hn _ ⟨h, (mul_le_of_le_one_right hr.1.le hd.2).trans
        hr.2.le⟩]
  cases e i
  · exact (ofReciprocal_eq_ofComplex_inv _ (smul_ne_zero (by positivity) (by simp))).symm
  rfl

end PunctureCharts

variable {ι : Type}

open PunctureCharts

private def PantsCharts.send (C : DiskChart smoothStructure) : ℂ → RiemannSphere :=
  extend Subtype.val C.map (fun _ => infty)

private lemma PantsCharts.send_eq (C : DiskChart smoothStructure) (z : openDisk C.radius) :
    PantsCharts.send C z.val = C.map z :=
  Subtype.val_injective.extend_apply ..

private def PantsCharts.discChart (C : DiskChart smoothStructure) (h : IsLocalBiholomorph C.map) :
    PunctureChart where
  coord := PantsCharts.send C
  radius := C.radius
  holomorphicAt z hz := by
    apply localBiholomorphAt_of_comp (localBiholomorph_open_inclusion (openDisk C.radius)
        ⟨z, mem_openDisk.mpr hz⟩)
    rw [show PantsCharts.send C ∘ Subtype.val = C.map from funext (PantsCharts.send_eq _)]
    exact h _
  injective := by
    intro z hz w hw e
    have eq := C.injective
      (((PantsCharts.send_eq C ⟨z, hz⟩).symm.trans e).trans (PantsCharts.send_eq C ⟨w, hw⟩))
    exact (congrArg Subtype.val eq :)
  radialProfile t := Real.exp (C.collarWidth.width*t)
  nonneg_zero := by positivity
  lt_radius_one := by rw [mul_one]; exact C.outerRadius_lt
  smooth := by fun_prop
  deriv_pos := by
    intro t _
    rw [((hasDerivAt_id' t).const_mul _).exp.deriv]
    have := C.collarWidth.positive
    positivity

private lemma PantsCharts.full_discChart (C : DiskChart smoothStructure)
    (h : IsLocalBiholomorph C.map) (x : RiemannSphere) :
    x ∈ C.closedImage ↔ ∃ z, ‖z‖ ≤ (PantsCharts.discChart C h).radialProfile 0 ∧
      (PantsCharts.discChart C h).coord z = x := by
  simp only [PantsCharts.discChart, mul_zero, Real.exp_zero]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, (mem_closedUnitDisk _).mp hz, PantsCharts.send_eq _ z⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_openDisk.mpr (hz.trans_lt C.one_lt_radius)⟩, (mem_closedUnitDisk _).mpr hz,
        (PantsCharts.send_eq ..).symm⟩

private def PantsCharts.punctureCharts (P : DiskFamily smoothStructure ι)
    (h : Pants.HolomorphicCharts P) :
    DisjointCharts ι where
  chart i := PantsCharts.discChart (P.chart i) (h i)
  separate := by
    intro i j z w hz hw e
    exact P.index_eq_of_map_eq i j (((PantsCharts.send_eq _ ⟨z, mem_openDisk.mpr hz⟩).symm.trans
          e).trans
      (PantsCharts.send_eq _ ⟨w, mem_openDisk.mpr hw⟩))

variable [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]

def PantsCharts.pantsInterior (P : DiskFamily smoothStructure ι) : Collars.OrientedManifold 2 where
  toOpenManifold := P.collaredSurface.inner.domain
  orientation := Orientation.Surface.puncturedSphereOrientation P
  hausdorff := (Orientation.Surface.punch_inner_emb P).isEmbedding.t2Space
  secondCountable := by let := Orientation.Surface.orb_secondCountable; exact (Orientation.Surface.punch_inner_emb P).isEmbedding.secondCountableTopology

private def PantsCharts.pantsChart (P : DiskFamily smoothStructure ι)
    (h : Pants.HolomorphicCharts P) :
    SurfaceCharts ι (PantsCharts.pantsInterior P) where
  toDisjointCharts := PantsCharts.punctureCharts P h
  embedding := ⟨Orientation.Surface.punch_inner P, Orientation.Surface.positive_punch P, (Orientation.Surface.punch_inner_emb P).injective⟩
  exact_range := by
    have e : range (Orientation.Surface.punch_inner P) = P.interiorSet := by
      rw [← P.complement_diff_rim]
      exact Subtype.range_val
    change range (Orientation.Surface.punch_inner P) = _
    rw [e]
    ext x
    simp only [DisjointCharts.surface, mem_ofPred_eq, PantsCharts.punctureCharts,
        DiskFamily.interiorSet, mem_compl_iff, mem_iUnion,
      PantsCharts.full_discChart _ (h _), not_exists, not_and_or, imp_iff_not_or]

private lemma PantsCharts.punctureCharts_at_radius (P : DiskFamily smoothStructure ι)
    (h : Pants.HolomorphicCharts P) (i : ι)
    (θ : Circle) (t : OpenUnit) :
    let S := PantsCharts.pantsChart P h
    S.embedding.f (P.collaredSurface.innerCollar ((i, θ), t)) = (S.chart i).polarCoord θ
      ((S.chart i).radialProfile t.val) :=
  (congrArg Subtype.val (P.collaredSurface.map_innerCollar ((i, θ), t))).trans
    (PantsCharts.send_eq _ ((P.chart i).annulusMap (θ, posBand t))).symm

lemma PantsCharts.punctureCharts_pos {n} (hn : n ≤ 3) (P : DiskFamily smoothStructure ι)
    (A : Pants.HolomorphicCharts P)
    (e : ι ≃ Option (Fin n)) :
    ∃ j : Collars.OrientedEmbedding (ExoticSphere.Pages.PlanarCurves.page n)
      (PantsCharts.pantsInterior P), Surjective j.f ∧
      ∀ (i : ι) (θ : Circle) (t : OpenUnit),
        j.f (ExoticSphere.Pages.PlanarCurves.cuff (e i) (θ, t.val)) = P.collaredSurface.innerCollar
          ((i, θ), t) := by
  have h : (1:ℝ) ∈ Ioo (0:ℝ) 8 := by constructor <;> norm_num
  obtain ⟨j, w, v⟩ := (standardSurface hn e h).exists_matchingEmbedding (PantsCharts.pantsChart P A)
  refine ⟨j, w, fun i θ t => (PantsCharts.pantsChart P A).embedding.inj ?_⟩
  have ht : t.val ∈ Ioc (0 : ℝ) 1 := ⟨t.prop.1, t.prop.2.le⟩
  have b := standardCoord_polarCoord hn e h i θ ht
  rw [one_mul] at b
  exact (v i θ t.val ht _ b).trans (PantsCharts.punctureCharts_at_radius P A i θ t).symm

namespace PunctureCharts
open scoped ComplexConjugate

lemma conjugation_mem (n) (x : (ExoticSphere.Pages.PlanarCurves.page n).X) :
    conj x.1 ∈ ExoticSphere.Pages.PlanarCurves.puncturedPlane n := by
  rw [ExoticSphere.Pages.PlanarCurves.puncturedPlane_iff]
  intro i h
  apply (ExoticSphere.Pages.PlanarCurves.puncturedPlane_iff n).mp x.2 i
  simpa using congrArg (conj : ℂ → ℂ) h

def conjugation (n) :
    Collars.OrientedEmbedding (ExoticSphere.Pages.PlanarCurves.page n)
      (ExoticSphere.Pages.PlanarCurves.page n).neg where
  f x := ⟨_, conjugation_mem n x⟩
  inj := fun _ _ h => Subtype.ext (Complex.conjCLE.injective (congrArg Subtype.val h))
  preservesOrientation :=
    (ExoticSphere.Pages.PlanarCurves.positive_val n).neg.of_comp_left Subtype.val_injective
      ((ExoticSphere.Pages.PlanarCurves.positive_val n).comp Orientation.negative_complex_conj)

lemma refl_conjugation (n) (x) : (conjugation n).f ((conjugation n).f x) = x := by
  apply Subtype.ext
  change conj (conj x.val) = x.val
  simp

lemma conjugation_cuff {n} (hn : n ≤ 3) (i : Option (Fin n)) (θ : Circle)
    {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 8) :
    (conjugation n).f (ExoticSphere.Pages.PlanarCurves.cuff i (θ, d)) =
      ExoticSphere.Pages.PlanarCurves.cuff i (θ⁻¹, d) := by
  apply Subtype.ext
  change conj (ExoticSphere.Pages.PlanarCurves.cuff i (θ, d)).val = _
  rw [ExoticSphere.Pages.PlanarCurves.cuff_val hn _ hd, ExoticSphere.Pages.PlanarCurves.cuff_val hn
      _ hd]
  cases i <;> simp only [ExoticSphere.Pages.PlanarCurves.collarMap, ExoticSphere.Pages.PlanarCurves.endCoords, map_inv₀, map_add, map_natCast,
    Complex.real_smul, map_mul, Complex.conj_ofReal, Circle.coe_inv_eq_conj]

private lemma via_neg {S M : Collars.OrientedManifold 2} {T : Type} (p : T → S.X)
    (r : Collars.OrientedEmbedding S S.neg) (rs : Surjective r.f)
    (b : T → T) (rp : ∀ t, r.f (p t) = p (b t))
    (c : T → M.X) (j : Collars.OrientedEmbedding S M) (s : Surjective j.f)
    (v : ∀ t, j.f (p t) = c t) :
    ∃ j : Collars.OrientedEmbedding S M.neg, Surjective j.f ∧ ∀ t, j.f (p t) = c (b t) :=
  ⟨r.comp j.neg, s.comp rs, fun t => (congrArg j.f (rp t)).trans (v _)⟩

omit [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] in

/-- Insert reversal of page collars before a given placement matching any abstract charts. -/
lemma via_conjugation {n} (hn : n ≤ 3) (M : Collars.OrientedManifold 2)
    (e : ι ≃ Option (Fin n)) (chart : (ι × Circle) × OpenUnit → M.X)
    (j : Collars.OrientedEmbedding (ExoticSphere.Pages.PlanarCurves.page n) M) (s : Surjective j.f)
    (v : ∀ (i : ι) (θ : Circle) (t : OpenUnit),
      j.f (ExoticSphere.Pages.PlanarCurves.cuff (e i) (θ, t.val)) = chart ((i, θ), t)) :
    ∃ j : Collars.OrientedEmbedding (ExoticSphere.Pages.PlanarCurves.page n) M.neg, Surjective j.f ∧
      ∀ (i : ι) (θ : Circle) (t : OpenUnit),
        j.f (ExoticSphere.Pages.PlanarCurves.cuff (e i) (θ, t.val)) = chart ((i, θ⁻¹), t) := by
  obtain ⟨k, s', v'⟩ := via_neg (fun t : (ι × Circle) × OpenUnit =>
      ExoticSphere.Pages.PlanarCurves.cuff (e t.1.1) (t.1.2, t.2.val)) (conjugation n)
      (fun x => ⟨_, refl_conjugation n x⟩) (fun t => ((t.1.1, t.1.2⁻¹), t.2))
      (fun t => conjugation_cuff hn _ _ ⟨t.2.prop.1, t.2.prop.2.le.trans (by norm_num)⟩)
      chart j s (fun t => v ..)
  exact ⟨k, s', fun i θ t => v' ((i, θ), t)⟩

end PunctureCharts

lemma PantsCharts.punctureCharts_neg {n} (hn : n ≤ 3) (P : DiskFamily smoothStructure ι)
    (A : Pants.HolomorphicCharts P)
    (e : ι ≃ Option (Fin n)) :
    ∃ j : Collars.OrientedEmbedding (ExoticSphere.Pages.PlanarCurves.page n)
      (PantsCharts.pantsInterior P).neg, Surjective j.f ∧
      ∀ (i : ι) (θ : Circle) (t : OpenUnit),
        j.f (ExoticSphere.Pages.PlanarCurves.cuff (e i) (θ, t.val)) = P.collaredSurface.innerCollar
          ((i, θ⁻¹), t) := by
  obtain ⟨j, s, v⟩ := PantsCharts.punctureCharts_pos hn P A e
  exact via_conjugation hn (PantsCharts.pantsInterior P) e P.collaredSurface.innerCollar j s v

end

end OAI.Geometry.Manifold.Surface
