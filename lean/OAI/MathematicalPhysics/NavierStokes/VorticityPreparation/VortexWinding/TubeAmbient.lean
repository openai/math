module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleBasic
public import OAI.Analysis.IncompressibleFlow.AmbientExtension.Ambient.Extend
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Ambient motions for cylinder charts

We extend the volume-preserving change of coordinates from the standard circle
placement. We require a family of charts over a vector space of parameters, with the
standard circle itself at zero. Only at the requested compact parameter set does the
chart have to be volume-preserving.
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Function Filter
open scoped Real Topology

namespace VorticityPreparation.VortexWinding

def TubePeriodic (f : R3 → R3) : Prop := ∀ ⦃p q⦄, Rel p q → f p = f q

open Ambient
open scoped FastVector

/-! ## Excision of an embedded torus -/

theorem prod_ring {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s u : Set X} {t v : Set Y}
    (hs : IsPreconnected s) (ht : IsPreconnected t)
    (hu : (s \ u).Nonempty) (hv : (t \ v).Nonempty) :
    IsPreconnected ((s ×ˢ t) \ (u ×ˢ v)) := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  refine isPreconnected_of_forall (x, y) ?_
  rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hab⟩
  have hrow {c} (hc : c ∈ t \ v) : s ×ˢ {c} ⊆ (s ×ˢ t) \ (u ×ˢ v) := by
    rintro ⟨d, _⟩ ⟨hd, rfl⟩
    exact ⟨⟨hd, hc.1⟩, fun h => hc.2 h.2⟩
  have hcol {c} (hc : c ∈ s \ u) : {c} ×ˢ t ⊆ (s ×ˢ t) \ (u ×ˢ v) := by
    rintro ⟨_, d⟩ ⟨rfl, hd⟩
    exact ⟨⟨hc.1, hd⟩, fun h => hc.2 h.1⟩
  by_cases h : a ∈ u
  · refine ⟨_, union_subset (hcol hx) (hrow ⟨hb, fun h' => hab ⟨h, h'⟩⟩),
      .inl ⟨rfl, hy.1⟩, .inr ⟨ha, rfl⟩, ?_⟩
    exact IsPreconnected.union (x, b) ⟨rfl, hb⟩ ⟨hx.1, rfl⟩
      (isPreconnected_singleton.prod ht) (hs.prod isPreconnected_singleton)
  · refine ⟨_, union_subset (hcol ⟨ha, h⟩) (hrow hy),
      .inr ⟨hx.1, rfl⟩, .inl ⟨rfl, hb⟩, ?_⟩
    exact IsPreconnected.union (a, y) ⟨rfl, hy.1⟩ ⟨ha, rfl⟩
      (isPreconnected_singleton.prod ht) (hs.prod isPreconnected_singleton)

variable {a b a' b' : ℝ} {F G : R3 → R3} {x y : R3}

theorem tube_ring (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a < a') (hb : b < b') :
    IsPreconnected (tube a' b' \ ctube a b) := by
  let W := (Ioo (-a') a' ×ˢ Ioo (-b') b') \ (Icc (-a) a ×ˢ Icc (-b) b)
  let f := fun p : (ℝ × ℝ) × ℝ => Clasp.vec p.1.1 p.1.2 p.2
  have he : tube a' b' \ ctube a b = f '' (W ×ˢ univ) := by
    ext x
    simp only [Set.mem_sdiff, mem_tube, mem_ctube, abs_lt, abs_le]
    constructor
    · intro hx
      exact ⟨((x 0, x 1), x 2), ⟨hx, trivial⟩, Clasp.vec_eta x⟩
    · rintro ⟨_, ⟨h, _⟩, rfl⟩; exact h
  have hn {a a' : ℝ} (ha0 : 0 ≤ a) (ha : a < a') :
      (Ioo (-a') a' \ Icc (-a) a).Nonempty := by
    obtain ⟨x, hax, hxa⟩ := exists_between ha
    exact ⟨x, ⟨by linarith, hxa⟩, fun h => hax.not_ge h.2⟩
  rw [he]
  exact ((prod_ring isPreconnected_Ioo isPreconnected_Ioo (hn ha0 ha) (hn hb0 hb)).prod
    isPreconnected_univ).image _ (by unfold f Clasp.vec; fun_prop)

theorem Rel.mem_ctube (h : Rel x y) (hx : x ∈ ctube a b) : y ∈ ctube a b := by
  obtain ⟨k, rfl⟩ := h
  exact (add_period_mem_ctube k).mpr hx

namespace TubeChart

theorem delete {U : Set R3} (h : TubeChart a' b' F)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a < a') (hb : b < b')
    (hc : IsPreconnected U) (hs : F '' tube a' b' ⊆ U) :
    IsPreconnected (U \ F '' ctube a b) := by
  apply delete_closed (h.image_compact ha hb).isClosed hc h.image_open
    (image_mono (ctube_subset_tube ha hb)) hs
  have he : F '' tube a' b' \ F '' ctube a b = F '' (tube a' b' \ ctube a b) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨y, ⟨hy, fun hy' => hx ⟨y, hy', rfl⟩⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyn⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      rintro ⟨x, hx, e⟩
      exact hyn (((h.eq _ (ctube_subset_tube ha hb hx) _ hy).mp e).mem_ctube hx)
  rw [he]
  exact (tube_ring ha0 hb0 ha hb).image _ (h.gev.continuousOn.mono sdiff_subset)

end TubeChart

/-! ## Descend a periodic family through circ -/

def down (F : R3 → R3) (p : R3) := F (exists_volumeCoordinates p).choose

theorem TubePeriodic.down_eq (h : TubePeriodic F) (hx : -π < x 1) :
    down F (volumeCoordinates x) = F x :=
  h (rel_volumeCoordinates_lift hx).symm

theorem down_volumeCoordinates : down volumeCoordinates = id :=
  funext fun p => (exists_volumeCoordinates p).choose_spec.2

theorem ultimately_circ (hx : -π < x 1) : ∀ᶠ y in 𝓝 x, -π < y 1 :=
  (isOpen_lt continuous_const (by fun_prop : Continuous fun p : R3 => p 1)).mem_nhds hx

theorem descend {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {H : P → R3 → R3} {A : Set P} {K U : Set R3}
    (above : ∀ ⦃x⦄, x ∈ K → -π < x 1)
    (hy : ∀ p, TubePeriodic (H p))
    (hg : GevreyOn (uncurry H) (A ×ˢ K))
    (pos : ∀ p ∈ A, ∀ x ∈ K, 0 < detD (H p) x)
    (inj : ∀ p ∈ A, ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K →
      H p x = H p y → Rel x y)
    (hm : ∀ p ∈ A, MapsTo (H p) K U) :
    GevreyOn (uncurry (down ∘ H)) (A ×ˢ (volumeCoordinates '' K)) ∧
      (∀ p ∈ A, Regular (volumeCoordinates '' K) U (down (H p))) ∧
      ∀ p ∈ A, ∀ x ∈ K, detD (down (H p)) (volumeCoordinates x) = detD (H p) x := by
  have h : GevreyOn (uncurry (down ∘ H)) (A ×ˢ (volumeCoordinates '' K)) := by
    rintro ⟨p, _⟩ ⟨hp, x, hx, rfl⟩
    have ha := above hx
    obtain ⟨g, hg', hl, hr⟩ := (gAt_volumeCoordinates ha).exists_inverse
      (invertible_det (by rw [det_volumeCoordinates ha]; exact one_ne_zero))
    have e : g (volumeCoordinates x) = x := hl.self_of_nhds
    have ht : Tendsto g (𝓝 (volumeCoordinates x))
      (𝓝 x) := by simpa only [e] using hg'.continuousAt.tendsto
    have hm : g (volumeCoordinates x) ∈ K := by rwa [e]
    refine ((gevreyAt_fst.prodMk ((gevreyAt_snd (p := (p, volumeCoordinates x))).post hg')).post
      (hg (p, _) ⟨hp, hm⟩)).congr ?_
    filter_upwards [continuousAt_snd.eventually (hr.and (ht.eventually (ultimately_circ ha)))]
    rintro ⟨q, y⟩ ⟨he, hy'⟩
    exact (congrArg (down (H q)) he.symm).trans ((hy _).down_eq hy')
  have g (p) (hp : p ∈ A) : GevreyOn (down (H p)) (volumeCoordinates '' K) :=
    fun y hy => (gevreyAt_const.prodMk gevreyAt_id).post (h (p, y) ⟨hp, hy⟩)
  have j (p) (hp : p ∈ A) (x) (hx : x ∈ K) : detD (down (H p))
    (volumeCoordinates x) = detD (H p) x := by
    have he : down (H p) ∘ volumeCoordinates =ᶠ[𝓝 x] H p :=
      (ultimately_circ (above hx)).mono fun _ => (hy p).down_eq
    rw [← detD_congr he, detD_comp (g p hp _ ⟨x, hx, rfl⟩) (gAt_volumeCoordinates (above hx)),
      show detD volumeCoordinates x = 1 from det_volumeCoordinates (above hx), mul_one]
  refine ⟨h, fun p hp => ⟨g p hp, ?_, ?_, ?_⟩, j⟩
  · rintro _ ⟨x, hx, rfl⟩
    change 0 < detD _ _
    rw [j p hp x hx]
    exact pos p hp x hx
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy', rfl⟩ e
    rw [(hy p).down_eq (above hx), (hy p).down_eq (above hy')] at e
    exact (volumeCoordinates_eq_volumeCoordinates (above hx) (above hy')).mpr (inj p hp hx hy' e)
  · rintro _ ⟨x, hx, rfl⟩
    rw [(hy p).down_eq (above hx)]
    exact hm p hp hx

theorem tube_transfer_family
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {A : Set P} {F : P → R3 → R3}
    (ha0 : 0 < a) (hb0 : 0 < b) (ha : a < a') (hb : b < b') (hb3 : b' ≤ 3)
    (hA : IsCompact A)
    (h0 : F 0 = volumeCoordinates)
    (hF : GevreyOn (uncurry F) (univ ×ˢ tube a' b'))
    (hy : ∀ p, TubePeriodic (F p))
    (hc : ∀ p, TubeChart a' b' (F p))
    (hd : ∀ p ∈ A, TubeVolume a' b' (F p)) :
    ∃ S, IsCompact S ∧ ∃ B, 1 ≤ B ∧ ∀ p ∈ A, ∃ M : Motion, M.IsMove ∧ M.IsGevrey ∧
      M.SupportedIn S ∧ M.Bound B ∧ ∀ x ∈ ctube a b, M 1 (volumeCoordinates x) = F p x := by
  have hw := hb3.trans Real.pi_gt_three.le
  have ht := volumeCoordinates_chart (a := a') hw
  have hsub := image_mono (f := volumeCoordinates) (ctube_subset_tube ha hb)
  have above {x} (hx : x ∈ tube a' b') : -π < x 1 :=
    (neg_le_neg hw).trans_lt (abs_lt.mp hx.2).1
  obtain ⟨hg, hr, hj⟩ := descend (@above) hy hF (fun p _ => (hc p).det)
    (fun p _ _ hx _ hy => ((hc p).eq _ hx _ hy).mp)
    (fun _ _ => mapsTo_univ ..)
  have hi (p) : Deform (volumeCoordinates '' ctube a b) univ id (down (F p)) := by
    have e : down (F 0) = id := by rw [h0, down_volumeCoordinates]
    rw [← e]
    exact (deform_of_convex (convex_univ) hg hr (mem_univ _) (mem_univ _)).mono hsub .rfl
  obtain ⟨S, hS, -, B, hB, hm⟩ := extend_family hA (ht.image_compact ha hb) isOpen_univ
    isPreconnected_univ (subset_univ _)
    (ht.delete ha0.le hb0.le ha hb isPreconnected_univ (subset_univ _))
    (hg.mono (prod_mono (subset_univ _) hsub))
    (fun p _ => (hr p trivial).mono hsub .rfl) (by
      filter_upwards [ht.image_open.mem_nhdsSet.mpr hsub]
      rintro _ ⟨x, hx, rfl⟩ p hp
      exact (hj p trivial x hx).trans (hd p hp x hx))
    (fun p _ => hi p)
  refine ⟨_, hS, _, hB, fun p hp => ?_⟩
  obtain ⟨M, hm, hg, hs, hbnd, he⟩ := hm p hp
  exact ⟨M, hm, hg, hs, hbnd, fun x hx => (he.self_of_nhdsSet ⟨x, hx, rfl⟩).trans
    ((hy p).down_eq (above (ctube_subset_tube ha hb hx)))⟩

/-! ## Changing scale -/

open Clasp

/-- Scaling of meridians. -/
def squeeze (s : ℝ) (x : R3) : R3 := vec (s * x 0) (s * x 1) (x 2)

@[simp] theorem squeeze_one (x : R3) : squeeze 1 x = x := by simp [squeeze]

theorem squeeze_gev : LocallyGevrey (uncurry squeeze) := by
  intro x
  change GevreyAt (fun z => squeeze z.1 z.2) x
  unfold squeeze
  fun_prop

theorem squeeze_gev' (s : ℝ) : LocallyGevrey (squeeze s) := fun x =>
  (gevreyAt_const.prodMk gevreyAt_id).post (squeeze_gev (s, x))

theorem squeeze_jac (s) (p) : detD (squeeze s) p = s ^ 2 := by
  have : squeeze s = axes s s 1 := by funext; simp [squeeze, axes]
  rw [this, detD, det_axes, mul_one, sq]

section
variable {s : ℝ}

theorem squeeze_abs (hs : s ∈ Ioc 0 1) (v : ℝ) : |s * v| ≤ |v| := by
  rw [abs_mul, abs_of_pos hs.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hs.2

theorem squeeze_maps (hs : s ∈ Ioc 0 1) : MapsTo (squeeze s) (tube a b) (tube a b) :=
  fun _ hx => ⟨(squeeze_abs hs _).trans_lt hx.1, (squeeze_abs hs _).trans_lt hx.2⟩

theorem squeeze_rel_iff (hs : 0 < s) : Rel (squeeze s x) (squeeze s y) ↔ Rel x y := by
  simp [rel_iff, squeeze, hs.ne']

theorem squeeze_rel (s : ℝ) (h : Rel x y) : Rel (squeeze s x) (squeeze s y) := by
  obtain ⟨hx, hy, hz⟩ := rel_iff.mp h
  simpa [rel_iff, squeeze, hx, hy]

theorem periodic_volumeCoordinates : TubePeriodic volumeCoordinates := by
  rintro p _ ⟨k, rfl⟩
  exact (volumeCoordinates_add_period ..).symm

end

variable {s : ℝ}

theorem TubeChart.squeezed (h : TubeChart a b F) (hs : s ∈ Ioc 0 1) :
    TubeChart a b (F ∘ squeeze s) := by
  have hm := squeeze_maps (a := a) (b := b) hs
  refine ⟨h.gev.comp (squeeze_gev' s).gOn hm, ?_, fun _ hx _ hy =>
    (h.eq _ (hm hx) _ (hm hy)).trans (squeeze_rel_iff hs.1)⟩
  intro x hx
  change 0 < detD _ _
  rw [detD_comp (h.gev _ (hm hx)) (squeeze_gev' s _), squeeze_jac]
  exact mul_pos (h.det _ (hm hx)) (sq_pos_of_pos hs.1)

theorem jac_smul (c : ℝ) (hf : GevreyAt F x) :
    detD (fun x => c • F x) x = c ^ 3 * detD F x := by
  change detD (c • F) x = _
  rw [detD, (hf.hasFDerivAt.const_smul c).fderiv]
  exact mat_det_smul ..

/-! ## Unrestricted ambient equivalence of thickened loops -/

namespace Clasp

variable {p q : R3} {f g : R3 → R3} {U V K : Set R3}
variable {Y : Type*} {r : R3 → Y}

/-- An ambient diffeomorphism respecting an extra projection. -/
structure Patch (U : Set R3) (r : R3 → Y) (f : R3 → R3) : Prop extends IsDiff f where
  fix : ∀ ⦃p⦄, p ∉ U → f =ᶠ[𝓝 p] id
  fiber : ∀ p, r (f p) = r p

theorem Patch.eq (h : Patch U r f) (hp : p ∉ U) : f p = p :=
  (h.fix hp).self_of_nhds

theorem Patch.maps (h : Patch U r f) : MapsTo f U U := by
  intro p hp
  by_contra hn
  exact hn ((h.bij.injective (h.eq hn)).symm ▸ hp)

theorem Patch.mono (h : Patch U r f) (hs : U ⊆ V) : Patch V r f :=
  ⟨h.toIsDiff, fun _ hp => h.fix (mt (@hs _) hp), h.fiber⟩

theorem Patch.comp (hg : Patch U r g) (hf : Patch U r f) :
    Patch U r (g ∘ f) :=
  ⟨hg.toIsDiff.comp hf.toIsDiff, fun _ h => ((hf.fix h).fun_comp g).trans (hg.fix h),
    fun p => (hg.fiber _).trans (hf.fiber p)⟩

theorem Patch.inv (h : Patch U r f) : Patch U r (Function.invFun f) := by
  refine ⟨h.toIsDiff.inv, fun p hp => ?_, fun p => ?_⟩
  · filter_upwards [h.fix hp] with q hq
    exact h.bij.injective ((h.right q).trans hq.symm)
  · simpa [h.right _] using (h.fiber (Function.invFun f p)).symm

theorem make_patch {H : ℝ → R3 → R3}
    (hK : IsCompact K) (hU : IsOpen U) (hj : GevreyOn (Function.uncurry H) (Icc 0 1 ×ˢ K))
    (h : ∀ t ∈ Icc 0 1, Regular K U (H t))
    (hf : ∀ᶠ p in 𝓝ˢ K, ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, r (H s p) = r (H t p)) :
    ∃ D, Patch U r D ∧ ∀ p ∈ K, D ∘ H 0 =ᶠ[𝓝 p] H 1 := by
  have e : Equivalence fun p q => r p = r q := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  obtain ⟨D, hD, -, h₁, hf⟩ := bridges_path hK hU e hj h hf
  obtain ⟨S, hS, hSU, ho⟩ := hD.supp
  refine ⟨D 1, ⟨hD.diff _, fun p hp => ?_, fun p => (hf p).symm⟩,
    fun _ hp => h₁.filter_mono (nhds_le_nhdsSet hp)⟩
  exact (ho _).eventuallyEq_of_mem (hS.isClosed.isOpen_compl.mem_nhds (fun h => hp (hSU h)))

end Clasp

section
variable {r : ℝ} {f g h : R3 → R3} {H : ℝ → R3 → R3}

/-- Descend to get ambient equivalence from a path of embeddings of
a periodic tube neighborhood. A constraint on the path ensures
the extension preserves the fibers of `test`. -/
theorem isotopy_patch (hr : r < π) {U : Set R3} (hU : IsOpen U)
    {Y : Type*} (test : R3 → Y)
    (cyclic : ∀ t, TubePeriodic (H t))
    (joint : ∀ t ∈ Icc 0 1, ∀ p ∈ ctube a r, GevreyAt (Function.uncurry H) (t, p))
    (pos : ∀ t ∈ Icc 0 1, ∀ p ∈ ctube a r, 0 < detD (H t) p)
    (inj : ∀ t ∈ Icc 0 1, ∀ ⦃p⦄, p ∈ ctube a r → ∀ ⦃q⦄, q ∈ ctube a r →
      H t p = H t q → Rel p q)
    (maps : ∀ t ∈ Icc 0 1, MapsTo (H t) (ctube a r) U)
    (fiber : ∀ p ∈ ctube a r, ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc 0 1, test (H t q) = test (volumeCoordinates q)) :
    ∃ D, Clasp.Patch U test D ∧ ∀ p ∈ ctube a r, D ∘ H 0 =ᶠ[𝓝 p] H 1 := by
  let F t := down (H t)
  obtain ⟨hg, hreg, -⟩ := descend (fun _ => ctube_radius hr) cyclic
    (fun _ hx => joint _ hx.1 _ hx.2) pos inj maps
  obtain ⟨D, hD, he⟩ := make_patch (compact_volumeCoordinates_image _ _) hU hg hreg
    (H := F) (r := test) (by
      rw [eventually_nhdsSet_iff_forall]
      rintro _ ⟨p, hp, rfl⟩
      rw [← map_nhds_volumeCoordinates (ctube_radius hr hp), eventually_map]
      filter_upwards [ultimately_circ (ctube_radius hr hp), fiber p hp] with q hq he s hs t ht
      simp only [F, (cyclic _).down_eq hq, he s hs, he t ht])
  refine ⟨D, hD, fun p hp => ?_⟩
  filter_upwards [ultimately_circ (ctube_radius hr hp),
    continuous_volumeCoordinates.continuousAt.eventually
    (he _ ⟨p, hp, rfl⟩)] with q hq he'
  simpa only [Function.comp_apply, F, (cyclic _).down_eq hq] using he'

theorem core_squeeze {P : R3 → Prop} (hc : ∀ ⦃p q⦄, Rel p q → P p → P q)
    (he : ∀ p ∈ ctube 0 0, ∀ᶠ q in 𝓝 p, P q) (r : ℝ) :
    ∀ᶠ a in 𝓝[>] 0, ∀ p ∈ ctube r r, ∀ᶠ q in 𝓝 p, P (squeeze a q) := by
  obtain ⟨s, hs⟩ := exists_gt r
  have h : ∀ᶠ a in 𝓝 0, ∀ p ∈ cell s s, P (squeeze a p) :=
    isCompact_cell.eventually_forall_of_forall_eventually fun p _ =>
      (squeeze_gev (0, p)).continuousAt.eventually (he _ (by simp [squeeze, mem_ctube]))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with a he p hp
  filter_upwards [isOpen_tube.eventually_mem (ctube_subset_tube hs hs hp)] with q hq
  obtain ⟨k, hk⟩ := exists_add_period_mem_cell hq
  have hr := squeeze_rel a (rel_add_period q k)
  exact hc hr.symm (he _ hk)

/-- Agreement of periodic germs along the core implies agreement
on any fixed tube after sufficient squeezing. -/
theorem after_squeeze {D : R3 → R3} (hf : TubePeriodic f) (hg : TubePeriodic g)
    (he : ∀ p ∈ ctube 0 0, D ∘ f =ᶠ[𝓝 p] g) (r : ℝ) :
    ∀ᶠ a in 𝓝[>] 0, ∀ p ∈ ctube r r,
      D ∘ (f ∘ squeeze a) =ᶠ[𝓝 p] g ∘ squeeze a := by
  exact core_squeeze (P := fun p => D (f p) = g p)
    (fun _ _ h => by rw [hf h, hg h]; exact id) he r

/-- Carry one chart germ to another by a direct ambient diffeomorphism. -/
def Grain (a r : ℝ) (f g : R3 → R3) : Prop :=
  ∃ d, IsDiff d ∧ ∀ p ∈ ctube a r, d ∘ f =ᶠ[𝓝 p] g

namespace Grain

/-- Isotope in cylinder coordinates. -/
theorem deform (hr : r < π) (H : ℝ → R3 → R3)
    (cyclic : ∀ t, ∀ ⦃p q⦄, Rel p q → Rel (H t p) (H t q))
    (gev : LocallyGevrey (Function.uncurry H))
    (pos : ∀ t ∈ Icc 0 1, ∀ p ∈ ctube a r, 0 < detD (H t) p)
    (above : ∀ t ∈ Icc 0 1, ∀ p ∈ ctube a r, -π < H t p 1)
    (inj : ∀ t ∈ Icc 0 1, ∀ ⦃p⦄, p ∈ ctube a r → ∀ ⦃q⦄, q ∈ ctube a r →
      Rel (H t p) (H t q) → Rel p q) :
    Grain a r (volumeCoordinates ∘ H 0) (volumeCoordinates ∘ H 1) := by
  obtain ⟨d, hd, he⟩ := isotopy_patch (a := a) (H := fun t => volumeCoordinates ∘ H t) hr isOpen_univ
    (fun _ => ())
    (fun t _ _ h => periodic_volumeCoordinates (cyclic t h))
    (fun t ht p hp => (gev _).post (gAt_volumeCoordinates (above t ht p hp))) (fun t ht p hp => by
      rw [detD_comp (gAt_volumeCoordinates (above t ht p hp))
        ((gevreyAt_const.prodMk gevreyAt_id).post (gev _)),
        show detD volumeCoordinates _ = 1 from det_volumeCoordinates (above t ht p hp), one_mul]
      exact pos t ht p hp)
    (fun t ht _ hp _ hq h => inj t ht hp hq
      ((volumeCoordinates_eq_volumeCoordinates (above t ht _ hp) (above t ht _ hq)).mp h))
    (fun _ _ _ _ => trivial) (fun _ _ => .of_forall fun _ _ _ => rfl)
  exact ⟨d, hd.toIsDiff, he⟩

theorem contract (hr : r < π) (hs : s ∈ Ioc 0 1) :
    Grain a r volumeCoordinates (volumeCoordinates ∘ squeeze s) := by
  have h t (ht : t ∈ Icc 0 1) : mix t 1 s ∈ Ioc 0 1 :=
    mix_mem (convex_Ioc ..) ht ⟨one_pos, le_rfl⟩ hs
  simpa [show squeeze 1 = id from funext squeeze_one] using
    deform (a := a) hr (fun t => squeeze (mix t 1 s)) (fun _ _ _ => squeeze_rel _)
      (fun p => by unfold Function.uncurry squeeze; fun_prop)
      (fun t ht p _ => by rw [squeeze_jac]; exact sq_pos_of_pos (h t ht).1)
      (fun t ht p hp => by
        have hy := (squeeze_abs (h t ht) _).trans hp.2
        exact (abs_lt.mp (hy.trans_lt hr)).1)
      (fun t ht _ _ _ _ => (squeeze_rel_iff (h t ht).1).mp)

theorem transfer (hb : 0 ≤ b) (hs : 0 ≤ s) (ha : b < a) (hsr : s < r) (hr : r < π)
    (hf : Grain a r volumeCoordinates f) {L : ℝ} (hL : 0 < L)
    (hj : ∀ p ∈ ctube a r, L ^ 3 * detD f p = 1) :
    ∃ M : Motion, M.IsMove ∧ M.IsGevrey ∧ (∃ S, IsCompact S ∧ M.SupportedIn S) ∧
      ∀ p ∈ ctube b s, M 1 (volumeCoordinates p) = L • f p := by
  obtain ⟨d, hd, he⟩ := hf
  let F p := L • d p
  have hF (K) : Regular K univ F := by
    refine ⟨fun _ _ => gevreyAt_const.smul (hd.gev _), fun p _ => ?_, fun _ _ _ _ h =>
      hd.bij.1 (smul_right_injective R3 hL.ne' h), fun _ _ => trivial⟩
    change 0 < detD F p
    rw [jac_smul L (hd.gev _)]
    exact mul_pos (pow_pos hL _) (hd.pos _)
  have hc := volumeCoordinates_chart (a := a) hr.le
  have hK := hc.image_compact ha hsr
  obtain ⟨M, hm, hg, ⟨S, hS, -, hmS⟩, he'⟩ := extend_single hK isOpen_univ isPreconnected_univ
    (subset_univ _) (hc.delete hb hs ha hsr isPreconnected_univ (subset_univ _)) (hF _) (by
      filter_upwards [hc.image_open.mem_nhdsSet.mpr (image_mono (ctube_subset_tube ha hsr))]
      rintro _ ⟨p, hp, rfl⟩
      change detD F _ = _
      have hp' := tube_subset_ctube hp
      have h := hj p hp'
      rw [← detD_congr (he p hp'), detD_comp (hd.gev _) (hc.gev _ hp),
        show detD volumeCoordinates p = 1 from det_volumeCoordinates
          (ctube_radius hr hp'), mul_one] at h
      exact (jac_smul L (hd.gev _)).trans h) (by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      exact ((convex_topology (isCompact_closedBall _ _) (convex_closedBall _ _)
        isOpen_univ isPreconnected_univ (subset_univ _)).2 F (hF _)).mono hR .rfl)
  refine ⟨M, hm, hg, ⟨S, hS, hmS⟩, fun p hp => ?_⟩
  exact (he'.self_of_nhdsSet ⟨p, hp, rfl⟩).trans (congrArg (L • ·)
    (he p (ctube_mono ha.le hsr.le hp)).self_of_nhds)

theorem restrict (hf : Grain a r f g) (ha : b ≤ a) (hs : s ≤ r) : Grain b s f g :=
  let ⟨_, hd, he⟩ := hf
  ⟨_, hd, fun p hp => he p (ctube_mono ha hs hp)⟩

theorem pre (hf : Grain a r f g) (hh : Continuous h) (hm : MapsTo h (ctube b s) (ctube a r)) :
    Grain b s (f ∘ h) (g ∘ h) :=
  let ⟨_, hd, he⟩ := hf
  ⟨_, hd, fun _ hp => (he _ (hm hp)).comp_tendsto hh.continuousAt⟩

@[trans] theorem trans (h₁ : Grain a r f g) (h₂ : Grain a r g h) : Grain a r f h :=
  let ⟨_, hd, he⟩ := h₁
  let ⟨e, hd', he'⟩ := h₂
  ⟨_, hd'.comp hd, fun p hp => ((he p hp).fun_comp e).trans (he' p hp)⟩

theorem compose (hf : Grain a r volumeCoordinates (volumeCoordinates ∘ f))
    (hh : Grain b s volumeCoordinates (volumeCoordinates ∘ h))
    (hc : Continuous f) (hm : MapsTo f (ctube a r) (ctube b s)) :
    Grain a r volumeCoordinates (volumeCoordinates ∘ (h ∘ f)) :=
  hf.trans (hh.pre hc hm)

/-- From core to tube by squeezing. -/
theorem fat (hr : r < π) (hf : Grain 0 0 volumeCoordinates f) (hc : TubePeriodic f) :
    ∀ᶠ a in 𝓝[>] 0, Grain r r volumeCoordinates (f ∘ squeeze a) := by
  obtain ⟨d, hd, he⟩ := hf
  filter_upwards [after_squeeze periodic_volumeCoordinates hc he r,
    Ioc_mem_nhdsGT one_pos] with a he ha
  exact (contract hr ha).trans ⟨d, hd, he⟩

end Grain

end

theorem resize_volumeCoordinates (a b L d : ℝ) (ha : 0 < a) (hb : 0 < b) (hb3 : b < 3)
    (hL : 1 ≤ L) (hd : 1 ≤ d) (he : L ^ 3 = d ^ 2) :
    ∃ M : Motion, M.IsMove ∧ M.IsGevrey ∧ (∃ S, IsCompact S ∧ M.SupportedIn S) ∧
      ∀ x ∈ ctube a b, M 1 (volumeCoordinates x) =
        L • volumeCoordinates !₂[x 0 / d, x 1 / d, x 2] := by
  have dpos := one_pos.trans_le hd
  have ds : d⁻¹ ∈ Ioc 0 1 := ⟨inv_pos.mpr dpos, inv_le_one_of_one_le₀ hd⟩
  simpa only [Function.comp_apply, squeeze, Clasp.vec, div_eq_inv_mul] using
    (Grain.contract Real.pi_gt_three ds).transfer ha.le hb.le (lt_add_one a) hb3 Real.pi_gt_three
      (one_pos.trans_le hL) (fun p hp => by
        have hy : -π < squeeze d⁻¹ p 1 :=
          (abs_lt.mp (((squeeze_abs ds _).trans hp.2).trans_lt Real.pi_gt_three)).1
        rw [detD_comp (gAt_volumeCoordinates hy) (squeeze_gev' _ _), squeeze_jac,
          show detD volumeCoordinates _ = 1 from det_volumeCoordinates hy, one_mul, he, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero _ dpos.ne')])

end VorticityPreparation.VortexWinding

end

end OAI.MathematicalPhysics.NavierStokes
