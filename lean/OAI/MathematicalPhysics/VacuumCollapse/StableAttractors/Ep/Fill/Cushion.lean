module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import Mathlib.Geometry.Manifold.PartitionOfUnity

-- internal

/-!
# Cushioning temporal metrics

For extending to total fields while keeping a compact range of
temporal metrics. A fixed matrix allowing affine blend; and a smooth
clamp as another option.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false

open ER Filter Set Topology

-- begin internal

private lemma temporal_of_split {g : Mat 4} (hs : g.Symm)
    (u : X 4) (hu : u 0 = 1) (hn : g.bil u u < 0)
    (hp : ∀ v ≠ 0, v 0 = 0 → 0 < g.bil v v) :
    Temporal g := by
  refine IsLorentz.oriented_of_pos ⟨hs, u, hn, ?_⟩ (by simpa only [dtCov_dot])
  intro v hv he
  by_cases h : v 0 = 0
  · exact hp v hv h
  have hw : 0 ≤ g.bil (v - v 0 • u) (v - v 0 • u) := by
    by_cases e : v - v 0 • u = 0
    · rw [e, Mat.bil_zero_left]
    exact (hp _ e (by simp [hu])).le
  simp only [Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_smul_left, Mat.bil_smul_right,
    hs.bil v u, he, smul_eq_mul] at hw
  linarith only [hw, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h) hn]

private lemma shared {g b : Ten ℝ} (hg : Temporal (unpack g)) (hb : Temporal (unpack b))
    (u : X 4) (hu : u 0 = 1)
    (ng : (unpackCLM g).bil u u < 0) (nb : (unpackCLM b).bil u u < 0)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    Temporal (unpackCLM (b + r • (g - b))) := by
  rcases hr.1.eq_or_lt with e | hp
  · rw [← e, zero_smul, add_zero]; exact hb
  rw [show b + r • (g - b) = (1 - r) • b + r • g by rw [smul_sub, sub_smul, one_smul]; abel]
  refine temporal_of_split (unpack_swap ((1 - r) • b + r • g)) u hu ?_ ?_
  · rw [map_add, map_smul, map_smul, Mat.add_bil, Mat.smul_bil, Mat.smul_bil]
    exact add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.2) nb.le)
      (mul_neg_of_pos_of_neg hp ng)
  · intro v hv he
    have hv' : dtCov ⬝ᵥ v = 0 := (dtCov_dot v).trans he
    rw [map_add, map_smul, map_smul, Mat.add_bil, Mat.smul_bil, Mat.smul_bil]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) (hb.pos hv hv').le)
      (mul_pos hp (hg.pos hv hv'))

-- end internal

/-- A fixed metric toward which all the metrics in a given compact
range can be affinely tapered. It suffices to make its cone broad
enough to keep the normals timelike. -/
theorem temporal_cushion (C : ℝ) :
    ∃ b : Ten ℝ, Temporal (unpack b) ∧
      ∀ g : Ten ℝ, Temporal (unpack g) → temporalSize (unpack g) ≤ C →
        ∀ r ∈ Icc (0 : ℝ) 1, Temporal (unpack (b + r • (g - b))) := /-impl-/ by
  let F (g : Mat 4) := (Mat.one 3).bil (-g.shift) (-g.shift)
  obtain ⟨A, hA⟩ := (isCompact_temporal 3 C).bddAbove_image (f := F) (by
    intro g hg
    have h := hg.1.shift_reg.continuousAt.neg
    exact (Mat.smooth_bil.continuous.continuousAt.comp
      (continuousAt_const.prodMk (h.prodMk h))).continuousWithinAt)
  let N := |A| + 1
  have n : A < N^2 := by
    dsimp only [N]
    linarith only [le_abs_self A, abs_nonneg A, sq_nonneg |A|]
  let m := Mat.adm N 0 (Mat.one 3)
  have hm : Temporal m := Mat.temporal_adm (by unfold N; positivity) _ .one
  have hu : unpack (pack m) = m := unpack_pack_eq hm.lorentz.symm
  have hb : Temporal (unpack (pack m)) := hu.symm ▸ hm
  refine ⟨pack m, hb, fun g hg hC r hr => ?_⟩
  let G := unpackCLM g
  refine shared hg hb (X.cons 1 (-G.shift)) (by simp) ?_ ?_ hr
  · have ht : Temporal G := hg
    rw [ht.bil]
    simpa using (sq_pos_of_pos ht.lapse_pos)
  · rw [unpackCLM_apply, hu, Mat.bil_adm]
    have hl : F G < N^2 := lt_of_le_of_lt (hA ⟨G, ⟨hg, hC⟩, rfl⟩) n
    simpa [F] using (show -(N^2) + F G < 0 by linarith only [hl])

/-- A natural compact exhaustion in temporal packed metrics. -/
@[expose] def temporalShelf (C : ℝ) : Set (Ten ℝ) :=
  {g | Temporal (unpack g) ∧ temporalSize (unpack g) ≤ C}

theorem shelf_compact (C : ℝ) : IsCompact (temporalShelf C) := /-impl-/ by
  convert (isCompact_temporal 3 C).image packCLM.continuous
  ext g
  constructor
  · intro h
    exact ⟨_, h, pack_unpack g⟩
  · rintro ⟨m, hm, rfl⟩
    simp only [temporalShelf, mem_ofPred_eq, packCLM_apply, unpack_pack_eq hm.1.lorentz.symm]
    exact hm

theorem shelf_nhds {C D : ℝ} {g : Ten ℝ} (lt : C < D) (hg : g ∈ temporalShelf C) :
    temporalShelf D ∈ 𝓝 g := /-impl-/ by
  have h : ContinuousAt unpack g := unpackCLM.continuous.continuousAt
  filter_upwards [h.eventually hg.1.eventually,
    (hg.1.temporalSize_cont.comp h).eventually
      (ge_mem_nhds (lt_of_le_of_lt hg.2 lt))] with x hx h'
  exact ⟨hx (unpack_swap x), h'⟩

/-- Cushion and affine taper within shelves. -/
theorem shelf_cushion (C : ℝ) :
    ∃ D : ℝ, ∃ b ∈ temporalShelf D,
      ∀ g ∈ temporalShelf C, ∀ r ∈ Icc (0 : ℝ) 1, b + r • (g - b) ∈ temporalShelf D := /-impl-/ by
  obtain ⟨b, hb, h⟩ := temporal_cushion C
  let j (p : Ten ℝ × ℝ) := unpackCLM (b + p.2 • (p.1 - b))
  have hj : Continuous j :=
    unpackCLM.continuous.comp
      (continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const)))
  obtain ⟨A, hA⟩ := ((shelf_compact C).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).bddAbove_image (f := temporalSize ∘ j) (by
      intro p hp
      have ht : Temporal (j p) := h _ hp.1.1 hp.1.2 _ hp.2
      exact (ht.temporalSize_cont.comp hj.continuousAt).continuousWithinAt)
  refine ⟨max (temporalSize (unpack b)) A, b, ⟨hb, le_max_left _ _⟩, fun g hg r hr =>
    ⟨h g hg.1 hg.2 r hr, le_max_of_le_right ?_⟩⟩
  exact hA ⟨(g, r), ⟨hg, hr⟩, rfl⟩

/-- A fixed smooth map on metric components, taking values
in a temporal shelf and equal to identity near prescribed shelf. -/
theorem shelf_clamp (C : ℝ) :
    ∃ D : ℝ, ∃ F : Ten ℝ → Ten ℝ, range F ⊆ temporalShelf D ∧
      COn ⊤ F univ ∧ ∀ g ∈ temporalShelf C, F =ᶠ[𝓝 g] id := /-impl-/ by
  obtain ⟨D, b, hb, H⟩ := shelf_cushion (C+1)
  have hi : temporalShelf C ⊆ interior (temporalShelf (C+1)) :=
    fun _ hg => mem_interior_iff_mem_nhds.mpr (shelf_nhds (lt_add_one C) hg)
  obtain ⟨f, h1, h0, hr⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (Ten ℝ)) (n := ⊤) (shelf_compact C).isClosed hi
  refine ⟨D, fun g => b + f g • (g - b), ?_, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    by_cases hg : g ∈ temporalShelf (C+1)
    · exact H g hg _ (hr g)
    · simpa [h0 g hg] using hb
  · intro g _
    exact (contDiff_const.add
      (f.contMDiff.contDiff.smul (contDiff_id.sub contDiff_const))).contDiffAt
  · intro g hg
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hg)] with x hx
    rw [hx, one_smul, add_sub_cancel]
    rfl

/-- A temporal limit from fields with values in a fixed shelf. -/
theorem shelf_cv {g : ℋ TenF}
    (ht : Ev (∀ x, Temporal (tensor g x)))
    (hs : ∃ C : ℝ, Ev (∀ x, temporalSize (tensor g x) ≤ C)) (x : ℋ (X 4)) :
    ∃ a, Cv (g x) a ∧ Temporal (unpack a) := /-impl-/ by
  obtain ⟨C, hC⟩ := hs
  obtain ⟨a, ha, h⟩ := exists_cv_mem (x := g x) (shelf_compact C)
    ((ht.and hC).mono fun h => ⟨h.1 _, h.2 _⟩)
  exact ⟨a, h, ha.1⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
