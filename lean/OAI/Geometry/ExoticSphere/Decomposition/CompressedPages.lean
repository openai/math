import OAI.Geometry.ExoticSphere.Decomposition.CompressionRegion

/-!
An isotopy fixed near the cuffs compresses the western complement into the image of the trimmed
exterior.
-/

namespace OAI.Geometry.ExoticSphere

/-! ## A small contraction -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Compression
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Manifold.TangentOrientation
open Sum (inl inr)
open Western Western.PrismCut ExteriorCoords
open _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.Surface
open Lattice.Pants Lattice.CollarWidth Manifold.Surface.Squaring Lattice.DoubleCover
  Manifold.Surface.RiemannSphere
namespace PlanarCompression

open scoped ContDiff _root_.Manifold
open Real

def scaleFour : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ where
  toFun z := (4 : ℝ) • z
  invFun z := (4 : ℝ)⁻¹ • z
  left_inv z := inv_smul_smul₀ (by norm_num) z
  right_inv z := smul_inv_smul₀ (by norm_num) z
  contMDiff_toFun := (contDiff_const.smul contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.smul contDiff_id).contMDiff

lemma exists_shortIsotopy (f : ℝ → ℂ → ℂ)
    (h : ContDiff ℝ ∞ (uncurry f)) (e : f 0 = id)
    (fixed : ∀ t z, 20 ≤ ‖z‖ → f t z = z) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ p : Manifold.Collars.EmbeddingIsotopy smoothPlane, ∀ t, p.f t =
      f (a*smoothTransition t) := by
  let g := fun t => scaleFour.symm ∘ f t ∘ scaleFour
  have cg : ContDiff ℝ ∞ (uncurry g) :=
    (contDiff_const (c := (4 : ℝ)⁻¹)).smul (h.comp
      (contDiff_fst.prodMk ((contDiff_const (c := (4 : ℝ))).smul contDiff_snd)))
  have g0 : g 0 = id := by
    dsimp only [g]; rw [e, id_comp]
    exact funext (scaleFour.symm_apply_apply)
  obtain ⟨a, l, u, k⟩ : ∃ a, 0 < a ∧ a ≤ 1 ∧
      ∀ t ∈ Icc (0 : ℝ) a, Bijective (f t) ∧ smoothPlane.atlas.LocalDiffeo smoothPlane.atlas (f t) := by
    obtain ⟨b, p, k⟩ := (Metric.nhds_basis_closedBall.mem_iff.mp (Transport.stable g cg g0))
    refine ⟨min b 1, lt_min p zero_lt_one, min_le_right .., ?_⟩
    intro t ht
    have q : ∀ z, 7 ≤ ‖z‖ → g t z = z := by
      intro z hz
      simp only [g, comp_apply]
      rw [fixed, Diffeomorph.symm_apply_apply]
      change _ ≤ ‖(4 : ℝ) • z‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith
    have tb : t ∈ Metric.closedBall 0 b := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans (min_le_left ..)
    have pos := k tb q
    rw [show f t = scaleFour ∘ g t ∘ scaleFour.symm by
      ext z; simp [g]]
    exact ⟨scaleFour.bijective.comp ((Transport.bijective_of_fixed pos q).comp
          scaleFour.symm.bijective),
      SmoothStructure.LocalDiffeo.comp
        (SmoothStructure.LocalDiffeo.comp scaleFour.symm.isLocalDiffeomorph pos.regular)
        scaleFour.isLocalDiffeomorph⟩
  have m (t) : a*smoothTransition t ∈ Icc (0 : ℝ) a :=
    ⟨mul_nonneg l.le (smoothTransition.nonneg _),
      mul_le_of_le_one_right l.le (smoothTransition.le_one _)⟩
  refine ⟨a, ⟨l, u⟩, ⟨_, ?_, ?_, fun t => (k _ (m t)).2,
    fun t => (k _ (m t)).1.1⟩, fun _ => rfl⟩
  · intro z
    rw [smoothTransition.zero, mul_zero, e]
    rfl
  · exact h.contMDiff.comp
      (((contDiff_const.mul smoothTransition.contDiff).contMDiff.comp contMDiff_fst).prodMk_space
        contMDiff_snd)

def contractReal (t x : ℝ) : ℝ :=
  x - t * smoothTransition (-x) * x -
    t * smoothTransition (x-1) * (x-1)

lemma contractReal_bounds (t x : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    min x 1 ≤ contractReal t x ∧ contractReal t x ≤ max x 0 ∧
      (contractReal t x = x → 0 < t → x ∈ Icc (0 : ℝ) 1) := by
  have s (y) : t*smoothTransition y ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht.1 (smoothTransition.nonneg _),
      (mul_le_of_le_one_right ht.1 (smoothTransition.le_one _)).trans ht.2⟩
  unfold contractReal
  rcases lt_or_ge x 0 with l|l
  · have a := s (-x)
    rw [min_eq_left (by linarith), max_eq_right l.le,
      smoothTransition.zero_of_nonpos (show x-1 ≤ 0 by linarith),
      mul_zero, zero_mul, sub_zero]
    refine ⟨by linarith [mul_nonpos_of_nonneg_of_nonpos a.1 l.le],
      sub_nonpos.mpr ((one_mul x).symm.trans_le
        (mul_le_mul_of_nonpos_right a.2 l.le)), fun e u => ?_⟩
    have := mul_neg_of_pos_of_neg (mul_pos u
      (smoothTransition.pos_of_pos (neg_pos.mpr l))) l
    linarith
  rw [max_eq_left l, smoothTransition.zero_of_nonpos (neg_nonpos.mpr l),
    mul_zero, zero_mul, sub_zero]
  rcases le_or_gt x 1 with u|u
  · rw [min_eq_left u, smoothTransition.zero_of_nonpos (sub_nonpos.mpr u)]
    rw [mul_zero, zero_mul, sub_zero]
    exact ⟨le_rfl, le_rfl, fun _ _ => ⟨l, u⟩⟩
  have a := s (x-1)
  have b := sub_pos.mpr u
  have k := mul_nonneg a.1 b.le
  have j := mul_le_mul_of_nonneg_right a.2 b.le
  rw [min_eq_right u.le]
  refine ⟨by linarith, by linarith, fun e p => ?_⟩
  have := mul_pos (mul_pos p (smoothTransition.pos_of_pos b)) b
  linarith

def contractPlane (t : ℝ) (z : ℂ) : ℂ :=
  ⟨contractReal t z.re, (1-t)*z.im⟩

lemma contractPlane_zero (z) : contractPlane 0 z = z := by simp [contractPlane, contractReal]

lemma contractPlane_smooth : ContDiff ℝ ∞ (uncurry contractPlane) := by
  have re : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have im : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  apply Complex.equivRealProdCLM.symm.contDiff.comp (f := fun z : ℝ × ℂ =>
    (contractReal z.1 z.2.re, (1-z.1)*z.2.im))
  have s : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold contractReal
  fun_prop

lemma contractPlane_contractsTowardInterval {t} (h : t ∈ Icc (0 : ℝ) 1) (z) :
    ContractsTowardInterval z (contractPlane t z) := by
  refine ⟨(contractReal_bounds _ _ h).1, (contractReal_bounds _ _ h).2.1, ?_⟩
  have a := sub_nonneg.mpr h.2
  have b := sub_le_self (1 : ℝ) h.1
  rcases le_total 0 z.im with p|p
  · rw [min_eq_left p, max_eq_right p]
    exact ⟨mul_nonneg a p, mul_le_of_le_one_left p b⟩
  rw [min_eq_right p, max_eq_left p]
  exact ⟨(one_mul z.im).symm.trans_le (mul_le_mul_of_nonpos_right b p),
    mul_nonpos_of_nonneg_of_nonpos a p⟩

def taxicabNorm (z : ℂ) := |z.re| + |z.im|

lemma ContractsTowardInterval.less {z w} (h : ContractsTowardInterval z w) (n : w ≠ z) :
    taxicabNorm w < taxicabNorm z := by
  have x : |w.re| ≤ |z.re| := by simpa using h.re_abs 0 le_rfl zero_le_one
  have y := h.im_abs
  unfold taxicabNorm
  by_contra! l
  have p : |w.re| = |z.re| := by linarith
  have q : |w.im| = |z.im| := by linarith
  apply n
  apply Complex.ext
  · rcases le_total 0 z.re with l|l
    · rwa [abs_of_nonneg (h.branchCondition_of l), abs_of_nonneg l] at p
    have k : w.re ≤ 0 := h.re_upper.trans (max_le l le_rfl)
    rwa [abs_of_nonpos k, abs_of_nonpos l, neg_inj] at p
  rcases le_total 0 z.im with l|l
  · rwa [abs_of_nonneg ((le_min le_rfl l).trans h.down.1), abs_of_nonneg l] at q
  rwa [abs_of_nonpos (h.down.2.trans (max_le le_rfl l)), abs_of_nonpos l, neg_inj] at q

lemma contractPlane_fix {t} (h : t ∈ Ioc (0 : ℝ) 1) {z} (f : contractPlane t z = z) (d) :
    z ∈ targetRegion d := by
  have p := (contractReal_bounds t z.re ⟨h.1.le, h.2⟩).2.2 (congrArg Complex.re f) h.1
  have a : (1-t)*z.im = z.im := congrArg Complex.im f
  have i : z.im = 0 := by
    apply (mul_eq_zero.mp (show t*z.im = 0 by linarith)).resolve_left h.1.ne'
  rw [show z = ↑z.re from Complex.ext rfl i]
  exact interval_subset_targetRegion d _ p

def fixedDepth : Half := ⟨1/8, by constructor <;> norm_num⟩

lemma fixedDepth_pos : 0 < fixedDepth := by
  norm_num [show (0 : Half) < fixedDepth ↔ (0 : ℝ) < 1/8 from Iff.rfl]

lemma fixedDepth_lt : fixedDepth < quarter := by
  change (1 : ℝ)/8 < 1/4; norm_num

lemma fixedDepth_collarPoint (d c x) : collarPoint d c x 0 ∈ holeDisks d fixedDepth :=
  mem_iUnion.mpr ⟨_, (collarPoint_radius ..).trans_lt (collarRadius_strict d c fixedDepth_pos),
    collarPoint_branchCondition _ _ _ _⟩

lemma exists_planarIsotopy (d) :
    ∃ p : Manifold.Collars.EmbeddingIsotopy smoothPlane,
      (∀ t z, ContractsTowardInterval z (p.f t z)) ∧
      (∀ t z, z ∈ holeDisks d fixedDepth → p.f t z = z) ∧
      ∀ z ∈ range (surfaceCoord d) \ targetRegion d, taxicabNorm (p.f 1 z) < taxicabNorm z := by
  let V := Metric.ball (0 : ℂ) 20 \ closure (holeDisks d fixedDepth)
  have hv : IsOpen V := Metric.isOpen_ball.sdiff isClosed_closure
  have within : range (surfaceCoord d) \ targetRegion d ⊆ V := by
    rintro z ⟨hz, n⟩
    refine ⟨mem_ball_zero_iff.mpr
      (((mem_surfaceRange ..).mp hz).1.trans_lt ?_), ?_⟩
    · cases d
      · change ((1 : ℝ)/16)⁻¹ < 20; norm_num
      change ((1 : ℝ)/4)⁻¹ < 20; norm_num
    intro g
    exact n (Or.inl (closure_subset_larger_disks d fixedDepth_lt g))
  obtain ⟨b, bs, sm, box⟩ := hv.exists_contDiff_support_eq (n := ⊤)
  let f := fun t z => contractPlane (t*b z) z
  have fixed (t z) (n : z ∉ V) : f t z = z := by
    have k : b z = 0 := not_not.mp (fun h => n (bs.le h))
    simp only [f, k, mul_zero, contractPlane_zero]
  obtain ⟨a, ha, p, e⟩ := exists_shortIsotopy f
    (contractPlane_smooth.comp ((contDiff_fst.mul (sm.comp contDiff_snd)).prodMk contDiff_snd))
    (by ext; simp [f, contractPlane_zero])
    (fun t z h => fixed t z (fun k => h.not_gt (mem_ball_zero_iff.mp k.1)))
  have sh (t z) : ContractsTowardInterval z (p.f t z) := by
    rw [e]
    have q := box (mem_range_self z)
    have n := mul_nonneg ha.1.le (smoothTransition.nonneg t)
    exact contractPlane_contractsTowardInterval ⟨mul_nonneg n q.1,
        (mul_le_of_le_one_right n q.2).trans
      ((mul_le_of_le_one_right ha.1.le (smoothTransition.le_one t)).trans ha.2)⟩ z
  refine ⟨p, sh, fun t z hz => ?_, fun z hz => (sh 1 z).less ?_⟩
  · rw [e]; exact fixed _ _ (fun g => g.2 (subset_closure hz))
  rw [e, smoothTransition.one, mul_one]
  have q := box (mem_range_self z)
  have n : b z ≠ 0 := bs.ge (within hz)
  exact fun h => hz.2 (contractPlane_fix
    ⟨mul_pos ha.1 (q.1.lt_of_ne n.symm), (mul_le_of_le_one_right ha.1.le q.2).trans ha.2⟩ h d)

lemma enter_targetRegion (d) (f : ℂ → ℂ) (ct : Continuous f)
    (maps : MapsTo f (range (surfaceCoord d)) (range (surfaceCoord d)))
    (captive : MapsTo f (targetRegion d) (targetRegion d))
    (less : ∀ z ∈ range (surfaceCoord d) \ targetRegion d, taxicabNorm (f z) < taxicabNorm z) :
    ∃ n, MapsTo (f^[n]) (range (surfaceCoord d)) (targetRegion d) := by
  rcases (range (surfaceCoord d) \ targetRegion d).eq_empty_or_nonempty with h|h
  · exact ⟨0, sdiff_eq_empty.mp h⟩
  have mc : Continuous taxicabNorm := by unfold taxicabNorm; fun_prop
  obtain ⟨y, my, k⟩ := (verticalTrim_gap d).exists_isMinOn h
    (mc.sub (mc.comp ct)).continuousOn
  obtain ⟨z, mz, l⟩ := (verticalTrim_gap d).exists_isMaxOn h mc.continuousOn
  let δ := taxicabNorm y - taxicabNorm (f y)
  have g (n : ℕ) {x} (m : x ∈ range (surfaceCoord d)) (b : f^[n] x ∉ targetRegion d) :
      (n : ℝ) * δ ≤ taxicabNorm x := by
    induction n generalizing x with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    | succ n ih =>
      have out : x ∉ targetRegion d := fun e => b ((captive.iterate _ ) e)
      rw [iterate_succ_apply] at b
      have kd : δ ≤ taxicabNorm x - taxicabNorm (f x) := k ⟨m, out⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [ih (maps m) b]
  obtain ⟨n, s⟩ := exists_nat_gt (taxicabNorm z / δ)
  refine ⟨n, fun x mx => ?_⟩
  by_contra b
  have high := (div_lt_iff₀ (show 0 < δ from sub_pos.mpr (less _ my))).mp s
  have out : x ∉ targetRegion d := fun e => b ((captive.iterate n) e)
  exact high.not_ge ((g n mx b).trans (l ⟨mx, out⟩))

lemma iterate_isotopy (p : Manifold.Collars.EmbeddingIsotopy smoothPlane) (n : ℕ) :
    ∃ q : Manifold.Collars.EmbeddingIsotopy smoothPlane, ∀ t, q.f t = (p.f t)^[n] := by
  induction n with
  | zero => exact ⟨Manifold.Collars.EmbeddingIsotopy.refl _,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨q, e⟩ := ih
    exact ⟨p.trans q, fun t =>
      congrArg (fun g => g ∘ p.f t) (e t)⟩

lemma exists_surfaceCompression (d) :
    ∃ q : Manifold.Collars.EmbeddingIsotopy (interior d),
      q.CompressesTo (interiorCoord d ⁻¹' targetRegion d) ∧
      (∀ t x, interiorCoord d x ∈ holeDisks d fixedDepth → q.f t x = x) := by
  obtain ⟨p, sh, h, less⟩ := exists_planarIsotopy d
  have maps (t) := mapsTo_surfaceRange d (p.inj t) (fun z => (sh t z).size)
    (fun _ g => h _ _ (closure_subset_larger_disks d fixedDepth_pos (subset_closure g)))
  have tracks (t) := mapsTo_interiorRange d _ (p.inj t) (maps t)
    (fun z => (sh t z).size) (fun _ _ => h _ _ (fixedDepth_collarPoint ..))

  have capt (t) : MapsTo (p.f t) (targetRegion d) (targetRegion d) :=
    fun z => contract_mem_targetRegion d (sh t z)
  obtain ⟨n, k⟩ := enter_targetRegion d _ (p.loc 1).contMDiff.continuous
    (maps 1) (capt 1) less
  obtain ⟨r, g⟩ := iterate_isotopy p n
  obtain ⟨q, w⟩ :=
    r.pull (B := interior d) (interiorCoord d) (interiorCoord_loc d) (interiorCoord_inj d)
    (fun t => by rw [g]; exact (tracks t).iterate n)
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · intro t x m
    rw [mem_preimage, w, g]
    exact (capt t).iterate n m
  · intro x
    rw [mem_preimage, w, g]
    exact k (mem_range_self _)
  intro t x hx
  apply interiorCoord_inj d
  rw [w, g]
  exact iterate_fixed (h t _ hx) _

open Lattice.WestDecomposition

def sumIsotopy {n} {A B : OpenManifold n} (p : Manifold.Collars.EmbeddingIsotopy A)
    (q : Manifold.Collars.EmbeddingIsotopy B) :
    Manifold.Collars.EmbeddingIsotopy (A.sum B) where
  f t := Sum.map (p.f t) (q.f t)
  zero := by
    rintro (x|x)
    · exact congrArg inl (p.zero x)
    exact congrArg inr (q.zero x)
  smooth := by
    have a := SmoothStructure.localDiffeo_inl A.atlas B.atlas
    have b := SmoothStructure.localDiffeo_inr A.atlas B.atlas
    rintro ⟨t,x|x⟩
    · exact SmoothStructure.LocalDiffeoAt.contMDiffAt_cancel_right
        (SmoothStructure.LocalDiffeo.prod Manifold.Orientation.realLine.atlas.id_local a (t, x)) (a.contMDiff.comp p.smooth _)
    exact SmoothStructure.LocalDiffeoAt.contMDiffAt_cancel_right
        (SmoothStructure.LocalDiffeo.prod Manifold.Orientation.realLine.atlas.id_local b (t, x)) (b.contMDiff.comp q.smooth _)
  loc t := SmoothStructure.LocalDiffeo.sum _ _ (p.loc t) (q.loc t)
  inj t := (Sum.map_injective ..).mpr ⟨p.inj t, q.inj t⟩

def fixedCollars := {x : VerticalBundles | (componentCoords (projectSurface x)).2 ∈ holeDisks (ramifiedComponent (componentCoords (projectSurface x)).1) fixedDepth}

lemma fixedCollars_open : IsOpen fixedCollars := by
  have h (d) : IsOpen ({x : Circle × (surface d) | surfaceCoord d x.2 ∈ holeDisks d fixedDepth}) :=
    (holeDisks_open d fixedDepth).preimage ((surfaceCoord_emb d).continuous.comp continuous_snd)
  exact isOpen_sum_iff.mpr ⟨h true, isOpen_sum_iff.mpr ⟨h false, h false⟩⟩

lemma fixedCollars_vert (c i x) :
    verticalPieces.collar.boundary (verticalCharts.chart (verticalIndex c i) x) ∈ fixedCollars := by
  erw [fixedCollars, mem_ofPred, show verticalPieces.collar.boundary _ = verticalPieces.collar.map
      (_, 0) from rfl,
      projectSurface_vert, componentCoords_attachedCollar]
  exact fixedDepth_collarPoint ..

lemma mem_interiorTrim (x) : x ∈ interiorTrim ↔
    (componentCoords (projectSurface (verticalPieces.inner.f x))).2 ∈ targetRegion
      (ramifiedComponent (componentCoords (projectSurface (verticalPieces.inner.f x))).1) :=
  verticalTrim_componentCoords _

lemma exists_verticalCompression :
    ∃ q : Manifold.Collars.EmbeddingIsotopy verticalInterior, FixedNearCuffs q ∧
      q.CompressesTo interiorTrim := by
  choose a g h using exists_surfaceCompression
  let b := fun d => (Manifold.Collars.EmbeddingIsotopy.refl smoothCircle).prod (a d)
  let q : Manifold.Collars.EmbeddingIsotopy verticalInterior :=
    sumIsotopy (b true) (sumIsotopy (b false) (b false))
  refine ⟨q, ?_, ?_, ?_⟩
  · intro y
    have m : verticalPieces.collar.boundary (verticalTori y) ∈ fixedCollars := by
      rcases y with ⟨i,x⟩|⟨i,x⟩
      · exact fixedCollars_vert false i x
      exact fixedCollars_vert true i x
    filter_upwards [fixedCollars_open.eventually_mem m] with z hz
    rintro (⟨u,x⟩|⟨u,x⟩|⟨u,x⟩) rfl t
    · exact congrArg inl (Prod.ext rfl (h true t x hz))
    · exact congrArg (inr ∘ inl) (Prod.ext rfl (h false t x hz))
    exact congrArg (inr ∘ inr) (Prod.ext rfl (h false t x hz))
  · intro t x hx
    rw [mem_interiorTrim] at hx ⊢
    rcases x with ⟨u,x⟩|⟨u,x⟩|⟨u,x⟩
    · exact (g true).maps t (x := x) hx
    · exact (g false).maps t (x := x) hx
    exact (g false).maps t (x := x) hx

  intro x
  rw [mem_interiorTrim]
  rcases x with ⟨u,x⟩|⟨u,x⟩|⟨u,x⟩
  · exact (g true).into x
  · exact (g false).into x
  exact (g false).into x

lemma compressesComplement : CompressesComplement := by
  obtain ⟨p, h, g⟩ := exists_verticalCompression
  exact exterior_compressesComplement quarter_pos (trimImage_subset_outsideCollar _)
    (exterior_isotopy p h g)

end PlanarCompression
end Decomposition.Compression

namespace Decomposition

namespace Compression
open Western

def diagram : TrimDiagram presentation :=
  mkDiagram ExteriorCoords.trim_avoids_removedVertex PlanarCompression.compressesComplement

end Compression

def compressedPages : CompressedPages westPages :=
  Compression.diagram.toCompressedPages

end Decomposition

end

end OAI.Geometry.ExoticSphere
