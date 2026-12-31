module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import OAI.Analysis.VectorCalculus.PartialDerivatives
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.MetricSpace.CoveringNumbers
import OAI.Analysis.VectorCalculus.IntegrationByParts
import OAI.Analysis.VectorCalculus.Identities

/-!
# Three colours on a mesh

The box arrangement from Paper I, §6 (separating the three components).
Instead of cubes we use small balls at a finite separated net. We isolate
here the weak-error estimate, to test later against heat-smoothed fields.
Then we construct appropriate coloured bumps to sit on this mesh,
via compact seed and displacement profiles (§2).
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

namespace VorticityPreparation.ClosedMotion

open Set Metric _root_.MeasureTheory Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff FastVector

/-!
## Geometry

A mesh has centres in K and a partition of K into small cells indexed
by centres. These are for the input averages. Separately, each centre has
a zone; inside that, three patches (small balls) on which the coloured
bumps will sit. The zones are disjoint, not related to the partition
except through proximity.
-/

/-- A finite net with a measurable partition subordinate to it. -/
structure Mesh (K : Set R3) where
  δ : ℝ
  pos : 0 < δ
  n : ℕ
  center : Fin n → R3
  center_mem : ∀ i, center i ∈ K
  sep : Pairwise fun i j => 10 * δ < dist (center i) (center j)
  cell : Fin n → Set R3
  measurable : ∀ i, MeasurableSet (cell i)
  cell_sub : ∀ i, cell i ⊆ closedBall (center i) (10 * δ)
  disjoint : Pairwise (Function.onFun Disjoint cell)
  cover : ⋃ i, cell i = K

namespace Mesh
variable {K : Set R3}

theorem exists_mesh (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) : ∃ m : Mesh K, m.δ = δ := by
  let r : ℝ≥0 := ⟨10 * δ, by positivity⟩
  have hr : 0 < r := show (0 : ℝ) < 10 * δ by positivity
  have hp : packingNumber r K < ⊤ := by
    obtain ⟨s, -, hs, hc⟩ := exists_finite_isCover_of_isCompact (ε := r / 2) (by positivity) hK
    rw [show r = 2 * (r / 2) by rw [mul_comm, div_mul_cancel₀ _ (by norm_num)]]
    exact (packingNumber_two_mul_le_externalCoveringNumber ..).trans_lt
      (hc.externalCoveringNumber_le_encard.trans_lt (encard_lt_top_iff.mpr hs))
  let S := maximalSeparatedSet r K
  have hs : S.Finite := encard_lt_top_iff.mp ((encard_maximalSeparatedSet hp.ne).trans_lt hp)
  let := hs.fintype
  let e := (Fintype.equivFin S).symm
  let U i := K ∩ closedBall (e i : R3) (10 * δ)
  have hu i : MeasurableSet (U i) := hK.measurableSet.inter measurableSet_closedBall
  refine ⟨⟨δ, hδ, _, fun i => e i, fun i => maximalSeparatedSet_subset (e i).2, ?_,
    disjointed U, ?_, fun i x hx => (disjointed_le U i hx).2, disjoint_disjointed U, ?_⟩, rfl⟩
  · intro i j hij
    have := isSeparated_maximalSeparatedSet (e i).2 (e j).2 (fun h =>
      hij (e.injective (Subtype.ext h)))
    exact not_le.mp (fun h => not_le.mpr this (edist_le_coe.mpr h))
  · intro i
    rw [disjointed_apply, Finset.sup_eq_iSup]
    exact (hu i).diff (.iUnion fun i => .iUnion fun _ => hu i)
  · refine (iSup_disjointed U).trans (show ⋃ i, U i = K from ?_)
    apply Subset.antisymm (iUnion_subset fun i => inter_subset_left)
    intro x hx
    obtain ⟨y, hy, h⟩ := isCover_maximalSeparatedSet hp.ne hx
    refine mem_iUnion.mpr ⟨e.symm ⟨y, hy⟩, hx, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact edist_le_coe.mp h

variable (m : Mesh K)

/-- Indices of the patches, including their orientation. -/
abbrev Index := Fin m.n × Fin 3

def site (p : m.Index) := m.center p.1 + (3 * m.δ) • unitVec p.2

def patch (p : m.Index) := closedBall (m.site p) m.δ

private lemma site_dist (p) : dist (m.site p) (m.center p.1) = 3 * m.δ := by
  have := m.pos
  simp [site, dist_eq_norm, norm_smul, unitVec, abs_of_pos this]

def zone (i) := closedBall (m.center i) (4 * m.δ)

private lemma disjoint_zone : Pairwise fun i j => Disjoint (m.zone i) (m.zone j) := by
  intro i j h
  exact closedBall_disjoint_closedBall (by linarith [m.sep h, m.pos])

lemma patch_sub (p) : m.patch p ⊆ m.zone p.1 := by
  intro x hx
  have hx' : dist x (m.site p) ≤ m.δ := hx
  exact (dist_triangle _ (m.site p) _).trans (by rw [site_dist]; linarith)

lemma disjoint_patch : Pairwise fun p q => Disjoint (m.patch p) (m.patch q) := by
  intro p q hpq
  have := m.pos
  by_cases h : p.1 = q.1
  · have h' : p.2 ≠ q.2 := fun h' => hpq (Prod.ext h h')
    apply closedBall_disjoint_closedBall
    rw [site, site, h, dist_add_left, dist_eq_norm]
    apply lt_of_lt_of_le _ (PiLp.norm_apply_le _ p.2)
    simp [unitVec, h', abs_of_pos this]
    linarith
  · exact (m.disjoint_zone h).mono (m.patch_sub p) (m.patch_sub q)

lemma exists_inside (hK : IsCompact K) {U} (hU : IsOpen U) (hsub : K ⊆ U)
    {r : ℝ} (hr : 0 < r) : ∃ m : Mesh K, m.δ ≤ r ∧ ∀ i, m.zone i ⊆ U := by
  obtain ⟨ε, he, hin⟩ := hK.exists_cthickening_subset_open hU hsub
  rw [hK.cthickening_eq_biUnion_closedBall he.le] at hin
  obtain ⟨m, hm⟩ := exists_mesh hK (δ := min r (ε / 4)) (by positivity)
  refine ⟨m, hm.trans_le (min_le_left ..), fun i => ?_⟩
  have : 4 * m.δ ≤ ε := by linarith [hm.trans_le (min_le_right _ _)]
  exact (closedBall_subset_closedBall this).trans
    ((subset_biUnion_of_mem (m.center_mem i)).trans hin)

/-! ## Fitting cell impulses into the patches -/

private lemma dim : Module.finrank ℝ R3 = 3 := by simp [R3, V]

def factor : ℝ := 10 ^ 3 * volume.real (ball (0 : R3) 1)

private lemma vol_large (i) :
    volume.real (closedBall (m.center i) (10 * m.δ)) = factor * m.δ ^ 3 := by
  rw [Measure.addHaar_real_closedBall _ _ (by have := m.pos; positivity), dim, factor]
  ring

private lemma vol_cell (i) : volume.real (m.cell i) ≤ factor * m.δ ^ 3 := by
  rw [← m.vol_large i]
  exact measureReal_mono (m.cell_sub i) (measure_closedBall_lt_top.ne)

/-- Velocity datum of one colour: the total component on the cell divided
by the patch scaling volume factor. -/
def coeff (v : R3 → C3) (p : m.Index) :=
  ((m.δ ^ 3)⁻¹ • (∫ x in m.cell p.1, v x)) p.2

lemma cell_lt_top (i) : volume (m.cell i) < ⊤ :=
  lt_of_le_of_lt (measure_mono (m.cell_sub i)) measure_closedBall_lt_top

variable {v : R3 → C3} {M : ℝ}

private lemma coeff_le (hv : ∀ x, ‖v x‖ ≤ M) (p : m.Index) :
    ‖m.coeff v p‖ ≤ M * (volume.real (m.cell p.1) / m.δ ^ 3) := by
  refine (PiLp.norm_apply_le _ _).trans ?_
  have := m.pos
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ _ * (M * volume.real (m.cell p.1)) := mul_le_mul_of_nonneg_left
              (norm_setIntegral_le_of_norm_le_const (m.cell_lt_top _) (fun x _ => hv x))
              (by positivity)
       _ = _ := by ring

lemma coeff_le_uniform (hv : ∀ x, ‖v x‖ ≤ M) (p : m.Index) :
    ‖m.coeff v p‖ ≤ M * factor := by
  refine (m.coeff_le hv p).trans (mul_le_mul_of_nonneg_left ?_
    ((norm_nonneg _).trans (hv 0)))
  exact (div_le_iff₀ (pow_pos m.pos 3)).mpr (m.vol_cell _)

def coord (p) (x : R3) := m.δ⁻¹ • (x - m.site p)

lemma coord_norm (p) (x) : ‖m.coord p x‖ ≤ 1 ↔ x ∈ m.patch p := by
  rw [coord, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr m.pos.le),
    inv_mul_le_iff₀ m.pos, mul_one, ← dist_eq_norm]
  rfl

/-- A triple of normalized (not necessarily positive) packet shapes. -/
structure Shape where
  ψ : Fin 3 → R3 → ℝ
  cont : ∀ j, Continuous (ψ j)
  supp : ∀ j, Function.support (ψ j) ⊆ closedBall 0 1
  mass : ∀ j, ∫ x, ψ j x = 1
  size : ℝ
  nonneg : 0 ≤ size
  bound : ∀ j x, |ψ j x| ≤ size

variable (s : Shape)

def tile (v : R3 → C3) (p : m.Index) (x : R3) : C3 :=
  m.coeff v p • s.ψ p.2 (m.coord p x) • unitVec p.2

def groupTile (v) (i : Fin m.n) (x : R3) := ∑ j : Fin 3, m.tile s v (i, j) x

/-- Mesh impulse: replace the cell data by three separate colours. -/
def fill (v) (x : R3) := ∑ p, m.tile s v p x

lemma fill_eq (v) (x) : m.fill s v x = ∑ i, m.groupTile s v i x :=
  Fintype.sum_prod_type _

lemma tile_supp (v) (p) : Function.support (m.tile s v p) ⊆ m.patch p := by
  intro x hx
  rw [← coord_norm, ← dist_zero_right]
  apply s.supp p.2
  intro h
  exact hx (by simp [tile, h])

lemma tile_cont (v) (p) : Continuous (m.tile s v p) := by
  have := s.cont p.2
  unfold tile coord
  fun_prop

lemma tile_int (v) (p) : Integrable (m.tile s v p) :=
  (m.tile_cont s v p).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) (m.tile_supp s v p))

lemma tile_bound (v) (p) (x) :
    ‖m.tile s v p x‖ ≤ ‖m.coeff v p‖ * s.size := by
  simp only [tile, norm_smul, Real.norm_eq_abs]
  simpa [unitVec] using mul_le_mul_of_nonneg_left (s.bound p.2 (m.coord p x))
    (norm_nonneg (m.coeff v p))

lemma integral_tile (v) (p) :
    ∫ x, m.tile s v p x = (∫ x in m.cell p.1, v x) p.2 • unitVec p.2 := by
  have hi : (∫ x, s.ψ p.2 (m.coord p x)) = m.δ ^ 3 := by
    unfold coord
    rw [integral_sub_right_eq_self (fun x => s.ψ p.2 (m.δ⁻¹ • x)),
      Measure.integral_comp_inv_smul_of_nonneg _ _ m.pos.le, dim, s.mass, smul_eq_mul, mul_one]
  unfold tile
  rw [integral_smul, integral_smul_const, hi, smul_comm, ← smul_assoc]
  congr 1
  exact smul_inv_smul₀ (pow_ne_zero _ m.pos.ne') ((∫ x in m.cell p.1, v x) p.2)

private lemma norm_single_sum {ι} [Fintype ι] {g : ι → R3 → C3} {S : ι → Set R3}
    (hs : ∀ i, Function.support (g i) ⊆ S i)
    (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (x : R3) (h : ∀ i, ‖g i x‖ ≤ M) (hn : 0 ≤ M) :
    ‖∑ i, g i x‖ ≤ M := by
  by_cases he : ∃ i, g i x ≠ 0
  · obtain ⟨i, hi⟩ := he
    rw [Fintype.sum_eq_single i (fun j hji => Function.support_subset_iff'.mp (hs j) _
      (Set.disjoint_right.mp (hd hji) (hs i hi)))]
    exact h i
  · push Not at he
    simpa [he]

lemma fill_bound (hv : ∀ x, ‖v x‖ ≤ M) (x) :
    ‖m.fill s v x‖ ≤ (M * factor) * s.size := by
  have hm := (norm_nonneg _).trans (hv 0)
  have := s.nonneg
  apply norm_single_sum (m.tile_supp s v) m.disjoint_patch
  · exact fun p => (m.tile_bound s v p x).trans <|
      mul_le_mul_of_nonneg_right (m.coeff_le_uniform hv p) s.nonneg
  · unfold factor
    positivity

lemma fill_cont (v) : Continuous (m.fill s v) := continuous_finsetSum _ fun _ _ => m.tile_cont ..

private lemma group_supp (v) (i) :
    Function.support (m.groupTile s v i) ⊆ m.zone i := by
  refine Function.support_subset_iff'.mpr fun _ hx => Finset.sum_eq_zero fun j _ =>
    Function.support_subset_iff'.mp ((m.tile_supp s v (i, j)).trans (m.patch_sub _)) _ hx

lemma fill_supp (v) :
    Function.support (m.fill s v) ⊆ ⋃ i, m.zone i := by
  refine Function.support_subset_iff'.mpr fun _ hx => ?_
  rw [fill_eq]
  exact Finset.sum_eq_zero fun i _ => Function.support_subset_iff'.mp (m.group_supp s v i) _
    (fun h => hx (mem_iUnion.mpr ⟨i, h⟩))

lemma fill_integral (v) (i) :
    ∫ x in m.zone i, m.fill s v x = ∫ x in m.cell i, v x := by
  have he : EqOn (m.fill s v) (m.groupTile s v i) (m.zone i) := by
    intro x hx
    rw [fill_eq]
    exact Fintype.sum_eq_single i fun j h =>
      Function.support_subset_iff'.mp (m.group_supp s v j) _
        (Set.disjoint_right.mp (m.disjoint_zone h) hx)
  have he' := Function.support_subset_iff'.mp (m.group_supp s v i)
  have hz : MeasurableSet (m.zone i) := measurableSet_closedBall
  rw [setIntegral_congr_fun hz he, setIntegral_eq_integral_of_forall_compl_eq_zero he']
  unfold groupTile
  rw [integral_finsetSum _ (fun j _ => m.tile_int s v (i, j))]
  simp_rw [integral_tile]
  ext j
  simp [unitVec, Pi.single_apply]

variable {g : R3 → C3} {L : ℝ≥0} {U : Set R3}

/-! ## A Lipschitz test sees only the averages -/

private lemma quadrature (B : Fin m.n → Set R3) (hb : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (Function.onFun Disjoint B))
    (hs : ∀ i, B i ⊆ closedBall (m.center i) (10 * m.δ))
    (hin : ∀ i, B i ⊆ U) (hu : volume U < ⊤)
    (hg : LipschitzWith L g) (hc : Continuous v)
    (hv : ∀ x, ‖v x‖ ≤ M) (hsupp : Function.support v ⊆ ⋃ i, B i) :
    ‖(∫ x, ⟪g x, v x⟫) - ∑ i, ⟪g (m.center i), ∫ x in B i, v x⟫‖ ≤
      (L * (10 * m.δ)) * M * volume.real U := by
  have hi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R3 → E}
      (hf : Continuous f) (i) : IntegrableOn f (B i) volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set (hs i)
  have hf i : volume (B i) < ⊤ := (measure_mono (hin i)).trans_lt hu
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ i, B i)
        (f := fun x => ⟪g x, v x⟫) ?_,
      integral_iUnion_fintype hb hd (hi (hg.continuous.inner hc)),
      ← Finset.sum_sub_distrib]
  · have := m.pos
    have := (norm_nonneg _).trans (hv 0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (measureReal_mono
      (iUnion_subset hin) hu.ne) (by positivity))
    rw [measureReal_iUnion_fintype hd hb (fun i => (hf i).ne), Finset.mul_sum]
    apply norm_sum_le_of_le
    intro i _
    have he : (∫ x in B i, ⟪g (m.center i), v x⟫) =
        ⟪g (m.center i), ∫ x in B i, v x⟫ :=
      (innerSL ℝ (g (m.center i))).integral_comp_comm (hi hc i)
    rw [← he, ← integral_sub (hi (hg.continuous.inner hc) i)
      (hi (continuous_const.inner hc) i)]
    apply norm_setIntegral_le_of_norm_le_const (hf i)
    intro x hx
    rw [← inner_sub_left]
    refine (norm_inner_le_norm ..).trans (mul_le_mul ?_ (hv x) (norm_nonneg _) (by positivity))
    rw [← dist_eq_norm]
    exact (hg.dist_le_mul ..).trans (mul_le_mul_of_nonneg_left (hs i hx) (by positivity))
  · intro x hx
    rw [Function.support_subset_iff'.mp hsupp _ hx, inner_zero_right]

/-- Mesh error against a Lipschitz test. Used with heat-smoothed tests. -/
lemma fill_test (hin : ∀ i, m.zone i ⊆ U) (hKU : K ⊆ U) (hu : volume U < ⊤)
    (hg : LipschitzWith L g) (hc : Continuous v)
    (hv : ∀ x, ‖v x‖ ≤ M) (hsupp : Function.support v ⊆ K) :
    ‖(∫ x, ⟪g x, m.fill s v x⟫) - (∫ x, ⟪g x, v x⟫)‖ ≤
      L * (10 * m.δ) * (M * factor * s.size + M) * volume.real U := by
  have h1 := m.quadrature m.cell m.measurable m.disjoint m.cell_sub
    (fun i => ((subset_iUnion m.cell i).trans_eq m.cover).trans hKU)
    hu hg hc hv (by rwa [cover])
  have h2 := m.quadrature m.zone (fun _ => measurableSet_closedBall) m.disjoint_zone
    (fun i => closedBall_subset_closedBall (by linarith [m.pos])) hin hu hg
    (m.fill_cont s v) (m.fill_bound s hv) (m.fill_supp s v)
  simp_rw [m.fill_integral] at h2
  rw [mul_add, add_mul]
  rw [norm_sub_rev] at h1
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add h2 h1)

end Mesh

/-!
## Local stencils

As in Paper I §2: a small seed and two transverse fields (the two phases
of the displacement), all compactly supported in a box, solenoidal.
We only need a *single* resultant bump ψ of mass one per orientation, not a
prescribed box profile with arbitrary fine dependence. This allows seeds
polynomial on a core and a short normalization check.
-/

lemma inner_transp (A : Mat 3 3) (x y) : ⟪x, transp A y⟫ = ⟪A x, y⟫ := by
  rw [real_inner_comm, ← dot_eq_inner, dot_transp, dot_comm, dot_eq_inner]

/-- Compact solenoidal profile data in one box, vertical axis `e`. -/
structure Stencil (e : Fin 3) (S : Set R3) where
  compact : IsCompact S
  /-- seed -/
  a : R3 → R3
  /-- displacement fields -/
  X : R3 → R3
  Y : R3 → R3
  a_smooth : ContDiff ℝ ∞ a
  a_div : coordDivergence a = 0
  a_supp : Function.support a ⊆ S
  X_smooth : ContDiff ℝ ∞ X
  X_div : coordDivergence X = 0
  X_supp : Function.support X ⊆ S
  X_h : ∀ x, X x e = 0
  Y_smooth : ContDiff ℝ ∞ Y
  Y_div : coordDivergence Y = 0
  Y_supp : Function.support Y ⊆ S
  Y_h : ∀ x, Y x e = 0

namespace Stencil
variable {e : Fin 3} {S : Set R3} (d : Stencil e S)

/-- Exterior derivative of the seed one-form, in matrix form. -/
def da (x : R3) : R3 →L[ℝ] R3 :=
  fderiv ℝ d.a x - transp (fderiv ℝ d.a x)

/-- Target impulse in the distinguished direction. -/
def ψ (x : R3) := ⟪d.Y x, d.da x (d.X x)⟫

lemma ψ_supp : Function.support d.ψ ⊆ S := by
  intro x hx
  apply d.Y_supp
  intro h
  exact hx (by simp [ψ, h])

lemma da_smooth : ContDiff ℝ ∞ d.da :=
  have h : ContDiff ℝ ∞ (fderiv ℝ d.a) := d.a_smooth.fderiv_right (by simp)
  h.sub ((transpCLM ℝ).contDiff.comp h)

lemma ψ_smooth : ContDiff ℝ ∞ d.ψ := d.Y_smooth.inner ℝ (d.da_smooth.clm_apply d.X_smooth)

/-! ## A stencil giving unit mass -/

private def rot (i j : Fin 3) (f : R3 → ℝ) (x : R3) : R3 :=
  partialDeriv j f x • unitVec i - partialDeriv i f x • unitVec j

variable {f : R3 → ℝ} {i j : Fin 3}

private lemma rot_sm (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rot i j f) :=
  ((contDiff_partialDeriv hf j (by simp)).smul contDiff_const).sub
    ((contDiff_partialDeriv hf i (by simp)).smul contDiff_const)

private lemma rot_h (hi : e ≠ i) (hj : e ≠ j) (x) : rot i j f x e = 0 := by
  simp [rot, hi, hj]

private lemma rot_supp : Function.support (rot i j f) ⊆ tsupport f := by
  refine Function.support_subset_iff'.mpr fun x hx => ?_
  have hi i : partialDeriv i f x = 0 :=
    Function.support_subset_iff'.mp ((subset_tsupport _).trans (tsupport_partialDeriv_subset i)) _ hx
  simp [rot, hi]

private lemma rot_div (hf : ContDiff ℝ ∞ f) : coordDivergence (rot i j f) = 0 := by
  funext x
  have hp (i) : DifferentiableAt ℝ (partialDeriv i f) x :=
    ((contDiff_partialDeriv hf (m := ∞) i (by simp)).differentiable (by simp)) x
  unfold rot
  rw [coordDivergence_op.sub ((hp j).fun_smul (differentiableAt_const _))
      ((hp i).fun_smul (differentiableAt_const _)),
    coordDivergence_smul (hp j) (differentiableAt_const _),
    coordDivergence_smul (hp i) (differentiableAt_const _)]
  simp only [coordDivergence_op.const, mul_zero, advect_unitVec, add_zero]
  have hn : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))
  exact sub_eq_zero.mpr (partialDeriv_comm i j ((hf.of_le hn).contDiffAt))

private def coat : ContDiffBump (0 : R3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private lemma coat_supp :
    Function.support (rot i j (fun x => coat x * f x)) ⊆ closedBall 0 1 := by
  refine rot_supp.trans ?_
  change _ ⊆ closedBall 0 coat.rOut
  rw [← coat.tsupport_eq]
  exact closure_mono fun x hx h => hx (by simp [h])

private lemma coat_near {x} (hx : x ∈ ball (0 : R3) (1 / 2)) :
    rot i j (fun y => coat y * f y) =ᶠ[𝓝 x] rot i j f := by
  have h : (fun y => coat y * f y) =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [coat.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  filter_upwards [eventuallyEq_partialDeriv h i, eventuallyEq_partialDeriv h j] with y hi hj
  rw [rot, rot, hi, hj]

private lemma proj (i : Fin 3) (x : R3) :
    HasFDerivAt (fun y : R3 => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma rot_cubic (h : i ≠ j) :
    rot i j (fun x => (-1 / 6) * (x i) ^ 3) = fun x => ((1 / 2) * (x i) ^ 2) • unitVec j := by
  funext x
  unfold rot
  simp [partialDeriv_eq_of_hasFDerivAt (((proj i x).pow 3).const_mul (-1 / 6)), h]
  rw [← neg_smul]
  congr 1
  ring

private lemma jac_cubic (h : i ≠ j) {x} (hx : x ∈ ball (0 : R3) (1 / 2)) (v) :
    fderiv ℝ (rot i j (fun x => coat x * ((-1 / 6) * (x i) ^ 3))) x v =
      (x i * v i) • unitVec j := by
  rw [(coat_near hx).fderiv_eq, rot_cubic h,
    ((((proj i x).pow 2).const_mul (1 / 2)).smul_const (unitVec j)).fderiv]
  change ((1 / 2 : ℝ) • ((2 • ((x i) ^ (2 - 1))) • (v i))) • unitVec j = _
  congr 1
  ring

private lemma integral_bump (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (i : Fin 3) : (∫ x, x.ofLp i * partialDeriv i f x) = -(∫ x, f x) := by
  have h := integral_partialDeriv_mul (g := fun x => x i) (hf.of_le (by simp)) hs
    (fun _ _ => by fun_prop) i
  simpa [partialDeriv_coord, mul_comm] using h

lemma exists_unit (e : Fin 3) : ∃ d : Stencil e (closedBall 0 1), ∫ x, d.ψ x = 1 := by
  obtain ⟨i, j, hi, hj, hij⟩ : ∃ i j : Fin 3, e ≠ i ∧ e ≠ j ∧ i ≠ j := by
    revert e; decide
  -- Near the inner bump the first phase is a translation and
  -- the seed has curl linear in x_i. The resulting profile
  -- -x_i ∂_i(bump) has the desired integral.
  let b : ContDiffBump (0 : R3) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let f := b.normed volume
  have hf : ContDiff ℝ ∞ f := b.contDiff_normed
  have fs : tsupport f = closedBall 0 (1 / 4) := b.tsupport_normed_eq
  have hs : HasCompactSupport f := by rw [HasCompactSupport, fs]; exact isCompact_closedBall ..
  have ha : ContDiff ℝ ∞ (fun x => coat x * ((-1 / 6) * (x i) ^ 3)) :=
    coat.contDiff.mul (by fun_prop)
  have hx : ContDiff ℝ ∞ (fun x => coat x * (x j)) := coat.contDiff.mul (by fun_prop)
  let d : Stencil e (closedBall 0 1) := {
    compact := isCompact_closedBall ..
    a := rot i j _
    X := rot i j _
    Y := rot i j f
    a_smooth := rot_sm ha
    a_div := rot_div ha
    a_supp := coat_supp
    X_smooth := rot_sm hx
    X_div := rot_div hx
    X_supp := coat_supp
    X_h := rot_h hi hj
    Y_smooth := rot_sm hf
    Y_div := rot_div hf
    Y_supp := rot_supp.trans (by rw [fs]; exact closedBall_subset_closedBall (by norm_num))
    Y_h := rot_h hi hj }
  refine ⟨d, ?_⟩
  have he : d.ψ = fun x => -(x i * partialDeriv i f x) := by
    funext x
    have hy : d.Y x j = -(partialDeriv i f x) := by simp [d, rot, hij.symm]
    by_cases h : x ∈ tsupport f
    · rw [fs] at h
      have hx' : x ∈ ball (0 : R3) (1 / 2) :=
        lt_of_le_of_lt (mem_closedBall.mp h) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      have hc : d.X x = unitVec i := by
        refine (coat_near (i := i) (j := j) (f := fun x => x j) hx').eq_of_nhds.trans ?_
        simp [rot, partialDeriv_coord, hij.symm]
      have hc' v : fderiv ℝ d.a x v = (x i * v i) • unitVec j :=
        jac_cubic hij hx' v
      rw [ψ, da, sub_apply, inner_sub_right, inner_transp, hc', hc', hc]
      simp [← dot_eq_inner, dot_smul_right, hy, hij]
    · have hj : d.Y x = 0 := Function.support_subset_iff'.mp rot_supp _ h
      rw [hj] at hy
      simp [ψ, hj, show partialDeriv i f x = 0 by simpa using hy.symm]
  rw [he, integral_neg, integral_bump hf hs, neg_neg]
  exact b.integral_normed

end Stencil

/-- A unit-ball stencil for each of the three directions. -/
def unitStencil (e : Fin 3) : Stencil e (closedBall 0 1) :=
  (Stencil.exists_unit e).choose

lemma unitStencil_bound : ∃ C : ℝ, ∀ e x, |(unitStencil e).ψ x| ≤ C := by
  choose C hC using fun e => (unitStencil e).ψ_smooth.continuous.bounded_above_of_compact_support
    (.of_support_subset_isCompact (isCompact_closedBall ..) (unitStencil e).ψ_supp)
  obtain ⟨D, hD⟩ := (finite_range C).bddAbove
  exact ⟨D, fun e x => (hC e x).trans (hD (mem_range_self _))⟩

/-! ## Scaling the stencils into the patches -/

def shape : Mesh.Shape where
  ψ e := (unitStencil e).ψ
  cont e := (unitStencil e).ψ_smooth.continuous
  supp e := (unitStencil e).ψ_supp
  mass e := (Stencil.exists_unit e).choose_spec
  size := unitStencil_bound.choose
  nonneg := (abs_nonneg _).trans (unitStencil_bound.choose_spec 0 0)
  bound := unitStencil_bound.choose_spec

namespace Mesh
variable {K : Set R3} (m : Mesh K) (p : m.Index)

lemma smooth_coord : ContDiff ℝ ∞ (m.coord p) := by
  unfold coord
  fun_prop

private lemma deriv_scale (u : R3 → R3) (x : R3) :
    fderiv ℝ (fun y => u (m.coord p y)) x = m.δ⁻¹ • fderiv ℝ u (m.coord p x) := by
  unfold coord
  simp only [sub_eq_add_neg]
  rw [fderiv_comp_add_right (f := fun y => u (m.δ⁻¹ • y)), fderiv_comp_smul]

lemma div_scale {u : R3 → R3} (hu : coordDivergence u = 0) :
    coordDivergence (fun x => u (m.coord p x)) = 0 := by
  funext x
  unfold coord
  simp only [sub_eq_add_neg]
  rw [coordDivergence_op.comp_add_right (fun y => u (m.δ⁻¹ • y)), coordDivergence_op.comp_smul, hu]
  simp

lemma supp_scale {u : R3 → R3} (hu : Function.support u ⊆ closedBall 0 1) :
    Function.support (fun x => u (m.coord p x)) ⊆ m.patch p :=
  fun x h => (m.coord_norm p x).mp (by simpa using hu (a := m.coord p x) h)

/-- Install a stencil in the patch. Scaling the seed by δ keeps its
derivative unchanged in size. -/
def stencil : Stencil p.2 (m.patch p) where
  compact := isCompact_closedBall ..
  a x := m.δ • (unitStencil p.2).a (m.coord p x)
  X x := (unitStencil p.2).X (m.coord p x)
  Y x := (unitStencil p.2).Y (m.coord p x)
  a_smooth := contDiff_const.fun_smul ((unitStencil p.2).a_smooth.comp (m.smooth_coord p))
  a_div := by
    change coordDivergence (m.δ • fun x => (unitStencil p.2).a (m.coord p x)) = _
    rw [coordDivergence_op.const_smul_pi, m.div_scale p (unitStencil p.2).a_div, smul_zero]
  a_supp := by
    intro x hx
    apply m.supp_scale p (unitStencil p.2).a_supp
    intro h
    exact hx ((congrArg (m.δ • ·) h).trans (smul_zero _))
  X_smooth := (unitStencil p.2).X_smooth.comp (m.smooth_coord p)
  X_div := m.div_scale p (unitStencil p.2).X_div
  X_supp := m.supp_scale p (unitStencil p.2).X_supp
  X_h _ := (unitStencil p.2).X_h _
  Y_smooth := (unitStencil p.2).Y_smooth.comp (m.smooth_coord p)
  Y_div := m.div_scale p (unitStencil p.2).Y_div
  Y_supp := m.supp_scale p (unitStencil p.2).Y_supp
  Y_h _ := (unitStencil p.2).Y_h _

lemma stencil_ψ (x) : (m.stencil p).ψ x = shape.ψ p.2 (m.coord p x) := by
  have h : fderiv ℝ (m.stencil p).a x = fderiv ℝ (unitStencil p.2).a (m.coord p x) := by
    change fderiv ℝ (m.δ • fun x => (unitStencil p.2).a (m.coord p x)) x = _
    rw [fderiv_const_smul_field, Pi.smul_apply, deriv_scale, smul_inv_smul₀ m.pos.ne']
  rw [Stencil.ψ, Stencil.da, h]
  rfl

end Mesh

/-! ## Displacement generators -/

abbrev Phase := ℝ × ℝ

/-- Fast phase along axis e. -/
def mode (e : Fin 3) (k : ℝ) (x : R3) : Phase :=
  (Real.cos (k * x e), Real.sin (k * x e))

def tangent (z : Phase) := (-z.2, z.1)

@[fun_prop] lemma tangent_sm : ContDiff ℝ ∞ tangent := by unfold tangent; fun_prop

@[fun_prop] lemma mode_sm (e k) : ContDiff ℝ ∞ (mode e k) := by unfold mode; fun_prop

lemma mode_mem (e k x) : mode e k x ∈ closedBall (0 : Phase) 1 := by
  rw [mem_closedBall, dist_zero_right]
  exact max_le (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)

lemma mode_sq (e k x) : (mode e k x).1 ^ 2 + (mode e k x).2 ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

lemma mode_deriv (e k x v) :
    fderiv ℝ (mode e k) x v = (k * v e) • tangent (mode e k x) := by
  have h := (Stencil.proj e x).const_mul k
  unfold mode
  rw [(h.cos.prodMk h.sin).fderiv]
  exact Prod.ext (mul_comm ..) (mul_comm ..)

namespace Stencil
variable {e : Fin 3} {S : Set R3} (d : Stencil e S)

def frozen (z : Phase) (x : R3) := z.1 • d.X x + z.2 • d.Y x

/-- Phase advances with height; still a solenoidal field, as both
components are horizontal. -/
def wave (k : ℝ) (x : R3) := d.frozen (mode e k x) x

lemma frozen_smooth : ContDiff ℝ ∞ (Function.uncurry d.frozen) := by
  have := d.X_smooth
  have := d.Y_smooth
  unfold Function.uncurry frozen
  fun_prop

lemma frozen_h (z x) : d.frozen z x e = 0 := by simp [frozen, d.X_h, d.Y_h]

lemma frozen_supp (z) : Function.support (d.frozen z) ⊆ S := by
  refine Function.support_subset_iff'.mpr fun x hx => ?_
  simp [frozen, Function.support_subset_iff'.mp d.X_supp _ hx,
    Function.support_subset_iff'.mp d.Y_supp _ hx]

lemma wave_supp (k) : Function.support (d.wave k) ⊆ S :=
  fun x hx => d.frozen_supp (mode e k x) hx

lemma wave_smooth (k) : ContDiff ℝ ∞ (d.wave k) :=
  d.frozen_smooth.comp ((mode_sm ..).prodMk contDiff_id)

private lemma div_mul {X : R3 → R3} (hX : ContDiff ℝ ∞ X) (hd : coordDivergence X = 0)
    (he : ∀ x, X x e = 0) (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    let Y := fun x => f (x e) • X x
    ∀ x, DifferentiableAt ℝ Y x ∧ coordDivergence Y x = 0 := by
  intro Y x
  have hc := (hf (x e)).hasFDerivAt.comp x (proj e x)
  simp only [Function.comp_def] at hc
  have hx := hX.differentiable (by simp) x
  refine ⟨hc.differentiableAt.smul hx, ?_⟩
  rw [coordDivergence_smul hc.differentiableAt hx, hd, advect_eq_fderiv, hc.fderiv]
  simp [he]

lemma wave_div (k) : coordDivergence (d.wave k) = 0 := by
  funext x
  obtain ⟨dx, hx⟩ := div_mul d.X_smooth d.X_div d.X_h
    (fun z => Real.cos (k * z)) (by fun_prop) x
  obtain ⟨dy, hy⟩ := div_mul d.Y_smooth d.Y_div d.Y_h
    (fun z => Real.sin (k * z)) (by fun_prop) x
  exact (coordDivergence_op.add dx dy).trans (by rw [hx, hy, zero_add]; rfl)

lemma frozen_deriv_phase (x z w) :
    fderiv ℝ (fun z => d.frozen z x) z w = d.frozen w x := by
  let A : Phase →L[ℝ] R3 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (d.X x) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (d.Y x)
  change fderiv ℝ A z w = A w
  rw [A.hasFDerivAt.fderiv]

lemma da_skew (x u v) : ⟪u, d.da x v⟫ = -⟪v, d.da x u⟫ := by
  rw [da, sub_apply, sub_apply, inner_sub_right, inner_sub_right, inner_transp, inner_transp,
    neg_sub, real_inner_comm (fderiv ℝ d.a x v), real_inner_comm (fderiv ℝ d.a x u)]

lemma da_self (x u) : ⟪u, d.da x u⟫ = 0 := by
  exact eq_zero_of_neg_eq (d.da_skew x u u).symm

/-- The exterior derivative on phase vector and phase tangent
has no remaining phase dependence: use the circular input coefficients.
We don't need the particle displacement itself to be circular. -/
lemma circular_area (x k) :
    ⟪d.frozen (tangent (mode e k x)) x, d.da x (d.wave k x)⟫ = d.ψ x := by
  simp only [ψ, wave, frozen, tangent, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, d.da_self]
  rw [d.da_skew _ (d.X x) (d.Y x)]
  linear_combination ⟪d.Y x, d.da x (d.X x)⟫ * mode_sq e k x

end Stencil
end VorticityPreparation.ClosedMotion

end

end

end OAI.MathematicalPhysics.NavierStokes
