module

public import OAI.NumberTheory.Langlands.ParabolicTop
public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import OAI.NumberTheory.Langlands.Blocks.Unipotent
import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import OAI.LieTheory.Langlands.OpenUnits
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Open LU cell

Multiplication from the product of a lower parabolic and the opposite
unipotent radical is an open embedding with conull image over a local field.

We prove this using the elementary pencil property: adding scalar matrices
to any matrix gives LU products except at finitely many scalars. Indeed the
right-above-diagonal elimination system is invertible away from the spectrum
of a finite-dimensional operator.
-/

noncomputable section

open Set Filter Topology MeasureTheory

namespace OAI.NumberTheory.Langlands.Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
  {K : Type}

local notation "Mat" => Matrix (Fin n) (Fin n) K

section Algebra

variable [CommRing K]

/-- Multiplication for the LU cell. -/
@[expose] public def lu (x : s.lower K × s.unipotent K) : MGL n K :=
  x.1.val * x.2.val

public lemma eq_one_of_lower_unipotent {g : MGL n K}
    (hp : g ∈ s.lower K) (hu : g ∈ s.unipotent K) : g = 1 := by
  rw [s.mem_lower_iff_transpose, s.mem_parabolic] at hp
  apply Units.ext
  ext i j
  rcases le_or_gt (s.idx j) (s.idx i) with h | h
  · exact s.mem_unipotent.mp hu h
  · exact (hp h).trans (Matrix.one_apply_ne (ne_of_apply_ne _ h.ne)).symm

public lemma lu_injective : Function.Injective (s.lu (K := K)) := by
  rintro ⟨p, u⟩ ⟨q, v⟩ h
  change p.val * u.val = q.val * v.val at h
  have e : q.val⁻¹ * p.val = v.val / u.val := by
    rwa [eq_div_iff_mul_eq', mul_assoc, inv_mul_eq_iff_eq_mul]
  have ep : q.val⁻¹ * p.val = 1 :=
    s.eq_one_of_lower_unipotent
      ((s.lower K).mul_mem ((s.lower K).inv_mem q.property) p.property)
      (e.symm ▸ (s.unipotent K).div_mem v.property u.property)
  obtain rfl : q = p := Subtype.ext (inv_mul_eq_one.mp ep)
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))

private def project : Mat →ₗ[K] (s.Upper → K) where
  toFun g i := g i.1.1 i.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def liftUpper : (s.Upper → K) →ₗ[K] Mat where
  toFun x := Matrix.of fun i j => if h : s.idx i < s.idx j then x ⟨(i,j),h⟩ else 0
  map_add' _ _ := by ext i j; by_cases h : s.idx i < s.idx j <;> simp [h]
  map_smul' _ _ := by ext i j; by_cases h : s.idx i < s.idx j <;> simp [h]

private lemma project_lift (x : s.Upper → K) : s.project (s.liftUpper x) = x :=
  funext fun i => dite_eq_left i.property

private lemma unipotentMatrix_eq (x : s.Upper → K) :
    s.unipotentMatrix x = 1 + s.liftUpper x := by
  ext i j
  simp only [liftUpper, unipotentMatrix_apply, Matrix.add_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.of_apply]
  split
  · rename_i h
    rw [Matrix.one_apply_ne (ne_of_apply_ne _ h.ne), zero_add]
  · rw [add_zero]

end Algebra

/-- Every additive line parallel to the identity meets the complement
of the LU cell in a finite set. -/
public lemma cofinite_lu [Field K] (X : Mat) :
    ∀ᶠ c : K in cofinite, algebraMap K Mat c - X ∈
      range (fun z : s.lower K × s.unipotent K => (s.lu z).val) := by
  let T : Module.End K (s.Upper → K) :=
    s.project ∘ₗ LinearMap.mulLeft K X ∘ₗ s.liftUpper
  have hX : (spectrum K X)ᶜ ∈ cofinite := by
    rw [mem_cofinite, compl_compl]; exact X.finite_spectrum
  have hT : (spectrum K T)ᶜ ∈ cofinite := by
    rw [mem_cofinite, compl_compl]; exact T.finite_spectrum
  filter_upwards [hX, hT] with c hc hc'
  let g : MGL n K := (spectrum.notMem_iff.mp hc).unit
  obtain ⟨x, hx⟩ := ((Module.End.isUnit_iff _).mp (spectrum.notMem_iff.mp hc')).2
    (-s.project g.val)
  have e : s.project (g.val * s.liftUpper x) = -s.project g.val := by
    change s.project ((algebraMap K Mat c - X) * _) = _
    rw [sub_mul, map_sub, ← Algebra.smul_def, map_smul, project_lift]
    exact hx
  let u := s.unipotentEquiv.symm x
  have he : s.project (g * u.val).val = 0 := by
    rw [Units.val_mul, show u.val.val = _ from s.unipotentMatrix_eq x, mul_add,
      mul_one, map_add, e, add_neg_cancel]
  have hp : g * u.val ∈ s.lower K := by
    rw [s.mem_lower_iff_transpose, s.mem_parabolic]
    exact fun i j h => congrFun he ⟨(j,i), h⟩
  exact ⟨(⟨_, hp⟩, u⁻¹), congrArg Units.val (mul_inv_cancel_right g u.val)⟩

variable [NontriviallyNormedField K] [LocalFld K]

omit [LocalFld K] in
private lemma continuous_lu : Continuous (s.lu (K := K)) :=
  (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)

private lemma exists_open_at :
    ∃ z : s.lower K × s.unipotent K, ∀ V ∈ 𝓝 z, s.lu '' V ∈ 𝓝 (s.lu z) := by
  have : SigmaCompactSpace (s.lower K) := s.isClosed_lower.sigmaCompactSpace
  have : SigmaCompactSpace (s.unipotent K) := s.isClosed_unipotent.sigmaCompactSpace
  let C := compactCovering (s.lower K × s.unipotent K)
  let c := Infinite.natEmbedding K
  let r i (X : Mat) := algebraMap K Mat (c i) - X
  have cr i : Continuous (r i) := continuous_const.sub continuous_id
  let F := Units.val ∘ (s.lu (K := K))
  have cf : Continuous F := Units.continuous_val.comp s.continuous_lu
  -- Countably many reflections of compact patches cover all matrices
  let S (ij : ℕ × ℕ) := r ij.1 ⁻¹' (F '' C ij.2)
  have hS ij : IsClosed (S ij) :=
    ((isCompact_compactCovering _ _).image cf).isClosed.preimage (cr _)
  have cover : ⋃ ij, S ij = univ := by
    refine eq_univ_iff_forall.mpr fun X => ?_
    obtain ⟨i, z, hz⟩ := (c.injective.tendsto_cofinite.eventually (s.cofinite_lu X)).exists
    obtain ⟨j, hj⟩ : ∃ j, z ∈ C j :=
      mem_iUnion.mp (by rw [show ⋃ j, C j = univ from iUnion_compactCovering _]; trivial)
    exact mem_iUnion.mpr ⟨(i,j), z, hj, hz⟩
  obtain ⟨⟨i,j⟩, X, hX⟩ := nonempty_interior_of_iUnion_of_closed hS cover
  obtain ⟨z, -, hz⟩ : r i X ∈ F '' C j := show X ∈ S (i,j) from interior_subset hX
  have invol Y : r i (r i Y) = Y := sub_sub_cancel _ _
  have hn : s.lu '' C j ∈ 𝓝 (s.lu z) := by
    have t : Tendsto (fun g : MGL n K => r i g.val) (𝓝 (s.lu z)) (𝓝 X) := by
      rw [← show r i (s.lu z).val = X by change r i (F z) = X; rw [hz, invol]]
      exact ((cr i).comp Units.continuous_val).tendsto _
    filter_upwards [t.eventually_mem (mem_interior_iff_mem_nhds.mp hX)] with g hg
    change r i (r i g.val) ∈ F '' C j at hg
    rw [invol] at hg
    obtain ⟨w, hw, e⟩ := hg
    exact ⟨w, hw, Units.ext e⟩
  refine ⟨z, fun V hV => ?_⟩
  have cl : IsClosed (s.lu '' (C j \ interior V)) :=
    (((isCompact_compactCovering _ _).diff isOpen_interior).image s.continuous_lu).isClosed
  have nz : s.lu z ∉ s.lu '' (C j \ interior V) := by
    rintro ⟨w, hw, e⟩
    obtain rfl := s.lu_injective e
    exact hw.2 (mem_interior_iff_mem_nhds.mpr hV)
  filter_upwards [hn, cl.isOpen_compl.mem_nhds nz] with g hg ng
  obtain ⟨w, hw, rfl⟩ := hg
  exact ⟨w, interior_subset (by_contra fun h => ng ⟨w, ⟨hw, h⟩, rfl⟩), rfl⟩

/-- The LU cell is open and its parameters depend continuously on the matrix. -/
public theorem lu_isOpenEmbedding : IsOpenEmbedding (s.lu (K := K)) := by
  suffices h : IsOpenMap (s.lu (K := K)) from
    .of_continuous_injective_isOpenMap s.continuous_lu s.lu_injective h
  obtain ⟨z, hz⟩ := s.exists_open_at (K := K)
  refine isOpenMap_iff_nhds_le.mpr fun x W hW => ?_
  let p := x.1 / z.1
  let u := z.2⁻¹ * x.2
  let t (w : s.lower K × s.unipotent K) := (p * w.1, w.2 * u)
  have et : t z = x := Prod.ext (div_mul_cancel _ _) (mul_inv_cancel_left ..)
  have tt : Tendsto t (𝓝 z) (𝓝 x) :=
    et ▸ (show Continuous t by unfold t; fun_prop).tendsto z
  let r : MGL n K ≃ₜ MGL n K :=
    (Homeomorph.mulLeft p.val).trans (Homeomorph.mulRight u.val)
  have eq w : r (s.lu w) = s.lu (t w) := by
    change p.val * (w.1.val * w.2.val) * u.val = (p.val * _) * (_ * u.val)
    simp only [mul_assoc]
  rw [← et, ← eq, ← r.map_nhds_eq]
  change s.lu ⁻¹' W ∈ 𝓝 x at hW
  exact mem_map.mpr (mem_of_superset (hz _ (tt hW)) (by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_preimage, eq]
    exact hw))

/-- The LU cell has full Haar measure. -/
public theorem ae_mem_range_lu [MeasurableSpace (MGL n K)] [BorelSpace (MGL n K)]
    (μ : Measure (MGL n K)) [μ.IsHaarMeasure] :
    ∀ᵐ g ∂μ, g ∈ range s.lu := by
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  let S := range (Units.val ∘ (s.lu (K := K)))
  have hS : IsOpen S :=
    (IsOpenUnits.isOpenEmbedding_unitsVal.comp s.lu_isOpenEmbedding).isOpen_range
  have le : ae (Measure.addHaar : Measure K) ≤ cofinite :=
    fun _ h => mem_ae_iff.mpr ((mem_cofinite.mp h).measure_zero _)
  -- For each g, a random matrix times g is almost surely in the cell
  have ae_g (g : MGL n K) : ∀ᵐ X : Mat ∂Measure.addHaar, X * g.val ∈ S := by
    let A (c : K) := algebraMap K Mat c * (g⁻¹).val
    have h : ∀ᵐ c ∂Measure.addHaar, ∀ᵐ X ∂Measure.addHaar, (A c + X) * g.val ∈ S := by
      have co : Continuous (fun z : K × Mat => (A z.1 + z.2) * g.val) := by
        unfold A
        fun_prop
      refine (Measure.ae_ae_comm (p := fun c X => (A c + X) * g.val ∈ S)
        (hS.preimage co).measurableSet).mpr
        (ae_of_all _ fun X => le ?_)
      filter_upwards [s.cofinite_lu (-(X * g.val))] with c hc
      dsimp only [A]
      rw [add_mul, mul_assoc, Units.inv_mul, mul_one, ← sub_neg_eq_add]
      exact hc
    obtain ⟨c, hc⟩ := h.exists
    simpa only [add_neg_cancel_left] using
      (measurePreserving_add_left Measure.addHaar (-A c)).quasiMeasurePreserving.ae hc
  have h : ∀ᵐ X : Mat ∂Measure.addHaar, ∀ᵐ g ∂μ, X * g.val ∈ S := by
    have co : Continuous (fun z : Mat × MGL n K => z.1 * z.2.val) :=
      continuous_fst.mul (Units.continuous_val.comp continuous_snd)
    exact (Measure.ae_ae_comm (p := fun X (g : MGL n K) => X * g.val ∈ S)
      (hS.preimage co).measurableSet).mpr (ae_of_all _ ae_g)
  have he : ∀ᵐ X : Mat ∂Measure.addHaar, X ∈ S := by simpa using ae_g 1
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (he.and h).exists
  let k := s.lu z
  change ∀ᵐ g ∂μ, (k * g).val ∈ S at hz
  filter_upwards [(measurePreserving_mul_left μ k⁻¹).quasiMeasurePreserving.ae hz] with g hg
  rw [mul_inv_cancel_left] at hg
  obtain ⟨w, hw⟩ := hg
  exact ⟨w, Units.ext hw⟩

end OAI.NumberTheory.Langlands.Blocks
