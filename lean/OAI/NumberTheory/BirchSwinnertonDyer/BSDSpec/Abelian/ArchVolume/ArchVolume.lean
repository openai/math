module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Velocity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Volume.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PeriodImpl

/-!
# Archimedean period factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD BSD.Common Module Volume
open LinearMap (BilinForm)

namespace ArchVolume

variable {K : Type} [Field K] {d : ℕ}

section
variable (A : AV K) (b : A.spec.LieBasis d) (F : Type) [RCLike F] [Algebra K F]

def chart : A.LieOver F ≃ₗ[ℝ] (Fin d → F) :=
  (Lie.chart A.toGS b).restrictScalars ℝ


lemma velocity (c : ℝ → (A.spec.over F).rational) (x : A.LieOver F) :
    Velocity F (A.spec.over F) c
      (A.spec.lincomb b.b (algebraMap K F) (chart A b F x)) ↔
      (A.toGS.bc (algebraMap K F)).HasVelocity c x := by
  rw [Lie.lincomb_eq]
  change Velocity F (A.spec.over F) _ (((chart A b F).symm _) : A.LieOver F).val ↔ _
  rw [LinearEquiv.symm_apply_apply]
  exact velocity_iff (A.toGS.bc (algebraMap K F)) c x

open scoped Analytic in
lemma ex : Nonempty (InfData F b) := by
  let G := A.toGS.bc (algebraMap K F)
  let z := Module.finBasis ℤ G.lattice
  let p := z.ofZLatticeBasis ℝ G.lattice
  have span : Submodule.span ℤ (Set.range p) = G.lattice := by
    exact z.ofZLatticeBasis_span ℝ _
  let u := chart A b F
  refine ⟨⟨G.exp.comp u.symm.toLinearMap.toAddMonoidHom, ?_, _, p.map u, ?_⟩⟩
  · intro v
    obtain ⟨x, rfl⟩ := u.surjective v
    refine (velocity A b F _ x).mpr ?_
    change G.HasVelocity (fun t => G.exp (u.symm (t • u x))) x
    simp_rw [map_smul, LinearEquiv.symm_apply_apply]
    exact G.isExp_exp x
  · intro v
    rw [BSD.Common.Neron.span_basis_map, span]
    rw [Submodule.mem_map_equiv]
    rfl

def form : BilinForm ℝ (A.LieOver F) :=
  (traceDot ℝ F d).comp (chart A b F).toLinearMap (chart A b F).toLinearMap

variable (D : InfData F b)

lemma exp_eq (x : A.LieOver F) :
    D.exp (chart A b F x) = A.toGS.expOver F x := by
  let G := A.toGS.bc (algebraMap K F)
  have h : G.IsExp (D.exp.comp (chart A b F).toLinearMap.toAddMonoidHom) := by
    intro y
    change G.HasVelocity (fun t => D.exp (chart A b F (t • y))) y
    simp_rw [map_smul]
    exact (velocity A b F _ y).mp (D.velocity _)
  exact DFunLike.congr_fun h.eq_exp x

def basis : Basis (Fin D.n) ℝ (A.LieOver F) :=
  D.P.map (chart A b F).symm

lemma span_basis :
    Submodule.span ℤ (Set.range (basis A b F D)) =
      (A.toGS.bc (algebraMap K F)).lattice := by
  ext x
  rw [basis, BSD.Common.Neron.span_basis_map, Submodule.mem_map_equiv, ← D.lattice,
    GS.mem_lattice]
  change D.exp (chart A b F x) = _ ↔ _
  rw [exp_eq]
  rfl

lemma range :
    D.exp.range.index = (A.toGS.expOver F).range.index := by
  have h : D.exp.range = (A.toGS.expOver F).range := by
    ext y
    change (∃ z, D.exp z = y) ↔ ∃ x, A.toGS.expOver F x = y
    rw [(chart A b F).surjective.exists]
    simp_rw [exp_eq]
  exact congrArg AddSubgroup.index h

lemma factor :
    archFactor F D = vol (form A b F) (basis A b F D) * (A.toGS.expOver F).range.index := by
  unfold archFactor vol
  dsimp only
  rw [range A]
  congr 4
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, form, LinearMap.BilinForm.comp_apply]
  simp only [basis, Basis.map_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    traceDot_apply, Matrix.of_apply]

end

variable [NumberField K] [Places K] (A : AV K) (b : A.spec.LieBasis d)


def globalForm [Fintype (IPlace K)] : BilinForm ℝ A.archLie :=
  piForm (fun v : IPlace K => letI := v.rclike; form A b v.Completion)

def coords : A.Lie ≃ₗ[ℚ] (Fin d → K) :=
  (Lie.basis A.toGS b).equivFun.restrictScalars ℚ

def reference : Basis (Index K d) ℚ A.Lie :=
  (refBasis K d).map (coords A b).symm

section
variable [Fintype (IPlace K)]

lemma global_form (x y : A.Lie) :
    globalForm A b (A.archDiagonal x) (A.archDiagonal y) =
      (traceDot ℚ K d (coords A b x) (coords A b y) : ℝ) := by
  rw [traceDot_apply, ← trace_arch, globalForm, piForm_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  let := v.rclike
  change traceDot ℝ _ d (Lie.chart A.toGS b (A.lieExtend v.Completion x))
    (Lie.chart A.toGS b (A.lieExtend v.Completion y)) = _
  rw [traceDot_apply, map_sum (algebraMap K _)]
  simp_rw [Lie.chart_lieExtend, map_mul]
  rfl

lemma reference_vol :
    vol (globalForm A b) (A.isBaseChange_archDiagonal.basis (reference A b)) =
      Real.sqrt |(NumberField.discr K : ℝ)| ^ d := by
  apply vol_ref K d
  intro i j
  rw [IsBaseChange.basis_apply, IsBaseChange.basis_apply, global_form]
  simp [reference]

end

abbrev Family :=
  ∀ v : IPlace K, letI := v.rclike; InfData v.Completion b

variable (D : Family A b)

def term (v : IPlace K) : ℝ :=
  letI := v.rclike
  archFactor v.Completion (D v)

section
variable [Fintype (IPlace K)]

lemma periods :
    ∃ p : Basis (Index K d) ℝ A.archLie,
      Submodule.span ℤ (Set.range p) = A.archLattice ∧
      (∏ v : IPlace K, term A b D v) = vol (globalForm A b) p * A.archComponents := by
  classical
  let z := fun v : IPlace K => letI := v.rclike; basis A b v.Completion (D v)
  let P := Pi.basis z
  let e := P.indexEquiv (A.isBaseChange_archDiagonal.basis (reference A b))
  refine ⟨P.reindex e, ?_, ?_⟩
  · rw [Basis.coe_reindex, EquivLike.range_comp, A.toGS.archLattice_eq]
    ext x
    rw [mem_pi, Submodule.mem_pi]
    simp only [Set.mem_univ, true_implies]
    apply forall_congr'
    intro v
    let := v.rclike
    rw [show Submodule.span ℤ (Set.range (z v)) = A.toGS.latticeAt v from
      span_basis A b _ _]
  · rw [vol_reindex, globalForm, vol_pi, A.toGS.archComponents_eq, Nat.cast_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    let := v.rclike
    exact factor A b _ (D v)

end

open scoped Analytic in
lemma product (y : Basis (Index K d) ℚ A.Lie) (hy : A.IsNeronBasis y) :
    (∏ᶠ v, term A b D v) =
      (Real.sqrt |(NumberField.discr K : ℝ)| ^ d) *
      |((reference A b).det y : ℝ)| * A.period := by
  let := Fintype.ofFinite (IPlace K)
  obtain ⟨p, hp, eq⟩ := periods A b D
  let l := A.isBaseChange_archDiagonal.basis y
  have hl : Submodule.span ℤ (Set.range l) = A.neronLattice := by
    rw [AV.neronLattice, ← hy, Submodule.map_span, ← Set.range_comp]
    congr 2
    ext1 i
    exact IsBaseChange.basis_apply _ _ _
  rw [finprod_eq_prod_of_fintype, eq, vol_eq _ l p, AV.period,
    BSD.Common.Neron.volumeRatio_spec _ _ p l hp hl]
  rw [vol_eq _ (A.isBaseChange_archDiagonal.basis (reference A b)) l, reference_vol,
    bc_det]
  ring

include b in
lemma basis_exists : ∃ y : Basis (Index K d) ℚ A.Lie, A.IsNeronBasis y := by
  obtain ⟨z, hz⟩ := A.exists_neronBasis
  refine ⟨z.reindex (z.indexEquiv (reference A b)), ?_⟩
  rw [AV.IsNeronBasis, Basis.coe_reindex, EquivLike.range_comp]
  exact hz

end ArchVolume

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
