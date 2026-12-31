module

public import OAI.NumberTheory.Langlands.ED.Width.WidthPolar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

/-! # Extending widths to the reals -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

noncomputable section

variable {d : Type}

lemma GaussRat.denseRange_toComplex : DenseRange GaussRat.toComplex := by
  have hr : DenseRange (fun x : ℚ => (x : ℝ)) := Rat.denseRange_cast
  let e := Complex.equivRealProdCLM.symm
  have h := e.surjective.denseRange.comp (hr.prodMap hr) e.continuous
  apply h.mono
  rintro _ ⟨⟨a, b⟩, rfl⟩
  refine ⟨⟨a, b⟩, ?_⟩
  apply Complex.ext
  · rw [GaussRat.re_toComplex]; rfl
  · rw [GaussRat.im_toComplex]; rfl

lemma GaussRat.denseRange_row :
    DenseRange (fun x : d → GaussRat => GaussRat.toComplex ∘ x) :=
  DenseRange.piMap (fun _ => GaussRat.denseRange_toComplex)

namespace Width

@[fun_prop]
lemma continuous_sq : Continuous (sq (d := d) (K := ℂ)) := by
  unfold sq
  fun_prop


instance : ContinuousSMul ℝ (Width d ℂ) where
  continuous_smul := Continuous.subtype_mk
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)) _

lemma denseRange_complex [Finite d] : DenseRange (complex (d := d)) := by
  let S := complexLinear (d := d) |>.range |>.toAddSubgroup
  intro X
  change X ∈ S.topologicalClosure
  induction X using sq_induction with
  | square x =>
    exact GaussRat.denseRange_row.induction_on x
      (S.isClosed_topologicalClosure.preimage continuous_sq) fun y =>
        S.le_topologicalClosure ⟨sq y, complex_sq y⟩
  | add => exact add_mem ‹_› ‹_›
  | neg => exact neg_mem ‹_›

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- To extend additive maps, first extend additive row maps. -/
private def extendRow [Fintype d] [DecidableEq d] (f : (d → GaussRat) →+ M) :
    (d → ℂ) →ₗ[ℝ] M where
  toFun x := ∑ i, ((x i).re • f (Pi.single i 1) + (x i).im • f (Pi.single i GaussRat.I))
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]; abel
  map_smul' r x := by simp [Finset.smul_sum, smul_add, mul_smul]



private lemma extendRow_apply [Fintype d] [DecidableEq d] (f : (d → GaussRat) →+ M)
    (x : d → GaussRat) : extendRow f (GaussRat.toComplex ∘ x) = f x := by
  let := Module.compHom M (algebraMap ℚ ℝ)
  simp only [extendRow, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    GaussRat.re_toComplex, GaussRat.im_toComplex,
    Rat.cast_smul_eq_qsmul, ← map_rat_smul f, ← map_add, ← map_sum]
  congr 1
  funext j
  simp [Finset.sum_add_distrib, Pi.single_apply]
  ext <;> simp

private def crossAdd (x : d → GaussRat) : (d → GaussRat) →+ Width d where
  toFun := cross x
  map_add' := cross_add_right _
  map_zero' := by simp [cross]

variable [Finite d]

theorem exists_extend (f : Width d →+ M) : ∃ g : Width d ℂ →ₗ[ℝ] M,
    ∀ W : Width d, g W.complex = f W := by
  classical
  let := Fintype.ofFinite d
  let p (i : d) := extendRow (f.comp (crossAdd (Pi.single i 1)))
  refine ⟨⟨⟨fun X => ∑ i, p i ((2 : ℚ)⁻¹ • X.val i), ?_⟩, ?_⟩, ?_⟩
  · intro X Y
    change ∑ i, p i ((2 : ℚ)⁻¹ • (X.val i + Y.val i)) = _
    simp only [smul_add, map_add, Finset.sum_add_distrib]
  · intro r X
    change ∑ i, p i ((2 : ℚ)⁻¹ • (r • X.val i)) = r • (∑ i, p i ((2 : ℚ)⁻¹ • X.val i))
    simp only [smul_comm (2 : ℚ)⁻¹ r, map_smul, Finset.smul_sum]
  · intro W
    change ∑ i, p i ((2 : ℚ)⁻¹ • W.complex.val i) = _
    rw [show f W = _ from congrArg f (sum_cross_half_row W).symm, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (2 : ℚ)⁻¹ • W.complex.val i =
        GaussRat.toComplex ∘ ((2 : ℚ)⁻¹ • W.val i) := by
      ext j : 1
      simp [Rat.smul_def, map_ofNat]
    rw [e]
    exact extendRow_apply _ _

/-- Extend additive maps to real-linear maps on Hermitian matrices. -/
def extend (f : Width d →+ M) : Width d ℂ →ₗ[ℝ] M := (exists_extend f).choose

@[simp]
lemma extend_complex (f : Width d →+ M) (W : Width d) :
    extend f W.complex = f W := (exists_extend f).choose_spec W

lemma complex_ext {f g : Width d ℂ →ₗ[ℝ] M}
    (h : ∀ W : Width d, f W.complex = g W.complex) : f = g := by
  ext X
  change X ∈ f.eqLocus g
  exact denseRange_complex.induction_on X ((f.eqLocus g).closed_of_finiteDimensional) h

end Width

end

end OAI.NumberTheory.Langlands.ED
