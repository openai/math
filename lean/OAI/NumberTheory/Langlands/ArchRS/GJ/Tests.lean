module

public import OAI.NumberTheory.Langlands.ArchRS.GJ.Basic
public import OAI.NumberTheory.Langlands.Arch.DetGauss
public import OAI.NumberTheory.Langlands.MaxKBlocks
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.LieTheory.Langlands.OpenUnits
import OAI.Analysis.Langlands.GaussOrbit
import OAI.NumberTheory.Langlands.Arch.Quad
import OAI.LinearAlgebra.Langlands.Interpolation
import OAI.Analysis.Langlands.AutoContinuity
import OAI.Analysis.Langlands.SchwartzComplete
import OAI.Analysis.Langlands.QuadraticGaussians

/-!
# Test properties used for Godement–Jacquet

K-finiteness under left and right translations. Also nonvanishing
by density.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS.GJ

open Analysis.Langlands LinearAlgebra.Langlands

open Arch MGL Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Right multiplication. -/
def rightMap (g : MGL n K) : Mat n K ≃L[ℝ] Mat n K where
  toFun x := x * g.val
  invFun x := x * (g⁻¹).val
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_add' _ _ := add_mul ..
  map_smul' _ _ := smul_mul_assoc ..
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.mul continuous_const

/-- Right translation of tests. -/
def right (g : MGL n K) : Test n K →L[ℂ] Test n K :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rightMap g)

lemma right_apply (g : MGL n K) (P : Test n K) (x) :
    right g P x = P (x * g.val) := rfl

lemma matQuad_left {g : MGL n K} (hg : g ∈ maxK n K) (x : Mat n K) :
    matQuad (g.val * x) = matQuad x := by
  rw [← matQuad_transpose, Matrix.transpose_mul, ← val_transpose,
    matQuad_mul (transpose_mem_maxK hg), matQuad_transpose]

variable {P : Test n K}

lemma left_mem {g : MGL n K} (hg : g ∈ maxK n K)
    (hP : P ∈ matGauss n n K) : left g P ∈ matGauss n n K := by
  obtain ⟨p, hp, h⟩ := hP
  refine ⟨_, hp.comp (leftMap g⁻¹).toLinearMap, fun x => ?_⟩
  rw [left_apply, h, matQuad_left ((maxK n K).inv_mem hg)]
  rfl

lemma right_mem {g : MGL n K} (hg : g ∈ maxK n K)
    (hP : P ∈ matGauss n n K) : right g P ∈ matGauss n n K := by
  obtain ⟨p, hp, h⟩ := hP
  refine ⟨_, hp.comp (rightMap g).toLinearMap, fun x => ?_⟩
  rw [right_apply, h, matQuad_mul hg]
  rfl

lemma left_mem_detGauss {g : MGL n K} (hg : g ∈ maxK n K)
    {d : ℕ} (hP : P ∈ detGauss n K d) : left g P ∈ detGauss n K d := by
  obtain ⟨Q, hQ, h⟩ := mem_detGauss.mp hP
  refine mem_detGauss.mpr ⟨_, Submodule.smul_mem _ (detEmb (g⁻¹).val ^ d) (left_mem hg hQ), ?_⟩
  intro x
  rw [left_apply, h, detEmb_mul, mul_pow, smul_apply, smul_eq_mul, left_apply]
  ring

private lemma recurrence {V ι : Type} [AddCommGroup V] [Module ℂ V] (x : ι → V)
    (h : (Submodule.span ℂ (Set.range x)).FG) :
    ∃ (d : ℕ) (p : Fin d → ι) (c : ι → Fin d → ℂ), ∀ i, ∑ j, c i j • x (p j) = x i := by
  obtain ⟨s, hsub, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h
  let e := Fintype.equivFin (↥s)
  choose p hp using fun j => hsub (e.symm j).property
  refine ⟨_, p, ?_⟩
  suffices ∀ i, ∃ c : _ → ℂ, ∑ j, c j • x (p j) = x i from Classical.skolem.mp this
  intro i
  apply (Submodule.mem_span_range_iff_exists_fun (v := fun j => x (p j)) ℂ).mp
  have : x i ∈ Submodule.span ℂ (Set.range x) := Submodule.subset_span ⟨_, rfl⟩
  rw [he] at this
  refine Submodule.span_mono ?_ this
  intro y hy
  exact ⟨e ⟨y, hy⟩, by simp [hp]⟩

lemma recurrence_pair {V ι : Type} [AddCommGroup V] [Module ℂ V] {x y : ι → V}
    (hx : (Submodule.span ℂ (Set.range x)).FG)
    (hy : (Submodule.span ℂ (Set.range y)).FG) :
    ∃ (d : ℕ) (p : Fin d → ι) (c : ι → Fin d → ℂ),
      (∀ i, ∑ j, c i j • x (p j) = x i) ∧ (∀ i, ∑ j, c i j • y (p j) = y i) := by
  have h : (Submodule.span ℂ (Set.range fun i => (x i, y i))).FG := by
    refine (hx.prod hy).of_le (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨Submodule.subset_span ⟨_, rfl⟩, Submodule.subset_span ⟨_, rfl⟩⟩
  obtain ⟨d, p, c, h⟩ := recurrence _ h
  exact ⟨d, p, c, fun i => by simpa [Prod.fst_sum] using congrArg Prod.fst (h i),
    fun i => by simpa [Prod.snd_sum] using congrArg Prod.snd (h i)⟩

lemma fg_left {ι : Type} (hP : P ∈ matGauss n n K)
    (g : ι → MGL n K) (hg : ∀ i, g i ∈ maxK n K) (a : ι → ℂ) :
    (Submodule.span ℂ (Set.range fun i => a i • left (g i) P)).FG := by
  have hf : (Submodule.span ℂ (Set.range fun i => left (g i) P)).FG := by
    refine gauss_fg_span_range hP (fun i => (leftMap (g i)⁻¹).toLinearMap) ?_ (fun _ _ => rfl)
    exact fun i => matQuad_left ((maxK n K).inv_mem (hg i))
  refine hf.of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma right_expansion (hP : P ∈ matGauss n n K) :
    ∃ (d : ℕ) (Q : Fin d → Test n K) (c : Fin d → (maxK n K) → ℂ),
      (∀ j, Q j ∈ matGauss n n K) ∧ (∀ j, Continuous (c j)) ∧
      ∀ k : maxK n K, right k.val P = ∑ j, c j k • Q j := by
  let S := Submodule.span ℂ (Set.range fun k : maxK n K => right k.val P)
  have : FiniteDimensional ℂ S := by
    apply Module.Finite.iff_fg.mpr
    refine gauss_fg_span_range hP (fun k : maxK n K => (rightMap k.val).toLinearMap)
      ?_ (fun _ _ => rfl)
    exact fun k => matQuad_mul k.prop
  let ev (x) : Test n K →ₗ[ℂ] ℂ := ⟨⟨fun P => P x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨d, x, Q, hQ, h⟩ := exists_interp_submodule S ev (fun _ _ h => DFunLike.ext _ _ h)
  have hs : S ≤ matGauss n n K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact right_mem k.prop hP
  refine ⟨_, Q, fun j k => P (x j * k.val.val), fun j => hs (hQ j), fun j => ?_, fun k => ?_⟩
  · have h : Continuous (fun k : maxK n K => x j * k.val.val) :=
      continuous_const.mul (Units.continuous_val.comp continuous_subtype_val)
    exact P.continuous.comp h
  · exact (h _ (Submodule.subset_span ⟨k, rfl⟩)).symm

variable [MeasurableSpace K] [BorelSpace K]
  {W : MGL n K → ℂ} {a : LocalChar K} {s : ℂ}

lemma continuous_Z (hi : Converges a W s) :
    Continuous (fun P => Z P a W s) := by
  have : (uniformity (Test n K)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  have : ContinuousEval (Test n K) (Mat n K) ℂ := schwartz_continuousEval
  unfold Z
  apply continuous_integral_barrelled ℂ _ _ _ hi
  · simp [fn, add_mul]
  · simp [fn, mul_assoc]
  · refine Eventually.of_forall fun x => ((continuous_eval_const _).mul
      continuous_const).mul continuous_const

private lemma detect {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {i : X → E} (hi : Topology.IsInducing i)
    {w : X → ℂ} (hw : Continuous w) {x : X} (hx : w x ≠ 0) :
    ∃ P : 𝓢(E, ℂ), (∀ y, 0 ≤ (P (i y) * w y).re) ∧ 0 < (P (i x) * w x).re := by
  let c := (w x)⁻¹
  have he : 0 < (c * w x).re := by simp [c, hx]
  have : ∀ᶠ y in 𝓝 x, 0 < (c * w y).re :=
    (Complex.continuous_re.comp (continuous_const.mul hw)).continuousAt.eventually (lt_mem_nhds he)
  rw [hi.nhds_eq_comap] at this
  obtain ⟨U, hU, h⟩ := this
  obtain ⟨f, hs, hc, hd, hr, hf⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  have hc' : HasCompactSupport (fun z => (f z : ℂ) * c) :=
    hc.comp_left (g := fun t : ℝ => t * c) (by simp)
  refine ⟨hc'.toSchwartzMap ((Complex.ofRealCLM.contDiff.comp hd).mul contDiff_const), ?_, ?_⟩
  · intro y
    change 0 ≤ ((f (i y) : ℂ) * c * _).re
    by_cases hy : f (i y) = 0
    · simp [hy]
    have hiy := hs (subset_tsupport f hy)
    rw [mul_assoc, Complex.re_ofReal_mul]
    exact mul_nonneg (hr (Set.mem_range_self _)).1 (h hiy).le
  · change 0 < ((f (i x) : ℂ) * c * _).re
    rwa [hf, Complex.ofReal_one, one_mul]

lemma exists_Z_det_ne (hdense : Dense (matGauss n n K : Set (Test n K)))
    (hi : Converges a W s) (hw : Continuous W) (hone : W 1 ≠ 0) (d : ℕ) :
    ∃ P ∈ detGauss n K d, Z P a W s ≠ 0 := by
  let p (x : Mat n K) := detEmb x ^ d
  have hp : Function.HasTemperateGrowth p :=
    IsRealPoly.hasTemperateGrowth (by
      exact pow_mem (isRealPoly_detEmb (K := K) (m := n)) _)
  let F := SchwartzMap.smulLeftCLM ℂ p
  let w (g : MGL n K) := p g.val * W g * wt a s g
  have hc : Continuous w :=
    ((hp.1.continuous.comp Units.continuous_val).mul hw).mul (continuous_wt ..)
  have h : w 1 ≠ 0 := by simpa [w, p, detEmb] using hone
  have he : Topology.IsInducing (fun g : MGL n K => g.val) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.isInducing
  obtain ⟨P, hP, hP1⟩ := detect he hc h
  have e g : P g.val * w g = fn (F P) a W s g := by
    dsimp [w, F, p, fn]
    rw [SchwartzMap.smulLeftCLM_apply_apply hp, smul_eq_mul]
    ring
  simp_rw [e] at hP hP1
  have pos : 0 < RCLike.re (Z (F P) a W s) := by
    rw [Z, ← integral_re (hi _)]
    exact integral_pos_of_integrable_nonneg_nonzero
      (Complex.continuous_re.comp (continuous_fn hw)) (hi _).re hP hP1.ne'
  by_contra! hz
  have closed := isClosed_eq ((continuous_Z hi).comp F.continuous) (continuous_const (y := 0))
  have hp0 : Z (F P) a W s = 0 :=
    closure_minimal (fun Q hQ => hz (F Q) ⟨Q, hQ, rfl⟩) closed (hdense P)
  simp [hp0] at pos

end OAI.NumberTheory.Langlands.ArchRS.GJ
