module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Curve.Hom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AnalyticHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc
import Mathlib.RingTheory.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ArchVolume.ArchVolume

/-!
# Hom spaces and CM via calibration

A direct calculation with rectangular rational lattices tells us what
multipliers can occur, and when conjugation eigenspaces are nonzero
on Hom. In particular we can recognize CM, even tested over an algebraic
closure at the original field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Ratio

open BSD.Common Abelian CategoryTheory ComplexConjugate

namespace IsRat

variable {x y : ℝ}

lemma zero : IsRat 0 := ⟨0, by simp⟩

lemma cast (q : ℚ) : IsRat (q : ℝ) := ⟨q,rfl⟩

lemma div (hx : IsRat x) (hy : IsRat y) : IsRat (x/y) := by
  obtain ⟨p,rfl⟩ := hx; obtain ⟨q,rfl⟩ := hy
  exact ⟨p/q, by simp⟩

lemma mul (hx : IsRat x) (hy : IsRat y) : IsRat (x*y) := by
  obtain ⟨p,rfl⟩ := hx; obtain ⟨q,rfl⟩ := hy
  exact ⟨p*q, by simp⟩

lemma cancel (h : IsRat (x*y)) (hx : IsRat x) (hne : x ≠ 0) : IsRat y := by
  simpa [hne] using h.div hx

lemma of_scaled (hy : IsRat y) (h : Scaled ℚ x y) : IsRat x := by
  obtain ⟨q,_,rfl⟩ := Scaled.rat_iff.mp h
  exact (cast q).mul hy

end IsRat

namespace Curve

variable {R S : Curve ℝ} {s t : ℝ}

namespace Calibrated

variable (hR : R.c.Calibrated s) (hS : S.c.Calibrated t)

include hR in
lemma planes (S : Curve ℝ) (z : ℂ) :
    RationalMult R.basis S.basis z ↔
    z ∈ hull S.c.grid ∧ z * (Complex.I * s) ∈ hull S.c.grid := by
  rw [rationalMult_iff]
  constructor
  · exact fun h => ⟨by simpa using h _ hR.one, h _ hR.imag⟩
  · rintro ⟨h,k⟩ w hw
    obtain ⟨x,y,rfl⟩ := (hR.mem _).mp hw
    let D := hull S.c.grid
    rw [show z * (x + y * Complex.I * s) = x • z + y • (z * (Complex.I * s)) by
      simp only [Rat.smul_def]; ring]
    exact D.add_mem (D.smul_mem _ h) (D.smul_mem _ k)

include hR hS

lemma image (z : ℂ) :
    RationalMult R.basis S.basis z ↔
    ∃ x y : ℚ, z = x + y * Complex.I * t ∧ IsRat (x * s / t) ∧ IsRat (y * s * t) := by
  rw [hR.planes, hS.mem, hS.mem]
  constructor
  · rintro ⟨⟨x,y,rfl⟩,u,v,h⟩
    refine ⟨x,y,rfl, ⟨v,?_⟩, -u,?_⟩
    · rw [div_eq_iff hS.pos.ne']
      simpa using congrArg Complex.im h
    · replace h := congrArg Complex.re h
      simp at h ⊢
      linear_combination -h
  · rintro ⟨x,y,rfl,⟨p,hp⟩,q,hq⟩
    refine ⟨⟨x,y,rfl⟩,-q,p,?_⟩
    apply Complex.ext
    · simp
      linear_combination hq
    · simpa using (div_eq_iff hS.pos.ne').mp hp

lemma axes (f : HomC R.spec S.spec) :
    ((R.factor S f).re ≠ 0 → IsRat (s/t)) ∧
    ((R.factor S f).im ≠ 0 → IsRat (s*t)) := by
  obtain ⟨x,y,h,hx,hy⟩ := (hR.image hS _).mp (R.rationalMult_factor S f)
  rw [mul_div_assoc] at hx
  rw [mul_assoc] at hy
  rw [h]
  constructor
  · exact fun h => hx.cancel (.cast x) (by simpa using h)
  · intro h
    have h' : (y : ℝ) * t ≠ 0 := by simpa using h
    exact hy.cancel (.cast y) (left_ne_zero_of_mul h')

end Calibrated

variable (R S) in
lemma eigen_one (f : HomC R.spec S.spec) :
    Eigen f 1 ↔ (R.factor S f).im = 0 := by
  rw [eigen_iff R S, Complex.ext_iff]
  simp
  constructor <;> intro h <;> linarith

variable (R S) in
lemma eigen_neg (f : HomC R.spec S.spec) :
    Eigen f (-1) ↔ (R.factor S f).re = 0 := by
  rw [eigen_iff R S, Complex.ext_iff]
  simp
  constructor <;> intro h <;> linarith

namespace Calibrated

variable (hR : R.c.Calibrated s) (hS : S.c.Calibrated t)
include hR hS

lemma plus : HasEigen R.spec S.spec 1 ↔ IsRat (s/t) := by
  constructor
  · rintro ⟨f,hf,he⟩
    rw [nonzero_iff_factor R S] at hf
    rw [eigen_one R S] at he
    exact (hR.axes hS f).1 (fun h => hf (Complex.ext h he))
  · intro h
    apply R.hasEigen_of_multiplier S 1 _ one_ne_zero 1 (by simp)
    rw [hR.image hS]
    exact ⟨1,0,by simp [h, IsRat.zero]⟩

lemma minus : HasEigen R.spec S.spec (-1) ↔ IsRat (s*t) := by
  constructor
  · rintro ⟨f,hf,he⟩
    rw [nonzero_iff_factor R S] at hf
    rw [eigen_neg R S] at he
    exact (hR.axes hS f).2 (fun h => hf (Complex.ext he h))
  · intro h
    apply R.hasEigen_of_multiplier S (Complex.I * t) _
      (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hS.pos.ne')) (-1) (by simp)
    rw [hR.image hS]
    exact ⟨0,1,by simp [h, IsRat.zero]⟩

lemma related : Related R.spec S.spec ↔ IsRat (s/t) ∨ IsRat (s*t) := by
  constructor
  · rintro ⟨f,hf⟩
    rw [nonzero_iff_factor R S] at hf
    by_cases h : (R.factor S f).re = 0
    · exact .inr ((hR.axes hS f).2 (fun hi => hf (Complex.ext h hi)))
    · exact .inl ((hR.axes hS f).1 h)
  · rw [← hR.plus hS, ← hR.minus hS]
    rintro (⟨f,hf,_⟩ | ⟨f,hf,_⟩) <;> exact ⟨f,hf⟩

lemma report : HomReport R.basis s S.basis t where
  defined := R.mult_unique S
  faithful := R.mult_faithful S
  eigen := R.mult_eigen S
  image := hR.image hS
  plus := hR.plus hS
  minus := hR.minus hS
  related := hR.related hS

end Calibrated

/-! ## CM -/

variable {K L : Type} [Field K] [Field L]
variable (A : Curve K)

def Extra : Prop :=
  ∃ u : A.toGS ⟶ A.toGS, ∀ n : ℤ, u ≠ n • 𝟙 _

lemma extra_bc [IsAlgClosed K] (i : K →+* L) : (A.bc i).Extra ↔ A.Extra := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := AV.hom_desc_ac A.toAV A.toAV i u
    refine ⟨v, fun n h => hu n ?_⟩
    subst v; rfl
  · rintro ⟨v,hv⟩
    have ff : i.FaithfullyFlat := by
      let := i.toAlgebra
      change Module.FaithfullyFlat K L
      infer_instance
    exact ⟨v.bc i, fun n h => hv n (GS.bc_injective_ff ff h)⟩

lemma cm_iff : CM A.spec ↔ (A.bc (algebraMap K (AlgebraicClosure K))).Extra := by
  let E := A.bc (algebraMap K (AlgebraicClosure K))
  let e := Points.homEquiv E.toGS E.toGS
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨e f,fun n h => ?_⟩
    obtain ⟨x,hx⟩ := hf n
    exact hx (congr($(h).app (.id _) x))
  · rintro ⟨u,hu⟩
    refine ⟨e.symm u,fun n => ?_⟩
    by_contra! h
    exact hu n (E.pts_ext E h)

lemma extend_embedding (σ : K →+* ℂ) :
    ∃ i : AlgebraicClosure K →+* ℂ, i.comp (algebraMap K _) = σ := by
  let := σ.toAlgebra
  let i : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨i.toRingHom, i.comp_algebraMap⟩

lemma cm_iff_complex (σ : K →+* ℂ) : CM A.spec ↔ (A.bc σ).Extra := by
  obtain ⟨i,rfl⟩ := extend_embedding σ
  rw [cm_iff, ← bc_bc, extra_bc _ i]

variable (R)

lemma noninteger (u : R.c.toGS ⟶ R.c.toGS) :
    (∀ n : ℤ, u ≠ n • 𝟙 _) ↔ (R.c.multiplier R.c u).im ≠ 0 := by
  constructor
  · intro h him
    let k := (R.c.multiplier R.c u).re
    have he : R.c.multiplier R.c u = (k : ℂ) := Complex.ext rfl him
    have hu := R.c.maps_grid R.c u R.width_complex
    rw [he, ← Complex.ofReal_mul, mem_grid_ofReal] at hu
    obtain ⟨n,hn⟩ := R.width_multiple hu
    have hk : k = n := mul_right_cancel₀ R.width_pos.ne' hn
    refine h n (R.c.multiplier_injective R.c ?_)
    rw [he, hk, multiplier_zsmul, multiplier_id, mul_one, Complex.ofReal_intCast]
  · intro him n h
    rw [h, multiplier_zsmul, multiplier_id, mul_one] at him
    simp at him

variable {R}

lemma Calibrated.extra (h : R.c.Calibrated s) : R.c.Extra ↔ IsRat (s^2) := by
  rw [sq]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨f,rfl⟩ := (R.homEquiv R).surjective u
    exact (h.axes h f).2 ((R.noninteger _).mp hu)
  · intro hm
    obtain ⟨f,hf,he⟩ := (h.minus h).mpr hm
    rw [nonzero_iff_factor R R] at hf
    rw [eigen_neg R R] at he
    exact ⟨R.homEquiv R f, (R.noninteger _).mpr fun hi => hf (Complex.ext he hi)⟩

abbrev realFiber (w : RealPlace K) := A.bc (realMap w)

def shape (w : RealPlace K) := (A.realFiber w).slope

lemma shape_pos (w : RealPlace K) : 0 < A.shape w := (A.realFiber w).slope_pos

lemma calibrated (w : RealPlace K) :
    (A.realFiber w).normal.c.Calibrated (A.shape w) :=
  (A.realFiber w).calibrated_normal

lemma cm_shape (w : RealPlace K) : CM A.spec ↔ IsRat (A.shape w ^ 2) :=
  (A.cm_iff_complex ((algebraMap ℝ ℂ).comp (realMap w))).trans (A.calibrated w).extra

end Curve
end BSDSpec.Ratio

/-!
## Reading the infinite-place data

Two uses: reading frames by calibration, reading volume factors by
width and area.
-/


namespace BSDSpec.Ratio

open BSD.Common Abelian CategoryTheory Module

namespace Curve

variable {K : Type} [Field K] (A : Curve K)
variable (F : Type) [RCLike F] [Algebra K F]

lemma inf_exists : Nonempty (InfData F A.basis) :=
  ArchVolume.ex A.toAV _ F

lemma inf_exp (D : InfData F A.basis) (x) :
    D.exp x = (A.bc (algebraMap K F)).ex (x 0) := by
  let X := A.bc (algebraMap K F)
  let e := ArchVolume.chart A.toAV A.basis F
  have h : e.symm x = X.vec (x 0) :=
    GS.Lie.ext ((Lie.lincomb_eq A.toGS A.basis x).symm.trans (A.lincomb (algebraMap K F) x))
  have h' : D.exp (e (e.symm x)) = X.exp (e.symm x) :=
    ArchVolume.exp_eq A.toAV A.basis F D _
  rw [LinearEquiv.apply_symm_apply, h] at h'
  exact h'

variable (R : Curve ℝ)

lemma exp_zero (D : InfData ℂ R.basis) (z : ℂ) :
    D.exp (fun _ => z) = 0 ↔ z ∈ R.c.grid := by
  rw [R.inf_exp]
  exact (R.c.mem_grid _).symm

lemma frame_iff (s : ℝ) : Frame R.basis s ↔ R.c.Calibrated s := by
  simp_rw [Frame, exp_zero, ← mem_hull]
  constructor
  · rintro ⟨hp,-,h⟩
    exact ⟨hp, (h _).mpr ⟨1,0,by simp⟩, (h _).mpr ⟨0,1,by simp⟩⟩
  · exact fun h => ⟨h.pos,(R.inf_exists ℂ).some,h.mem⟩

lemma frame_normal (s : ℝ) (hp : 0 < s) (hs : Scaled ℚ s R.slope) :
    Frame R.normal.basis s :=
  (R.normal.frame_iff _).mpr (R.calibrated_normal.of_scaled hp hs)

end Curve

open Curve

lemma frame_calibrated {A : Points ℝ} (hA : Elliptic A)
    {b : A.LieBasis 1} {s : ℝ} (hs : Frame b s) :
    (Curve.of A hA.1 b).c.Calibrated s := by
  rw [← frame_iff, basis_of]
  exact hs

lemma homReport {A B : Points ℝ} {b : A.LieBasis 1} {s : ℝ} {c : B.LieBasis 1} {t : ℝ}
    (hA : Elliptic A) (hB : Elliptic B) (hs : Frame b s) (ht : Frame c t) :
    HomReport b s c t := by
  have H := (frame_calibrated hA hs).report (frame_calibrated hB ht)
  rw [basis_of, basis_of] at H
  exact H

namespace Curve

lemma slope_of_frame (R : Curve ℝ) {b : R.spec.LieBasis 1} {s : ℝ}
    (hs : Frame b s) : Scaled ℚ s R.slope :=
  ((frame_calibrated R.elliptic hs).plus R.calibrated_normal |>.mp R.self_eigen).scaled_of_div
    hs.1.ne' R.slope_pos.ne'

/-! ## Volume factor -/

variable {K : Type} [Field K] (A : Curve K)
variable (F : Type) [RCLike F] [Algebra K F]

private def gram {n : ℕ} (b : Basis (Fin n) ℝ F) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Algebra.trace ℝ F (b i * b j)

open scoped Analytic in
private lemma factor_rule (D : InfData F A.basis) (r : ℝ)
    (H : ∀ (n : ℕ) (b : Basis (Fin n) ℝ F), n = finrank ℝ F →
      (∀ i, b i ∈ (A.bc (algebraMap K F)).grid) →
      Scaled ℚ (Real.sqrt |(gram F b).det|) r) :
    Scaled ℚ (archFactor F D) r := by
  let X := A.bc (algebraMap K F)
  have hi : D.exp.range.index ≠ 0 := by
    rw [ArchVolume.range A.toAV]
    exact X.numComponents_pos_of_compact.ne'
  let b := D.P.map (LinearEquiv.funUnique (Fin 1) ℝ F)
  have be (i) : b i = D.P i 0 := by simp [b]
  have hb (i) : b i ∈ X.grid := by
    rw [be, mem_grid]
    have h := (D.lattice _).mpr (Submodule.subset_span (Set.mem_range_self i))
    rw [A.inf_exp] at h
    exact h
  have hn : D.n = finrank ℝ F := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  have hgram : (Matrix.of fun i j => Algebra.trace ℝ F (∑ k, D.P i k * D.P j k)) = gram F b := by
    ext i j
    simp [gram,be]
  rw [archFactor]
  rw [hgram]
  simpa using (H _ b hn hb).mul (Scaled.nat D.exp.range.index
    (show (D.exp.range.index : ℝ) ≠ 0 by exact_mod_cast hi))

lemma factor_real [Algebra K ℝ] (D : InfData ℝ A.basis) :
    Scaled ℚ (archFactor ℝ D) (A.bc (algebraMap K ℝ)).width := by
  refine A.factor_rule _ D _ (fun n b hn hb => ?_)
  rw [finrank_self] at hn
  subst n
  let R := A.bc (algebraMap K ℝ)
  have gram_eq : (gram ℝ b).det = b 0 ^ 2 := by simp [gram,sq]
  rw [gram_eq, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]
  exact (Scaled.abs_self _).trans (R.width_scaled ((R.mem_grid_ofReal _).mpr (hb _)) (b.ne_zero 0))

lemma factor_complex [Algebra K ℂ] (D : InfData ℂ A.basis) :
    Scaled ℚ (archFactor ℂ D) (A.bc (algebraMap K ℂ)).area := by
  refine A.factor_rule _ D _ (fun n b hn hb => ?_)
  rw [Complex.finrank_real_complex] at hn
  subst n
  let X := A.bc (algebraMap K ℂ)
  have gram_eq : (gram ℂ b).det = -((2 * cross (b 0) (b 1)) ^ 2) := by
    simp [Matrix.det_fin_two, gram, Algebra.trace_complex_apply, cross]
    ring
  rw [gram_eq, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]
  refine (Scaled.abs_self _).trans ?_
  refine Scaled.trans (Scaled.rat_iff.mpr ⟨2,by norm_num, by push_cast; rfl⟩) ?_
  exact X.cross_scaled (hb _) (hb _) (cross_basis_ne b)

end Curve
end BSDSpec.Ratio

end OAI.NumberTheory.BirchSwinnertonDyer
