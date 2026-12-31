module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open scoped OAI.Analysis.NormEstimates


/-!
# Spectral dichotomy (real)

`split_real` and related spectral characterizations via complexification.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral
open scoped Analysis.NormEstimates.FastNormed

/-!
## Properties of the complexification

Preservation of compactness, operator norm and rank,
using real/imaginary parts.
-/

@[expose] public section
open Complex (I)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace CX

def re : CX X →L[ℝ] X := ContinuousLinearMap.apply ℝ X (1 : ℂ)

def im : CX X →L[ℝ] X := ContinuousLinearMap.apply ℝ X (-I)

def emb : X →L[ℝ] CX X := ContinuousLinearMap.smulRightL ℝ ℂ X Complex.reCLM

def embI : X →L[ℝ] CX X := I • emb

theorem re_apply (x : CX X) : re x = x.clm 1 := rfl
theorem im_apply (x : CX X) : im x = x.clm (-I) := rfl
theorem emb_apply (x : X) (z : ℂ) : (emb x).clm z = z.re • x := rfl
theorem embI_apply (x : X) (z : ℂ) : (embI x).clm z = -z.im • x := by
  show (I • emb x).clm z = _
  simp [clm_smul, emb_apply]

@[simp] theorem re_emb (x : X) : re (emb x) = x := by simp [re_apply, emb_apply]
@[simp] theorem im_emb (x : X) : im (emb x) = 0 := by simp [im_apply, emb_apply]
@[simp] theorem re_embI (x : X) : re (embI x) = 0 := by simp [re_apply, embI_apply]
@[simp] theorem im_embI (x : X) : im (embI x) = x := by simp [im_apply, embI_apply]

theorem re_smul (x : CX X) (z : ℂ) : re (z • x) = x.clm z := by
  rw [re_apply, clm_smul, mul_one]

theorem decomp (x : CX X) : emb (re x) + embI (im x) = x := by
  ext z
  rw [clm_add, emb_apply, embI_apply, re_apply, im_apply, ← map_smul, ← map_smul,
    ← map_add, neg_smul_neg, Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]

theorem norm_re_le (x : CX X) : ‖re x‖ ≤ ‖x‖ :=
  (x.clm.le_opNorm 1).trans (by rw [norm_one, mul_one]; exact le_rfl)

theorem norm_emb (x : X) : ‖emb x‖ = ‖x‖ := by
  refine le_antisymm ((emb x).clm.opNorm_le_bound (norm_nonneg _) fun z => ?_)
    (by simpa using norm_re_le (emb x))
  rw [emb_apply, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (norm_nonneg _)

end CX
open CX
variable (M N : X →L[ℝ] X)

theorem clm_cx (x : CX X) (z : ℂ) : (cx M x).clm z = M (x.clm z) := rfl

theorem cx_emb (x : X) : cx M (emb x) = emb (M x) := by
  ext z
  rw [clm_cx, emb_apply, emb_apply, map_smul]

theorem cx_one : cx (1 : X →L[ℝ] X) = 1 := rfl
theorem cx_sub : cx (M - N) = cx M - cx N := rfl
theorem cx_mul : cx (M * N) = cx M * cx N := rfl

theorem cx_pow (n : ℕ) : cx (M ^ n) = cx M ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, cx_mul, ih, pow_succ]

theorem norm_cx : ‖cx M‖ = ‖M‖ := by
  apply le_antisymm
  · exact (cx M).opNorm_le_bound (norm_nonneg _) (fun x => M.opNorm_comp_le x.clm)
  · exact M.opNorm_le_bound (norm_nonneg _) (fun x => by
      simpa [cx_emb, norm_emb] using (cx M).le_opNorm (emb x))

theorem cx_inj : Function.Injective (cx (X := X)) := by
  intro A B h
  apply sub_eq_zero.mp
  rw [← norm_eq_zero, ← norm_cx, cx_sub, h, sub_self, norm_zero]

theorem compact_cx (h : IsCompactOperator M) : IsCompactOperator (cx M) := by
  have e : ⇑(cx M) = (emb ∘ M ∘ re) + (embI ∘ M ∘ im) :=
    funext fun x => (decomp (cx M x)).symm
  rw [e]
  exact ((h.comp_clm re).clm_comp emb).add ((h.comp_clm im).clm_comp embI)

theorem rank_cx (h : FiniteDimensional ℂ (cx M).range) :
    FiniteDimensional ℝ M.range ∧ Module.finrank ℝ M.range = Module.finrank ℂ (cx M).range := by
  let V := (cx M).range
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  have hr (x : V) : re x.val ∈ M.range := by
    obtain ⟨_, y, rfl⟩ := x
    exact ⟨re y, rfl⟩
  have hi (x : V) : im x.val ∈ M.range := by
    obtain ⟨_, y, rfl⟩ := x
    exact ⟨im y, rfl⟩
  let L : V →ₗ[ℝ] M.range × M.range :=
    { toFun := fun x => (⟨_, hr x⟩, ⟨_, hi x⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs : Function.Surjective L := by
    rintro ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩
    let y := emb a + embI b
    refine ⟨⟨_, y, rfl⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · show M (re y) = M a; simp [y]
    · show M (im y) = M b; simp [y]
  have hL : Function.Injective L := by
    intro x y e
    have er : re x.val = re y.val := congrArg (fun p => p.1.val) e
    have ei : im x.val = im y.val := congrArg (fun p => p.2.val) e
    exact Subtype.ext (by rw [← decomp x.val, er, ei, decomp])
  have hf : FiniteDimensional ℝ M.range :=
    FiniteDimensional.of_surjective ((LinearMap.fst ..).comp L)
      (Prod.fst_surjective.comp hs)
  have e := (LinearEquiv.ofBijective L ⟨hL, hs⟩).finrank_eq
  rw [Module.finrank_prod, ← Module.finrank_mul_finrank ℝ ℂ V,
    Complex.finrank_real_complex, ← two_mul] at e
  exact ⟨hf, Nat.eq_of_mul_eq_mul_left (by decide) e.symm⟩
end

/-!
## Real dichotomy

The complex dichotomy descends: its projection and partial inverse
commute with taking real parts by the dynamical characterization.
The dimension over the reals is the complex dimension of the sum
of high generalized eigenspaces.
-/

section
open CX

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {M H : X →L[ℝ] X} {k : Cut}

private theorem restrict (T : CX X →L[ℂ] CX X)
    (h : ∀ x, emb (re (T x)) = T (emb (re x))) :
    ∃ A : X →L[ℝ] X, cx A = T := by
  let A := re ∘L T.restrictScalars ℝ ∘L emb
  have hr (x) : A (re x) = re (T x) := by
    show re (T (emb (re x))) = _
    rw [← h, re_emb]
  refine ⟨A, ?_⟩
  ext x z
  rw [clm_cx, ← re_smul, hr, map_smul, re_smul]

private theorem descend (d : Split (cx M) k) :
    ∃ e : Split M k, cx e.P = d.P ∧ e.rank = d.rank := by
  let J : CX X →L[ℝ] CX X := emb ∘L re
  have h (x) : J (cx M x) = cx M (J x) := (cx_emb M (re x)).symm
  obtain ⟨P, hp⟩ := restrict _ (d.map_P d h)
  obtain ⟨B, hb⟩ := restrict _ (d.map_B d h)
  obtain ⟨hf, hr⟩ := rank_cx P (by rw [hp]; exact d.finite)
  rw [hp] at hr
  have hbnd (n : ℕ) : ‖B ^ n * P‖ ≤ 1 * ‖d.B ^ n * d.P‖ := by
    rw [← norm_cx, cx_mul, cx_pow, hp, hb, one_mul]
  refine ⟨⟨P, B, cx_inj ?_, hf, cx_inj ?_, cx_inj ?_, cx_inj ?_, ?_,
    d.back.bound zero_le_one hbnd, fun hk => (d.poly hk).bound zero_le_one hbnd⟩, hp, hr⟩
  · rw [cx_mul, hp, d.PP]
  · rw [cx_mul, hp, hb, d.BP]
  · rw [cx_mul, hp, hb, d.MB]
  · rw [cx_mul, hp, hb, d.BM]
  · refine d.forth.bound zero_le_one (fun n => ?_)
    rw [← norm_cx, cx_mul, cx_pow, cx_sub, hp, cx_one, one_mul]

/-- Spectral dichotomy for a compact perturbation of a contraction. -/
public theorem split_real [CompleteSpace X] (hH : ‖H‖ < 1)
    (hc : IsCompactOperator ⇑(M - H)) (k : Cut) :
    Nonempty (Split M k) ∧ CountFinite M k ∧
    ∀ e : Split M k, (cx e.P).range = highSpace (cx M) k ∧ e.rank = count M k := by
  have hc' := compact_cx _ hc
  rw [cx_sub] at hc'
  obtain ⟨d, hd⟩ := split_complex (by rwa [norm_cx]) hc' k
  obtain ⟨d', hp, hr⟩ := descend d
  unfold CountFinite count
  rw [← hd]
  refine ⟨⟨d'⟩, inferInstance, fun e => ?_⟩
  have he : e.P = d'.P := ContinuousLinearMap.ext
    (e.map_P d' (A := (1 : X →L[ℝ] X)) (fun _ => rfl))
  constructor
  · rw [he, hp]; rfl
  · unfold Split.rank Split.Z
    rw [he]
    exact hr
end

/-!
## Spectral radius on the low subspace
-/

public section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {M : X →L[ℝ] X} {k : Cut}

namespace Split
variable (d : Split M k)

/-- Restriction of `M` to the low subspace. -/
@[expose] def low : d.S →L[ℝ] d.S := M.restrict (fun _ hx => d.preserves_S hx)

private theorem low_pow (n : ℕ) (x : d.S) : ((d.low ^ n) x : X) = (M ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
    rfl

private theorem rate_low (s : ℝ) :
    Rate (fun n => cx d.low ^ n) s ↔ Rate (fun n => M ^ n * d.Q) s := by
  constructor
  · intro h
    refine h.bound (norm_nonneg d.Q) (fun n => ?_)
    rw [← cx_pow, norm_cx, mul_comm]
    refine (M ^ n * d.Q).opNorm_le_bound (by positivity) (fun x => ?_)
    let y : d.S := ⟨d.Q x, d.Q_mem x⟩
    show ‖(M ^ n) y‖ ≤ _
    rw [← d.low_pow, mul_assoc]
    exact ((d.low ^ n).le_opNorm y).trans
      (mul_le_mul_of_nonneg_left (d.Q.le_opNorm x) (norm_nonneg _))
  · intro h
    refine h.bound zero_le_one (fun n => ?_)
    rw [← cx_pow, norm_cx, one_mul]
    refine (d.low ^ n).opNorm_le_bound (norm_nonneg _) (fun x => ?_)
    have he : d.Q x = x := by rw [d.Q_apply, d.mem_S.mp x.property, sub_zero]
    show ‖((d.low ^ n) x : X)‖ ≤ _
    rw [d.low_pow]
    simpa only [mul_apply_eq_comp, he] using! (M ^ n * d.Q).le_opNorm x

/-- Strict spectral-radius inequality in terms of power bounds. -/
theorem low_radius_lt [CompleteSpace X] {w : ℝ} (hw : 0 < w) :
    spectralRadius ℂ (cx d.low) < ENNReal.ofReal (1 / w) ↔
    ∃ s : ℝ, 0 < s ∧ w * s < 1 ∧ Rate (fun n => M ^ n * d.Q) s := by
  rw [radius_lt_iff]
  simp only [lt_div_iff₀' hw, d.rate_low]

end Split
end

/-!
## Counting with algebraic multiplicity

Under `CountFinite`, the high eigenvalues form a finite set,
each with finite-dimensional generalized eigenspace.
The count is their number with algebraic multiplicity
(i.e. sum of those dimensions).
-/

public section
open Module Module.End

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {M : X →L[ℂ] X} {k : Cut}

@[expose] def highEigen (M : X →L[ℂ] X) (k : Cut) : Set ℂ :=
  {z | k.high ‖z‖ ∧ HasEigenvalue M.toLinearMap z}

theorem maxGen_le_high {z : ℂ} (hz : k.high ‖z‖) :
    maxGenEigenspace M.toLinearMap z ≤ highSpace M k :=
  le_iSup₂_of_le z hz le_rfl

theorem count_multiplicities (h : FiniteDimensional ℂ (highSpace M k)) :
    (∀ z : highEigen M k, FiniteDimensional ℂ (maxGenEigenspace M.toLinearMap z)) ∧
    (highEigen M k).Finite ∧
    (∀ [Fintype (highEigen M k)], finrank ℂ (highSpace M k) =
      ∑ z : highEigen M k, finrank ℂ (maxGenEigenspace M.toLinearMap z)) := by
  classical
  let T : End ℂ X := M.toLinearMap
  let p (z : highEigen M k) := T.maxGenEigenspace z
  have hp (z) : p z ≤ highSpace M k := maxGen_le_high z.property.1
  have hf (z) : FiniteDimensional ℂ (p z) := Submodule.finiteDimensional_of_le (hp z)
  refine ⟨hf, ?_, fun {_} => ?_⟩
  · choose x hx using fun z : highEigen M k => z.property.2.exists_hasEigenvector
    have hm (z) : x z ∈ p z :=
      (T.genEigenspace z).monotone (le_top (a := 1)) (hx z).1
    have hi : LinearIndependent ℂ (fun z => (⟨x z, hp z (hm z)⟩ : highSpace M k)) :=
      LinearIndependent.of_comp (highSpace M k).subtype (T.eigenvectors_linearIndependent _ _ hx)
    exact Set.finite_coe_iff.mp hi.finite
  · have hind : iSupIndep p := T.independent_maxGenEigenspace.comp Subtype.val_injective
    have hall : highSpace M k = iSup p := by
      refine le_antisymm (iSup₂_le fun z hz => ?_) (iSup_le hp)
      by_cases hn : T.maxGenEigenspace z = ⊥
      · exact hn.trans_le bot_le
      exact le_iSup p ⟨z, hz, HasUnifEigenvalue.lt zero_lt_one hn⟩
    rw [hall, Submodule.iSup_eq_range_dfinsupp_lsum,
      LinearMap.finrank_range_of_inj hind.dfinsupp_lsum_injective]
    exact Module.finrank_directSum ℂ (fun z => p z)
end

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral
