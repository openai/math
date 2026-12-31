module

public import OAI.NumberTheory.Langlands.PLBasic
public import OAI.NumberTheory.Langlands.Bose.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Affine endpoints and PL presentations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Bose
open scoped RealInnerProductSpace

section

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Bose

@[simp]
theorem aff_smul (t : ℝ) (e : AffineEnd E) (x : E) : aff (t • e) x = t * aff e x := by
  simp only [aff, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul, mul_add]

/-- Evaluation against fixed momentum is linear in the endpoint. -/
def affEval (x : E) : AffineEnd E →ₗ[ℝ] ℝ where
  toFun e := aff e x
  map_add' _ _ := aff_add _ _ _
  map_smul' _ _ := aff_smul _ _ _

@[simp] theorem affEval_apply (x : E) (e) : affEval x e = aff e x := rfl

@[simp] theorem aff_neg (e : AffineEnd E) (x : E) : aff (-e) x = -aff e x :=
  map_neg (affEval x) e

@[simp] theorem aff_sub (e d : AffineEnd E) (x : E) : aff (e - d) x = aff e x - aff d x :=
  map_sub (affEval x) e d

theorem aff_sum {ι : Type*} (s : Finset ι) (e : ι → AffineEnd E) (x : E) :
    aff (∑ i ∈ s, e i) x = ∑ i ∈ s, aff (e i) x :=
  map_sum (affEval x) e s

/-- The profile of an affine endpoint. -/
def affMap : AffineEnd E →ₗ[ℝ] (E →ᵃ[ℝ] ℝ) where
  toFun e := (innerₛₗ ℝ e.1).toAffineMap + AffineMap.const ℝ E e.2
  map_add' e d := AffineMap.ext (aff_add e d)
  map_smul' t e := AffineMap.ext (aff_smul t e)

@[simp] theorem affMap_apply (e : AffineEnd E) (x : E) : affMap e x = aff e x := rfl

@[simp] theorem affMap_linear (e : AffineEnd E) (x : E) :
    (affMap e).linear x = ⟪e.1, x⟫ :=
  add_zero _

end Bose

theorem IsAffSup.aff (e : AffineEnd E) : IsAffSup (aff e) :=
  .affine (affMap e)

theorem IsPL.aff (e : AffineEnd E) : IsPL (aff e) := (IsAffSup.aff e).isPL

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem Bose.exists_aff (a : E →ᵃ[ℝ] ℝ) : ∃ e : AffineEnd E, ∀ x, a x = aff e x := by
  have := FiniteDimensional.complete ℝ E
  refine ⟨((InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap a.linear), a 0),
    fun x => ?_⟩
  simp only [aff, InnerProductSpace.toDual_symm_apply]
  change _ = a.linear x + _
  simpa only [vadd_eq_add, add_zero] using a.map_vadd 0 x

variable {f : E → ℝ}

theorem IsAffSup.exists_iSup_aff (hf : IsAffSup f) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (e : ι → AffineEnd E),
      ∀ x, f x = ⨆ i, Bose.aff (e i) x := by
  obtain ⟨ι, fi, hi, a, ha⟩ := hf
  choose e he using fun i => exists_aff (a i)
  exact ⟨ι, fi, hi, e, fun x => (ha x).trans (iSup_congr fun _ => he _ x)⟩

theorem IsAffSup.exists_finset_aff (hf : IsAffSup f) :
    ∃ (s : Finset (AffineEnd E)) (hs : s.Nonempty), ∀ x, f x = s.sup' hs (fun e => Bose.aff e x) := by
  classical
  obtain ⟨ι, _, _, e, he⟩ := hf.exists_iSup_aff
  refine ⟨Finset.univ.image e, Finset.univ_nonempty.image _, fun x => ?_⟩
  rw [Finset.sup'_image, Finset.sup'_univ_eq_ciSup]
  exact he x

omit [FiniteDimensional ℝ E] in
theorem Bose.aff_chord {s t : Finset (AffineEnd E)} (hs : s.Nonempty) (ht : t.Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : E) :
    a * s.sup' hs (fun e => aff e x) + b * t.sup' ht (fun e => aff e x) =
      (s ×ˢ t).sup' (hs.product ht) (fun p => aff (a • p.1 + b • p.2) x) := by
  simp only [aff_add, aff_smul]
  apply le_antisymm
  · obtain ⟨e, he, he'⟩ := Finset.exists_mem_eq_sup' hs (fun e => aff e x)
    obtain ⟨d, hd, hd'⟩ := Finset.exists_mem_eq_sup' ht (fun e => aff e x)
    rw [he', hd']
    exact Finset.le_sup'_of_le (b := (e, d)) _ (Finset.mem_product.mpr ⟨he, hd⟩) le_rfl
  · refine Finset.sup'_le _ _ fun p hp => ?_
    obtain ⟨h, h'⟩ := Finset.mem_product.mp hp
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun e => aff e x) h) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun e => aff e x) h') hb)

/-- A PL chord is a finite max of affine chords minus a fixed finite max.
Useful for simultaneous masks along a chord, Paper VII W1 affine realization:
one can keep the clauses contributing to the fixed max (the 'denominator')
unchanged along the chord. Does not address any directional slope bounds. -/
theorem IsPL.exists_aff_chord {g : E → ℝ} (hf : IsPL f) (hg : IsPL g) :
    ∃ (s : Finset (AffineEnd E × AffineEnd E)) (hs : s.Nonempty)
      (t : Finset (AffineEnd E)) (ht : t.Nonempty),
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ x,
        a * f x + b * g x =
          s.sup' hs (fun p => Bose.aff (a • p.1 + b • p.2) x)
            - t.sup' ht (fun e => Bose.aff e x) := by
  obtain ⟨p, q, r, hp, hq, hr, rfl, rfl⟩ := hf.common hg
  obtain ⟨u, hu, hu'⟩ := hp.exists_finset_aff
  obtain ⟨v, hv, hv'⟩ := hq.exists_finset_aff
  obtain ⟨t, ht, ht'⟩ := hr.exists_finset_aff
  refine ⟨_, hu.product hv, _, ht, fun a b ha hb h x => ?_⟩
  rw [← aff_chord hu hv ha hb, ← hu', ← hv', ← ht',
    Pi.sub_apply, Pi.sub_apply, mul_sub, mul_sub, sub_add_sub_comm, ← add_mul, h, one_mul]

end

end OAI.NumberTheory.Langlands
