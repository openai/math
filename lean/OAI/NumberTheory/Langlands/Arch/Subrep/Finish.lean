module

import OAI.NumberTheory.Langlands.Arch.Subrep.Borel
public import OAI.NumberTheory.Langlands.Adjunction
public import OAI.RepresentationTheory.Langlands.PrincipalDense.Dense
public import OAI.NumberTheory.Langlands.ArchAdmissibility
import OAI.NumberTheory.Langlands.Arch.Subrep.Algebraic
import OAI.NumberTheory.Langlands.Arch.Subrep.NoFlat
import OAI.NumberTheory.Langlands.Arch.Subrep.Eig
import OAI.NumberTheory.Langlands.RCLike
import OAI.NumberTheory.Langlands.MGL.BorelDelta
import OAI.NumberTheory.Langlands.BasicTop

/-!
# Borel eigenfunctional to principal quotient
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open RepresentationTheory.Langlands

open scoped ComplexConjugate
open Matrix

variable {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
  (π : HilbRep (MGL n K))

variable {π}

lemma root_sum (T : π.Smooth →L[ℂ] ℂ)
    (hr : ∀ i j (hji : j < i) (x : K) v, T (π.sρ (MGL.root hji.ne' x) v) = T v)
    (u : Mat n K) (s : Finset (Fin n × Fin n)) (hs : ∀ p ∈ s, p.2 < p.1) :
    ∃ g : MGL n K, g.val = 1 + ∑ p ∈ s, single p.1 p.2 (u p.1 p.2) ∧
      ∀ v, T (π.sρ g v) = T v := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨1, by simp, fun v ↦ by simp⟩
    obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image s Prod.fst hne
    have hlt := hs p hp
    obtain ⟨g,hg,h⟩ := ih _ (Finset.erase_ssubset hp)
      (fun q hq ↦ hs q (Finset.mem_of_mem_erase hq))
    refine ⟨MGL.root hlt.ne' (u p.1 p.2) * g, ?_, fun v ↦ ?_⟩
    · rw [Units.val_mul, MGL.val_root, hg, transvection, add_mul, one_mul,
        mul_add, mul_one, Finset.mul_sum, Finset.sum_eq_zero (f := fun q ↦ _ * _)]

      · rw [add_zero, add_assoc, Finset.sum_erase_add _ _ hp]
      · intro q hq
        apply single_mul_single_of_ne
        exact (hlt.trans_le (hmin q (Finset.mem_of_mem_erase hq))).ne
    · rw [map_mul]
      exact (hr _ _ hlt _ (π.sρ g v)).trans (h v)

local notation "s" => Blocks.ones n

lemma lower_diag (T : π.Smooth →L[ℂ] ℂ)
    (hr : ∀ i j (hji : j < i) (x : K) v, T (π.sρ (MGL.root hji.ne' x) v) = T v)
    (p : (s).lower K) (v) :
    T (π.sρ p v) = T (π.sρ (MGL.diag (fun i ↦ MGL.det ((s).lowerProj p i))) v) := by
  let d (i) := MGL.det ((s).lowerProj p i)
  have hd (i) : (d i).val = p.val.val i i := by
    change ((s).lowerProj p i).val.det = _
    rw [Matrix.det_fin_one, Blocks.lowerProj_apply, Blocks.coord_ones]
  let u : MGL n K := p.val * MGL.diag (d⁻¹)
  let X := u.val - 1
  have hX (i j) (hle : i ≤ j) : X i j = 0 := by
    simp only [X,u,Units.val_mul,MGL.val_diag,Matrix.sub_apply,mul_diagonal,
      Pi.inv_apply,one_apply]
    rcases hle.eq_or_lt with rfl|hlt
    · rw [← hd]; simp
    · have hl := ((s).mem_lower_iff_transpose).mp p.property
      rw [Blocks.mem_parabolic] at hl
      have : p.val.val i j = 0 := hl (by simpa [Blocks.idx_ones] using hlt)
      simp [this,hlt.ne]
  let L := Finset.univ.filter (fun q : Fin n × Fin n ↦ q.2 < q.1)
  obtain ⟨g,hg,h⟩ := root_sum T hr X L (fun q hq ↦ (Finset.mem_filter.mp hq).2)
  have he : g = u := by
    apply Units.ext
    erw [hg, Finset.sum_subset (Finset.subset_univ L), Fintype.sum_prod_type,
        ← matrix_eq_sum_single]
    · exact add_sub_cancel 1 _
    · rintro ⟨i,j⟩ _ hn
      have hle : i ≤ j := by simpa [L] using hn
      simp [hX i j hle]
  have hp : p.val = g * MGL.diag d := by simp [he,u]
  rw [hp, map_mul]
  exact h _

/-- Corrected diagonal eigencharacter. -/
lemma diag_char (T : π.Smooth →L[ℂ] ℂ) (hne : T ≠ 0)
    (he : ∀ d : Fin n → Kˣ, ∃ z, ∀ v, T (π.sρ (MGL.diag d) v) = z * T v) :
    ∃ χ : (Fin n → Kˣ) →ₜ* ℂˣ, ∀ d v,
      (χ d : ℂ) * T v = (√(MGL.borelDelta d) : ℝ) * T (π.sρ (MGL.diag d) v) := by
  choose z hz using he
  obtain ⟨w,hw⟩ : ∃ w, T w ≠ 0 := by
    by_contra! h; exact hne (ContinuousLinearMap.ext h)
  have hmul (d d') : z (d*d') = z d * z d' := by
    apply mul_right_cancel₀ hw
    rw [mul_assoc, ← hz, ← hz, ← hz, map_mul, map_mul]
    rfl

  have h1 : z 1 = 1 := by apply mul_right_cancel₀ hw; rw [← hz]; simp
  have hc : Continuous z := by
    have hh : z = (fun d ↦ T (π.sρ (MGL.diag d) w) / T w) := by
      funext d; rw [hz,mul_div_cancel_right₀ _ hw]
    rw [hh]
    exact (T.continuous.comp ((π.continuous_sρ w).comp MGL.continuous_diag)).div_const _
  let χ : (Fin n → Kˣ) →* ℂ :=
    { toFun := fun d ↦ (√(MGL.borelDelta d) : ℝ) * z d
      map_one' := by simp [h1]
      map_mul' := fun d d' ↦ by
        rw [map_mul, Real.sqrt_mul (MGL.borelDelta_pos _).le, Complex.ofReal_mul, hmul]
        ring }
  refine ⟨⟨χ.toHomUnits, Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    ((Complex.continuous_ofReal.comp MGL.continuous_borelDelta.sqrt).mul hc)⟩,
    fun d v ↦ ?_⟩
  rw [hz, ← mul_assoc]; rfl

def localize (χ : (Fin n → Kˣ) →ₜ* ℂˣ) (i : Fin n) : LocalChar K where
  toFun x := χ (Pi.mulSingle i x)
  map_one' := by simp
  map_mul' _ _ := by rw [Pi.mulSingle_mul, map_mul]
  continuous_toFun := χ.continuous.comp (continuous_mulSingle (A := fun _ ↦ Kˣ) i)

omit [LocalFld K] [IsArch K] in
lemma localize_prod (χ : (Fin n → Kˣ) →ₜ* ℂˣ) (d : Fin n → Kˣ) :
    ∏ i, localize χ i (d i) = χ d := by
  change ∏ i, χ (Pi.mulSingle i (d i)) = _
  rw [← map_prod]
  congr 1
  funext i; simp [Finset.prod_apply, Pi.mulSingle_apply]


def adj (χ : (Fin n → Kˣ) →ₜ* ℂˣ) : (Fin n → Kˣ) →ₜ* ℂˣ where
  toFun d := (star (χ d))⁻¹
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, star_mul, _root_.mul_inv_rev]
  continuous_toFun := χ.continuous.star.inv

omit [LocalFld K] [IsArch K] in
lemma adj_ok (χ : (Fin n → Kˣ) →ₜ* ℂˣ) (d) :
    conj (χ d : ℂ) * (adj χ d : ℂ) = 1 :=
  Units.mul_inv (star (χ d))


omit [LocalFld K] [IsArch K] in
lemma levi_loc (χ : (Fin n → Kˣ) →ₜ* ℂˣ) (m : Fin n → MGL 1 K) :
    (s).leviChar (localize χ) m = χ (fun i ↦ MGL.det (m i)) :=
  localize_prod χ _

theorem dense_of_borel [HasArchAdjunction] (hu : π.Unitary) (hi : π.Irred)
    (he : BorelEigen π) :
    ∃ χ, (principal χ).SmoothTo π := by
  obtain ⟨T,hne,hr,h⟩ := he
  obtain ⟨χ,hχ⟩ := diag_char T hne h
  refine ⟨localize (adj χ), (s).lowerAdjunction K hu hi HilbRep.trivial_unitary
    ((s).leviChar (localize χ)) ((s).leviChar (localize (adj χ))) (fun m ↦ ?_) T hne
    (fun p v ↦ ?_)⟩
  · rw [levi_loc, levi_loc]; exact adj_ok _ _
  · rw [Blocks.lowerSpec_emb, Blocks.lowerSpec_proj, Blocks.lowerSpec_half]
    change T (π.sρ p.val v) = (_ : ℂ) * ((_ : ℂ) * T v)
    rw [lower_diag T hr, levi_loc, hχ, MGL.borelDelta_det, Complex.ofReal_inv]
    exact (inv_mul_cancel_left₀ (by
      exact_mod_cast (Real.sqrt_pos.mpr ((s).delta_pos _)).ne') _).symm


public theorem main [HasArchAdjunction] [HasArchAdmissibility] : PrincipalDense := by
  refine ⟨?_⟩
  intro F _ _ _ m σ hu hi
  let := archRCLike F
  have ha := algebraic hi (HasArchAdmissibility.admissible hu hi)
  have hn := noFlat hu (tail ha (seed hi))
  exact dense_of_borel hu hi (borelEigen (eig hu ha hn))

end OAI.NumberTheory.Langlands.Arch.Subrep
