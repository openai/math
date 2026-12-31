module

public import OAI.NumberTheory.Langlands.ED.WidthReal
public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.API

/-! Coordinates for positive width prices. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Matrix ED
open scoped ComplexOrder

variable {d : Type} [Fintype d] {G : Matrix d d ℂ}

/-- Real part of a complex Gram. -/
def realGram (G : Matrix d d ℂ) : Matrix d d ℝ :=
  of fun i j => (G i j).re

theorem realGram_dot (G : Matrix d d ℂ) (x y : d → ℝ) :
    x ⬝ᵥ realGram G *ᵥ y =
      (star (Complex.ofReal ∘ x) ⬝ᵥ G *ᵥ (Complex.ofReal ∘ y)).re := by
  simp [realGram, Function.comp_def, dotProduct, mulVec, Complex.mul_re, Complex.re_sum]

theorem realGram_psd (h : G.PosSemidef) : (realGram G).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simpa [realGram] using congrArg Complex.re (h.isHermitian.apply i j)
  intro x
  rw [star_trivial, realGram_dot]
  exact (h.dotProduct_mulVec_nonneg _).1

theorem realGram_rank (G : Matrix d d ℂ) : (realGram G).rank ≤ 2 * G.rank := by
  let p : (d → ℂ) →ₗ[ℝ] (d → ℝ) :=
    LinearMap.pi fun i => Complex.reLm.comp (LinearMap.proj i)
  unfold rank
  rw [← Complex.finrank_real_complex, Module.finrank_mul_finrank]
  have h := (G.mulVecLin.range.restrictScalars ℝ).finrank_map_le p
  refine (Submodule.finrank_mono ?_).trans h
  rintro _ ⟨x, rfl⟩
  refine ⟨_, (G.mulVecLin.mem_range_self (Complex.ofReal ∘ x)), ?_⟩
  funext i
  change (G *ᵥ (Complex.ofReal ∘ x) <| i).re = (realGram G *ᵥ x <| i)
  simp [mulVec, dotProduct, realGram, Complex.re_sum, Complex.mul_re]

def kform (G : Matrix d d ℂ) (u v : d → ℂ) : ℝ :=
  (star u ⬝ᵥ G *ᵥ v).re

theorem dot_adj (G : Matrix d d ℂ) (u v : d → ℂ) :
    star u ⬝ᵥ G *ᵥ v = star (star v ⬝ᵥ Gᴴ *ᵥ u) := by
  rw [Matrix.star_dotProduct, star_mulVec, ← dotProduct_mulVec]

theorem kform_psd (h : G.IsHermitian)
    (pos : ∀ u : d → GaussRat, let x := GaussRat.toComplex ∘ u; 0 ≤ kform G x x) :
    G.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨h, fun x => ⟨?_, ?_⟩⟩
  · refine GaussRat.denseRange_row.induction_on x ?_ pos
    exact isClosed_le continuous_const (by fun_prop)
  · have h' := dot_adj G x x
    rw [h] at h'
    simpa using (Complex.conj_eq_iff_im.mp h'.symm).symm

private theorem re_lin (f : ℂ →ₗ[ℝ] ℝ) : ∃ a : ℂ, ∀ z, f z = (a * z).re := by
  refine ⟨⟨f 1, -f Complex.I⟩, fun z => ?_⟩
  conv_lhs =>
    rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp [Complex.mul_re]; ring

/-- Hermitian representation for linear width prices. -/
theorem exists_kform (l : Width d →ₗ[ℚ] ℝ) :
    ∃ G : Matrix d d ℂ, G.IsHermitian ∧ ∀ u : d → GaussRat,
      l (Width.sq u) = kform G (GaussRat.toComplex ∘ u) (GaussRat.toComplex ∘ u) := by
  classical
  let ν := Width.extend l.toAddMonoidHom
  let p := ν.comp realPart
  choose g hg using fun i j : d => re_lin (p.comp (singleLinearMap ℝ i j))
  change ∀ i j z, p (single i j z) = _ at hg
  have same (W : Matrix d d ℂ) : p Wᴴ = p W := by
    apply congrArg ν
    apply Subtype.ext
    change (realPart (star W)).val = _
    rw [realPart_apply_coe, realPart_apply_coe, star_star, add_comm]
  refine ⟨of g, ?_, fun u => ?_⟩
  · ext i j
    apply Complex.ext
    · simpa [conjTranspose_single, hg] using same (single i j 1)
    · simpa [conjTranspose_single, hg, Complex.mul_re] using congrArg Neg.neg (same (single i j Complex.I))
  let x := GaussRat.toComplex ∘ u
  calc
    _ = ν (Width.sq x) := by
      rw [show Width.sq x = _ from (Width.complex_sq u).symm]
      unfold ν
      rw [Width.extend_complex]; rfl
    _ = p (Width.sq x).val := by rw [LinearMap.comp_apply, selfAdjoint.realPart_coe]
    _ = ∑ i, ∑ j, (g i j * (star (x i) * x j)).re := by
      simp only [← hg, ← map_sum]
      rw [sum_sum_single]
      rfl
    _ = kform _ x x := by
      simp [kform, dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, mul_left_comm]

theorem kform_symm (h : G.IsHermitian) (u v) : kform G u v = kform G v u := by
  unfold kform
  rw [dot_adj, h]
  simp

theorem kform_add_self (h : G.IsHermitian) (u v) :
    kform G (u+v) (u+v) = kform G u u + kform G v v + 2 * kform G u v := by
  rw [two_mul]
  conv_rhs => rhs; rhs; rw [kform_symm h]
  simp only [kform, mulVec_add, star_add, add_dotProduct, dotProduct_add, Complex.add_re]
  ring

/-- Nonnegative width increment. -/
def Gain (l : Width d →ₗ[ℚ] ℝ) : Prop :=
  ∀ x, 0 ≤ l (Width.sq x)

namespace Gain

variable {l : Width d →ₗ[ℚ] ℝ}

theorem rep (h : Gain l) : ∃ G : Matrix d d ℂ, G.PosSemidef ∧
    ∀ x, l (Width.sq x) = kform G (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x) := by
  obtain ⟨G, hG, e⟩ := exists_kform l
  exact ⟨G, kform_psd hG fun x => (h x).trans_eq (e x), e⟩

theorem ksmul (G : Matrix d d ℂ) (a : ℂ) (v) :
    kform G (a • v) (a • v) = ‖a‖ ^ 2 * kform G v v := by
  simp only [kform, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    ← mul_assoc]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]

theorem null_smul (h : Gain l) {x} (hx : l (Width.sq x) = 0) (a : GaussRat) :
    l (Width.sq (a • x)) = 0 := by
  obtain ⟨G, _, eq⟩ := h.rep
  rw [eq, show GaussRat.toComplex ∘ (a • x) =
      GaussRat.toComplex a • (GaussRat.toComplex ∘ x) from funext fun i => map_mul ..,
    ksmul, ← eq, hx, mul_zero]

private theorem line (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ a + 2 * (t * b)) : b = 0 := by
  by_contra hn
  specialize h ((-a/2 - 1) / b)
  rw [div_mul_cancel₀ _ hn] at h
  linarith

private theorem annihilate (h : G.PosSemidef) (u v) (hv : kform G v v = 0) :
    kform G u v = 0 := by
  apply line (kform G u u)
  intro t
  let b := (t : ℂ) • v
  have h' : 0 ≤ kform G (u+b) (u+b) :=
    (h.dotProduct_mulVec_nonneg _).1
  have e : kform G u b = t * kform G u v := by
    unfold b kform
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [kform_add_self h.isHermitian, e, show kform G b b = 0 by rw [ksmul,hv,mul_zero],add_zero] at h'
  exact h'

theorem add_null (h : Gain l) (u) {v} (hv : l (Width.sq v) = 0) :
    l (Width.sq (u+v)) = l (Width.sq u) := by
  obtain ⟨G,hG,eq⟩ := h.rep
  rw [eq] at hv
  rw [eq, show GaussRat.toComplex ∘ (u+v) =
      GaussRat.toComplex ∘ u + GaussRat.toComplex ∘ v from funext fun i => map_add ..,
    kform_add_self hG.isHermitian, annihilate hG (GaussRat.toComplex ∘ u) _ hv, hv, mul_zero,add_zero,add_zero,eq]

theorem null_sum {ι : Type} (h : Gain l) (f : ι → d → GaussRat) (s : Finset ι)
    (hs : ∀ i ∈ s, l (Width.sq (f i)) = 0) :
    l (Width.sq (∑ i ∈ s, f i)) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, h.add_null _ (ih fun j hj => hs _ (Finset.mem_insert_of_mem hj))]
      exact hs _ (Finset.mem_insert_self ..)

end Gain

open RankUpper

local notation "pair" => bothRow

/-- Width probes for the first and second column, and their polarization. -/
structure Chromatic (x y b : Width (d × Fin 2) →ₗ[ℚ] ℝ) : Prop where
  gain (r s : ℝ) : Gain (r ^ 2 • x + s ^ 2 • y + (2 * r * s) • b)
  first (v) : x (Width.sq (pair 0 v)) = 0
  second (v) : y (Width.sq (pair v 0)) = 0
  mixed (v) :
    let W := Width.sq (pair v (-v))
    x W + y W + 2 * b W = 0

namespace Chromatic

variable {x y b : Width (d × Fin 2) →ₗ[ℚ] ℝ}

theorem of_first (h : Chromatic x y b) (u v) :
    x (Width.sq (pair u v)) = x (Width.sq (pair u 0)) := by
  have hx : Gain x := by simpa using h.gain 1 0
  rw [show pair u v = pair u 0 + pair 0 v by
    funext i; simp [bothRow]; split <;> simp]
  exact hx.add_null _ (h.first v)

theorem of_second (h : Chromatic x y b) (u v) :
    y (Width.sq (pair u v)) = y (Width.sq (pair 0 v)) := by
  have hy : Gain y := by simpa using h.gain 0 1
  rw [show pair u v = pair 0 v + pair u 0 by
    funext i; simp [bothRow]; split <;> simp]
  exact hy.add_null _ (h.second u)

theorem plus (h : Chromatic x y b) (u v) :
    let W := Width.sq (pair u v)
    x W + y W + 2 * b W = x (Width.sq (pair (u+v) 0)) := by
  dsimp
  have hb (a : d → GaussRat) : b (Width.sq (pair a 0)) = 0 := by
    apply Gain.line (x (Width.sq (pair a 0)))
    intro t
    simpa [h.second,mul_assoc] using h.gain 1 t (pair a 0)
  let m := x + y + (2:ℝ) • b
  have hm : Gain m := by simpa [m] using h.gain 1 1
  rw [show pair u v = pair (u+v) 0 + pair (-v) (- -v) by funext i; simp [bothRow]; split <;> simp]
  change m _ = _
  rw [hm.add_null _ (show m (Width.sq _) = 0 from h.mixed _)]
  simp [m,h.second,hb]

theorem same (h : Chromatic x y b) (v) :
    y (Width.sq (pair 0 v)) = x (Width.sq (pair v 0)) := by
  have hb : b (Width.sq (pair 0 v)) = 0 := by
    apply Gain.line (y (Width.sq (pair 0 v)))
    intro t
    simpa [h.first,mul_assoc] using h.gain t 1 (pair 0 v)
  simpa [hb,h.first] using h.plus 0 v

theorem scores (h : Chromatic x y b) : ∃ G : Matrix d d ℂ, Scores x y b G := by
  classical
  let T : Matrix d (d × Fin 2) GaussRat :=
    of fun i j => if j.2 = 0 then (if i = j.1 then 1 else 0) else 0
  have hx : Gain x := by simpa using h.gain 1 0
  have hr : Gain (x.comp (Width.pullLinear ℚ T)) := by
    intro v
    rw [LinearMap.comp_apply, Width.pullLinear_apply,Width.sq_pull]
    exact hx _
  obtain ⟨G,hG,eq⟩ := hr.rep
  have eq' (u) : x (Width.sq (pair u 0)) =
      kform G (GaussRat.toComplex ∘ u) (GaussRat.toComplex ∘ u) := by
    have e : u ᵥ* T = pair u 0 := by
      funext i
      by_cases h : i.2 = 0 <;> simp [vecMul,dotProduct,T,h,bothRow]
    simpa only [LinearMap.comp_apply, Width.pullLinear_apply,Width.sq_pull,e] using eq u
  refine ⟨G,hG,fun u v => ?_⟩
  have e := h.plus u v
  dsimp only at *
  rw [h.of_first u v, h.of_second u v,h.same,eq',eq'] at e ⊢
  refine ⟨rfl,rfl,?_⟩
  rw [eq', show GaussRat.toComplex ∘ (u+v) =
      GaussRat.toComplex ∘ u + GaussRat.toComplex ∘ v from funext fun i => map_add ..,
    kform_add_self hG.isHermitian] at e
  unfold kform at e
  linarith only [e]

end Chromatic
