module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Margins.Margins
public import OAI.NumberTheory.BirchSwinnertonDyer.Exhibit

/-!
# Roots of unity, the real quadratic field and cyclotomic point
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin

open BSDSpec.Quintic.Margins IntermediateField
open Fiber.Point

def w (x : ℂ) := x^4+x^3-2*x^2-3*x+1
abbrev β := beta 0
def delta := (ξ-ξ⁻¹) * w β

lemma delta_sq : delta^2 = -11 := by
  have e : ξ ≠ 0 := by rw [ξ_exp]; exact Complex.exp_ne_zero _
  rw [delta,mul_pow, show (ξ-ξ⁻¹)^2 = β^2 - 4 by rw [β,beta_zero]; field_simp; ring]
  have h : T β = 0 := T_beta
  unfold T at h
  unfold w
  linear_combination (β^5+β^4-4*β^3-7*β^2+3*β+7)*h

lemma delta_ne : delta ≠ 0 := by intro h; have := delta_sq; rw [h] at this; norm_num at this

lemma w_ne : w β ≠ 0 := right_ne_zero_of_mul delta_ne

lemma cyclotomic :
    b β / 2 = (ξ-ξ⁻¹) / (2 * delta) * (β+1)^2 * (β^2+β-1) := by
  have h : T β = 0 := T_beta
  unfold T at h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_div_iff (by norm_num) (mul_ne_zero (by norm_num) delta_ne)]
  unfold delta b bnum w
  linear_combination (2 * (ξ-ξ⁻¹)/11 * (6*β^3+16*β^2+14*β+2))*h

def t := Complex.exp (2 * Real.pi * Complex.I / 44)
def r0 := -Complex.I * delta
def root : L := ⟨_,mem_adjoin_simple_self _ _⟩

lemma t4 : t^4 = ξ := by
  rw [ξ_exp,t,← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma t3 : t = -Complex.I * ξ^3 := by
  rw [ξ_exp,t,← Complex.exp_nat_mul]
  have : -Complex.I = Complex.exp (-(Real.pi/2 * Complex.I)) := by
    rw [Complex.exp_neg,Complex.exp_pi_div_two_mul_I,Complex.inv_I]
  rw [this,←Complex.exp_add]
  congr 1; push_cast; ring

lemma trac : (t+t⁻¹)*w β = r0 * (β^2-1) := by
  have e : ξ ≠ 0 := by rw [ξ_exp]; exact Complex.exp_ne_zero _
  rw [r0,delta,t3,β,beta_zero,mul_inv,inv_neg,Complex.inv_I]
  field_simp
  ring

lemma trac_membership (J : IntermediateField ℚ ℂ) (hj : β ∈ J) :
    t+t⁻¹ ∈ J ↔ (root : ℂ) ∈ J := by
  have h : r0^2 = (root:ℂ)^2 := by
    rw [r0,mul_pow,delta_sq,neg_sq,Complex.I_sq]
    change _ = (Real.sqrt 11 : ℂ)^2
    norm_cast
    norm_num
  have eq : (root:ℂ) ∈ J ↔ r0 ∈ J := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e <;> simp [e]
  have nw : β^2-1 ≠ 0 := by
    intro hz
    have he : T β = 0 := T_beta
    unfold T at he
    apply one_ne_zero (α := ℂ)
    linear_combination (β^3+β^2-3*β-2) * hz - he
  have pj : β^2-1 ∈ J := sub_mem (pow_mem hj _) J.one_mem
  have wj : w β ∈ J := by
    unfold w
    repeat' first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply pow_mem
                   | apply ofNat_mem | apply one_mem
  rw [eq]
  constructor
  · intro h
    rw [←(div_eq_iff nw).mpr trac]
    exact J.div_mem (mul_mem h wj) pj
  · intro h
    rw [←(div_eq_iff w_ne).mpr trac.symm]
    exact J.div_mem (mul_mem h pj) wj

lemma compositum : H ⊔ L = real44 := by
  apply le_antisymm
  · have hj : t+t⁻¹ ∈ real44 := mem_adjoin_simple_self ℚ _
    have hj' : β ∈ real44 := by
      have e : β = ((t+t⁻¹)^2-2)^2-2 := by
        have nt : t ≠ 0 := Complex.exp_ne_zero _
        rw [β, beta_zero, ←t4]
        field_simp; ring
      rw [e]
      exact sub_mem (pow_mem (sub_mem (pow_mem hj _) (ofNat_mem _ _)) _) (ofNat_mem _ _)
    exact sup_le (adjoin_simple_le_iff.mpr hj')
      (adjoin_simple_le_iff.mpr ((trac_membership _ hj').mp hj))
  · exact adjoin_simple_le_iff.mpr ((trac_membership _
      (le_sup_left (a := H) (b := L) (beta_mem ℚ 0))).mpr
        (le_sup_right (a := H) (b := L) root.property))

lemma cyclo (c : Fiber.Chart (Fiber.Ω ℚ)) :
    ∃ (s : ℂ) (y₀ : H),
      let ζ₁₁ := Complex.exp (2 * Real.pi * Complex.I / 11)
      let t₀ := c.emb fieldData.b
      s^2 = -11 ∧
      (y₀ : ℂ) = (ζ₁₁-ζ₁₁⁻¹) / (2*s) * (β+1)^2 * (β^2+β-1) ∧
      BSDSpec.Quintic.Coord Fiber.shape (Fiber.Point.S.S c 0) (4 * t₀ * (t₀ + 2)) (8 * c.u * c.emb y₀) := by
  rw [← ξ_exp]
  refine ⟨delta, b fieldData.b / 2, delta_sq, cyclotomic, ?_⟩
  let t₀ := c.emb fieldData.b
  rw [show 4 * c.emb fieldData.b * _ = -4 * a t₀ by unfold a t₀; ring,
    show 8 * c.u * _ = 4 * c.u * b t₀ by simp [b,bnum,t₀,map_ofNat]; ring]
  rw [S_eq]; exact Fiber.coord_pt _

lemma degree : Module.finrank ℚ L = 2 := by
  classical
  let a := BSDSpec.Quintic.Theta.unitVector
  have ne : ¬ ∀ i, 2 ∣ a i - a 0 := by
    intro h; specialize h 1; simp [a,BSDSpec.Quintic.Theta.unitVector] at h
  have eq : BSDSpec.Quintic.solution H (0,a) = L := by simp [BSDSpec.Quintic.solution,ne]
  let c : Fiber.Chart (Fiber.Ω ℚ) := Classical.ofNonempty
  have p := (Fiber.optimal c).period (0,a)
  rw [eq] at p
  simp_rw [← map_nsmul,(Fiber.exhibit c).boundary] at p
  have h2 := (p 2).mp ⟨by simp,fun i => ⟨a i - a 0,by simp [two_mul]; omega⟩⟩
  have h1 : ¬ Module.finrank ℚ L ∣ 1 := by rw [←p,one_smul]; exact fun h => ne h.2
  rcases (Nat.dvd_prime (by decide)).mp h2 with h|h
  · exact (h1 (dvd_of_eq h)).elim
  · exact h

local instance quad : Algebra.IsQuadraticExtension ℚ L := ⟨degree⟩
local instance field : NumberField L := {}

def key : Gal(L/ℚ) ≃* Multiplicative (ZMod 2) :=
  mulEquivOfPrimeCardEq ((IsGalois.card_aut_eq_finrank ..).trans degree)
    (by rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card])

def τ := key.symm (Multiplicative.ofAdd 1)

variable {K : Type} [Field K] [CharZero K]

lemma root_ext {i j : L →ₐ[ℚ] K} (h : i root = j root) : i = j :=
  adjoin_algHom_ext ℚ (by rintro _ rfl; exact h)

lemma root_sq : root^2 = 11 := by
  apply Subtype.ext
  change (Real.sqrt 11 : ℂ)^2 = 11
  norm_cast; norm_num

lemma τ_root : τ root = -root := by
  have e : (τ root)^2 = root^2 := by rw [←map_pow,root_sq,map_ofNat]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left fun h => ?_
  have hc := DFunLike.congr_fun (root_ext (i := τ.toAlgHom) (j := .id ℚ L) h)
  have eq : τ = 1 := AlgEquiv.ext hc
  have := congrArg key eq
  rw [τ,key.apply_symm_apply,map_one key] at this
  exact one_ne_zero (α := ZMod 2) this

def mirror (i : L →ₐ[ℚ] K) := i.comp τ.toAlgHom

lemma mirror_root (i : L →ₐ[ℚ] K) : mirror i root = -i root :=
  (congrArg i τ_root).trans (map_neg ..)

lemma emb_sq (i : L →ₐ[ℚ] K) : (i root)^2 = 11 := by rw [←map_pow,root_sq,map_ofNat]

lemma oriented [IsAlgClosed K] (u : K) (hu : u^2 = 11) : ∃ i : L →ₐ[ℚ] K, i root = u := by
  let i : L →ₐ[ℚ] K := IsAlgClosed.lift
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans (emb_sq i).symm) with h|h
  · exact ⟨_,h.symm⟩
  · exact ⟨_, (mirror_root i).trans h.symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin
