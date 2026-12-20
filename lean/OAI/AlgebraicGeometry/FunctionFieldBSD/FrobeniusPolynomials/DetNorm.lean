module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Tate
public import Mathlib.LinearAlgebra.Determinant
import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Primary
import all OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.DetSquare

/-!
# Tate determinant valuation bound

The length of any finite subgroup killed by an endomorphism is at
most the determinant valuation, provided ambient ℓ-divisibility.
-/

open OAI.NumberTheory.Transcendence Deep Function Module AddCommGroup
open Modularity.TateModule (torsion)

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tate
open Index

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]


private lemma lower [Finite B] (f : A →+ A) (i : B →+ A) (hi : Injective i)
    (hf : ∀ b, f (i b) = 0) (hd : Surjective (fun x : A => ℓ • x))
    (ht : Finite (torsion A ℓ))
    (hc : Finite (T A ℓ ⧸ (towerMap ℓ f).lim.range)) :
    len ℓ B ≤ len ℓ (T A ℓ ⧸ (towerMap ℓ f).lim.range) := by
  let u := towerMap ℓ f
  let n := padicValNat ℓ (Nat.card B)
  let π := (tower A ℓ).proj n
  have := finite_tower A ℓ ht n
  calc
    _ = len ℓ (primaryComponent B ℓ) := len_primary.symm
    _ ≤ len ℓ (u.f n).ker := by
      have hmem (x : primaryComponent B ℓ) : ℓ ^ n • i x = 0 := by
        rw [← map_nsmul,kill_len (n := n) le_rfl x.2,map_zero]
      let j : primaryComponent B ℓ →+ (u.f n).ker :=
        .mk' (fun x => ⟨⟨i x,hmem x⟩, show u.f n _ = 0 from Subtype.ext (hf x)⟩)
          (fun x y => Subtype.ext (Subtype.ext (map_add i _ _)))
      exact len_le_inj ℓ (f := j) fun _ _ e =>
        Subtype.ext (hi (congrArg (fun x : (u.f n).ker => x.1.1) e))
    _ = len ℓ (tower A ℓ n ⧸ (u.f n).range) :=
      add_right_cancel ((len_ker_add_range ..).symm.trans (len_subgroup ..))
    _ ≤ _ := by
      let q := QuotientAddGroup.map u.lim.range.toAddSubgroup (u.f n).range π.toAddMonoidHom
        (by rintro _ ⟨x,rfl⟩; exact ⟨π x,rfl⟩)
      have : Finite ((tower A ℓ).Lim ⧸ u.lim.range.toAddSubgroup) := hc
      refine len_le_surj ℓ (f := q) ?_
      intro y
      obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      obtain ⟨x,rfl⟩ := proj_surjective A ℓ hd n y
      exact ⟨QuotientAddGroup.mk x,rfl⟩


public theorem norm_det_le [Finite B] (f : A →+ A) (i : B →+ A) (hi : Injective i)
    (hf : ∀ b, f (i b) = 0) (hd : Surjective (fun x : A => ℓ • x))
    (ht : Finite (torsion A ℓ)) :
    ‖LinearMap.det (map ℓ f)‖ ≤ ‖(Nat.card B : ℚ_[ℓ])‖ := by
  let g := (towerMap ℓ f).lim
  have := finiteT A ℓ ht
  have := freeT A ℓ ht
  have det : LinearMap.det (map ℓ f) = ((LinearMap.det g : ℤ_[ℓ]) : ℚ_[ℓ]) :=
    g.det_baseChange (A := ℚ_[ℓ])
  rw [det]
  by_cases hz : LinearMap.det g = 0
  · simp [hz]
  have hinj : Injective g := by
    rwa [LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,LinearMap.ker_eq_bot] at hz
  rw [Padic.norm_eq_zpow_neg_valuation (by simpa using hz),
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast Nat.card_pos.ne'),
    PadicInt.valuation_coe,Padic.valuation_natCast]
  refine zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt.le)
    (neg_le_neg ?_)
  have card := (card_quot_det g hinj).trans (card_padQuot hz)
  have prime : ℓ.Prime := Fact.out
  have h := lower f i hi hf hd ht (Nat.finite_of_card_ne_zero (card.trans_ne
    (pow_ne_zero _ prime.ne_zero)))
  rwa [len,len,card,padicValNat.prime_pow] at h

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tate
