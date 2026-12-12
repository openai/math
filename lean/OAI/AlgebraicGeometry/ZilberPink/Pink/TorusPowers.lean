module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalTori

/-!
# Power endomorphism of Gm
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp}

def power (n : ℕ) : gm.Char where
  hom := MonoidHom.mk' (fun x => x^n) (fun x y => (torus_gm.comm x y).mul_pow n)
  regular := regular_id.pow n
  gal σ x := by
    change gm.gal σ x ^ n = gm.gal σ (x^n)
    induction n with
    | zero => simp only [pow_zero,gal_one]
    | succ n ih => rw [pow_succ,pow_succ,gal_mul,ih]

lemma gm_root {n : ℕ} (hn : 0 < n) (t : ℂˣ) : ∃ u, u^n = t := by
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (t : ℂ) hn
  have hz : z ≠ 0 := fun e => t.ne_zero (by rw [← h,e,zero_pow hn.ne'])
  exact ⟨Units.mk0 z hz,Units.ext h⟩

lemma surj_power {n} (hn : 0 < n) : Function.Surjective (power n) := by
  intro y
  obtain ⟨t,ht⟩ := gm_root hn (scalar y)
  exact ⟨scalar.symm t,show scalar.symm t ^ n = y by rw [← map_pow,ht,MulEquiv.symm_apply_apply]⟩

lemma finite_gm_root {n : ℕ} (hn : 0 < n) : {x : gm | x^n = 1}.Finite := by
  change Finite (power n).hom.ker
  rw [← (power n).inj_d_iff]
  exact (LinearMap.injective_iff_surjective (f := (power n).d.toLinearMap)).mpr
    ((power n).surj_d (surj_power hn))

lemma Hom.char_factor (f : G.Hom H) (hf : Function.Surjective f)
    (hfin : Finite f.hom.ker) (χ : G.Char) :
    ∃ (n : ℕ) (ψ : H.Char), 0 < n ∧ ∀ x, χ x ^ n = ψ (f x) := by
  let n := Nat.card f.hom.ker
  have h : ∀ x, f x = 1 → (power n).comp χ x = 1 := by
    intro x hx
    have e : (⟨x,hx⟩ : f.hom.ker)^n = 1 := pow_card_eq_one'
    change χ x ^ n = 1
    rw [← map_pow,show x^n = 1 from congrArg Subtype.val e,map_one]
  obtain ⟨ψ,hψ⟩ := f.factor hf _ h
  exact ⟨n,ψ,Nat.card_pos,fun x => (hψ x).symm⟩
