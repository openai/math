module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan.Cable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Kit

/-!
# Extracting the Tate sequence
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan

open Hodge Module CategoryTheory Filter Topology

variable {E : EC ℚ} {p : Nat.Primes} (C : E.Capstan p) (ℓ : Nat.Primes)

local notation "k" => ℚ_[ℓ]
local notation "V" => P4.MatRep.V (E.cof.atPrime p ℓ)
local notation "L" => signLine p C.χ ℓ
local notation "T" => CRep.tateTwist ℓ (signLine p C.χ ℓ) 1
local notation "I" => localInertia ℚ_[p]
local notation "ε" => tateChar ℚ_[p] ℓ ℚ_[ℓ] 1

public lemma seq :
    ∃ (i : T ⟶ V) (f : V ⟶ L),
      Function.Injective i.hom ∧ Function.Exact i.hom f.hom ∧ Function.Surjective f.hom ∧
      ∀ v, (∀ᶠ g : I in 𝓝 1, ∃ a : k, (V).ρ g v = a • v) → f.hom v = 0 := by
  obtain ⟨b,s,e,h,hs⟩ := C.basis ℓ
  let i : T ⟶ V := {
    hom := LinearMap.toSpanSingleton k _ (b 0)
    cont := LinearMap.continuous_of_finiteDimensional _
    comm g a := by
      change ((T).ρ g a : k) • b 0 = (V).ρ g ((a:k) • b 0)
      rw [map_smul,e,CRep.tateTwist_ρ,tateChar_one,signLine_ρ,smul_eq_mul]
      rw [← mul_assoc,mul_comm _ (C.χ g : k),smul_smul,mul_comm _ (a:k)]
      rfl
  }
  have sum (v) : b.coord 0 v • b 0 + b.coord 1 v • b 1 = v := by
    have q := b.sum_repr v; rw [Fin.sum_univ_two] at q; exact q
  have c00 : b.coord 0 (b 0) = 1 := by simp [Basis.coord]
  have c10 : b.coord 1 (b 0) = 0 := by simp [Basis.coord]
  have c01 : b.coord 0 (b 1) = 0 := by simp [Basis.coord]
  have c11 : b.coord 1 (b 1) = 1 := by simp [Basis.coord]
  have last (g) (v) : b.coord 1 ((V).ρ g v) = (C.χ g : k) * b.coord 1 v := by
    nth_rw 1 [← sum v]
    simp only [map_add,map_smul,e,h,c10,c11,smul_eq_mul]
    ring
  let f : V ⟶ L := {
    hom := b.coord 1
    cont := LinearMap.continuous_of_finiteDimensional _
    comm := last
  }
  refine ⟨i,f,smul_left_injective k (b.ne_zero 0),fun v => ⟨?_,?_⟩,?_,?_⟩
  · intro hv
    exact ⟨b.coord 0 v, by
      have q := sum v
      rw [show b.coord 1 v = 0 from hv,zero_smul,add_zero] at q
      exact q⟩
  · rintro ⟨a,rfl⟩
    change b.coord 1 ((a:k) • b 0) = 0
    rw [map_smul,c10,smul_zero]
  · intro a
    refine ⟨(a:k) • b 1, ?_⟩
    change b.coord 1 _ = _
    rw [map_smul,c11,smul_eq_mul,mul_one]
  · intro v hv
    change b.coord 1 v = 0
    by_contra ne
    apply hs (b.coord 0 v / b.coord 1 v)
    filter_upwards [hv] with g hg
    obtain ⟨a,ha⟩ := hg
    have e' := last g v
    rw [ha,map_smul,smul_eq_mul] at e'
    rw [mul_right_cancel₀ ne e'] at ha
    have h' := congrArg (b.coord 0) ha
    nth_rw 1 [← sum v] at h'
    simp only [map_add,map_smul,e,h,c00,c01,smul_eq_mul] at h'
    rw [← mul_div_assoc, ← sub_div, eq_div_iff ne]
    apply mul_left_cancel₀ (C.χ_ne ℓ g)
    linear_combination h'

/-- A cyclotomic eigenvector forces the twist to be trivial. -/
public lemma trivial_of_eigen {v : V} (hv : v ≠ 0)
    (he : ∀ᶠ g : I in 𝓝 1, (V).ρ g v = ε g • v)
    (g : GalAbs ℚ_[p]) (hg : (V).ρ g v = ε g • v) :
    C.χ g = 1 := by
  obtain ⟨i,f,hi,e,-,ns⟩ := C.seq ℓ
  obtain ⟨a,rfl⟩ := (e v).mp (ns v (he.mono fun _ h => ⟨_,h⟩))
  rw [← i.comm, ← map_smul, hi.eq_iff, CRep.tateTwist_ρ,signLine_ρ,smul_eq_mul,smul_eq_mul] at hg
  have h := mul_left_cancel₀ ((Group.isUnit g).map (ε)).ne_zero hg
  have na : (a:k) ≠ 0 := fun ha => hv ((congrArg _ ha).trans (map_zero _))
  exact_mod_cast (mul_left_eq_self₀.mp h).resolve_right na

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan
