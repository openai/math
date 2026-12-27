module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Data
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan.Seq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Capstan: degree
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan

open Hodge Module CategoryTheory Filter Topology

variable {E : EC ℚ} {p : Nat.Primes} (C : E.Capstan p) (ℓ : Nat.Primes)

local notation "k" => ℚ_[ℓ]
local notation "V" => P4.MatRep.V (E.cof.atPrime p ℓ)
local notation "I" => localInertia ℚ_[p]
local notation "ε" => tateChar ℚ_[p] ℓ ℚ_[ℓ] 1

lemma dim (ne : ℓ ≠ p) : E.degree p = finrank k (inertiaSpace (V).ρ I) := by
  rw [degree, ← E.eulerCompatible.map_eulerQ, Polynomial.natDegree_map,
    ← Polynomial.natDegree_map (f := algebraMap ℚ k),
    E.eulerCompatible.map_eulerQ_atPrime ne (E.vpCofIso ℓ), LinearMap.charpoly_natDegree]

lemma unram_aux (ne : ℓ ≠ p) (hd : E.degree p = 1) (g : GalAbs ℚ_[p]) (hg : g ∈ I) :
    C.χ g = 1 := by
  have h : 0 < finrank k (inertiaSpace (V).ρ I) := by rw [← dim _ ne,hd]; decide
  have := finrank_pos_iff.mp h
  obtain ⟨v,hv⟩ := exists_ne (0 : inertiaSpace (V).ρ I)
  have he (g : GalAbs ℚ_[p]) (hg : g ∈ I) : (V).ρ g v = ε g • v.val := by
    have n : ‖(ℓ.val : ℚ_[p])‖ = 1 := by
      rw [Padic.norm_natCast_eq_one_iff, Nat.coprime_primes p.prop ℓ.prop]
      exact fun e => ne (Subtype.ext e.symm)
    rw [tateChar_one,cyc_localInertia n hg,Units.val_one,map_one,one_smul]
    exact v.prop ⟨_,hg⟩
  exact C.trivial_of_eigen ℓ (fun h => hv (Subtype.ext h)) (Eventually.of_forall fun g => he g g.prop)
    g (he g hg)

include C in
lemma bound (ne : ℓ ≠ p) : E.degree p ≤ 1 := by
  obtain ⟨i,f,hi,e,-,ns⟩ := C.seq ℓ
  have le : inertiaSpace (V).ρ I ≤ i.hom.range := by
    refine fun v hv => (e v).mp (ns v (Eventually.of_forall fun g => ⟨1,?_⟩))
    rw [one_smul]; exact hv g
  rw [dim _ ne]
  refine (Submodule.finrank_mono le).trans ?_
  rw [LinearMap.finrank_range_of_inj hi]
  exact (finrank_self k).le

include C in
public lemma degree_ne : E.degree p ≠ 2 := by
  obtain ⟨_,ne⟩ := exists_ne p
  exact ((bound C _ ne).trans_lt (by decide : 1 < 2)).ne

public lemma unram (hd : E.degree p = 1) (g : GalAbs ℚ_[p]) (hg : g ∈ I) :
    C.χ g = 1 := by
  obtain ⟨_,ne⟩ := exists_ne p
  exact unram_aux C _ ne hd g hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan
