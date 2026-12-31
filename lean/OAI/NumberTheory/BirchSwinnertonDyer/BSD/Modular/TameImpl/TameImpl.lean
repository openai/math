module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue

/-!
# Wild and tame facts: proofs
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular


namespace TameImpl
open Filter Topology
variable (q : Nat.Primes)

lemma Wq_le : Wq q ≤ Iq q := localWild_le_inertia _

lemma Wq_normal : (Wq q).Normal := inferInstance

lemma exists_isTameGen : ∃ τ : Gq q, IsTameGen τ := by
  obtain ⟨τ,hτ,h⟩ := exists_tame_generator (Iq q) le_rfl (isClosed_localInertia _)
  exact ⟨τ,hτ,fun S hS m hw => h S hS m (inf_le_right.trans hw)⟩

variable {q}

lemma Fq_conj {σ : Gq q} (hσ : σ ∈ Iq q) :
    (σ ^ q.1)⁻¹ * (Fq q * σ * (Fq q)⁻¹) ∈ Wq q := by
  simpa only [card_localRes_padic] using frob_mul_mod_wild hσ


lemma Wq_tendsto {σ : Gq q} (hσ : σ ∈ Wq q) :
    Tendsto (fun n : ℕ => σ ^ (q.1 ^ n)) atTop (𝓝 1) := by
  intro s hs
  obtain ⟨L,hL⟩ := GalAbs.exists_quotient_ker_subset hs
  let φ := GalAbs.quotient L.val
  have h {p : ℕ} (hp : p.Prime) (hd : p ∣ orderOf (φ σ)) : p = q.1 := by
    by_contra hne
    have := charP_localRes ℚ_[q] q.1
    have hp0 : (p : LocalRes ℚ_[q]) ≠ 0 := fun h =>
      hne (((Nat.prime_dvd_prime_iff_eq q.2 hp).mp
        ((CharP.cast_eq_zero_iff _ q.1 _).mp h)).symm)
    obtain ⟨m,hm,hm'⟩ := exists_pow_wild (ℓ := ⟨p,hp⟩) hp0 hσ
      ((GalAbs.quotient_openKer L.val).mem_nhds (φ.ker.one_mem))
    change φ (σ ^ m) = 1 at hm'
    rw [map_pow] at hm'
    have : Fact p.Prime := ⟨hp⟩
    change ‖(m : ℚ_[p])‖ = _ at hm
    rw [Padic.norm_natCast_eq_one_iff,hp.coprime_iff_not_dvd] at hm
    exact hm (hd.trans (orderOf_dvd_of_pow_eq_one hm'))
  have he := Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos _).ne' h
  rw [Filter.mem_map]
  refine mem_of_superset (eventually_ge_atTop (orderOf (φ σ)).primeFactorsList.length) ?_
  intro n hn
  apply hL
  change φ (σ ^ (q.1 ^ n)) = 1
  rw [map_pow,← orderOf_dvd_iff_pow_eq_one,he]
  exact pow_dvd_pow _ hn

variable (q)
private lemma closed_inf {G ι : Type*} [Group G] [TopologicalSpace G] (s : ι → Subgroup G)
    (h : ∀ i, IsClosed (s i : Set G)) :
    IsClosed ((⨅ i, s i : Subgroup G) : Set G) := by
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter h

private lemma closed_comap {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] [Finite H] [T1Space H]
    (f : G →ₜ* H) (s : Subgroup H) :
    IsClosed (s.comap f.toMonoidHom : Set G) :=
  (Set.toFinite (s : Set H)).isClosed.preimage f.continuous

open scoped LocalNorm in
private lemma localWild_closed (F : Type*) [NontriviallyNormedField F] [LocalFld F] :
    IsClosed (localWild F : Set (GalAbs F)) :=
  closed_inf _ (fun L => closed_comap (GalAbs.quotient L.val) (localLower F L 1))

lemma Wq_closed : IsClosed (Wq q : Set (Gq q)) :=
  localWild_closed ℚ_[q]

end TameImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
