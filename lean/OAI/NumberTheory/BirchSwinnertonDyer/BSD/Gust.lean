module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tame

/-!
# Inertia in modulus p, away from p
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
    {p : Nat.Primes}
    {T : Type} [Group T] [TopologicalSpace T] [DiscreteTopology T]
    (hp : (p.val : LocalRes F) ≠ 0)
    (f : localInertia F →* T)
    (hc : Continuous f)
    (he : ∀ g, f g ^ p.val = 1)

include hp hc he

private lemma its_tame : ∃ τ, ∀ g, f g ∈ Subgroup.zpowers (f τ) := by
  obtain ⟨t,ht,gen⟩ := exists_tame_generator (localInertia F) le_rfl (isClosed_localInertia F)
  let τ : localInertia F := ⟨t,ht⟩
  let S := (Subgroup.zpowers (f τ)).comap f
  have hS : IsClosed (S : Set (localInertia F)) := (isClosed_discrete (Subgroup.zpowers (f τ) : Set T)).preimage hc
  have hall : localInertia F ≤ S.map (localInertia F).subtype := by
    refine gen _ (hS.isCompact.image continuous_subtype_val).isClosed
      ⟨τ,Subgroup.mem_zpowers _,rfl⟩ ?_
    rintro g ⟨hg, hw⟩
    let σ : localInertia F := ⟨g,hg⟩
    refine ⟨σ,?_,rfl⟩
    suffices f σ = 1 from Subgroup.mem_comap.mpr (this ▸ one_mem _)
    have : (f ⁻¹' {1}) ∈ nhds (1 : localInertia F) :=
      (isOpen_discrete _ |>.preimage hc).mem_nhds (map_one f)
    rw [nhds_subtype_eq_comap] at this
    obtain ⟨U,hU,h⟩ := this
    obtain ⟨m,hm,hm'⟩ := exists_pow_wild hp hw hU
    have hm' : f (σ^m) = 1 := h hm'
    rw [map_pow] at hm'
    rw [Padic.norm_natCast_eq_one_iff] at hm
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hm
      (orderOf_dvd_of_pow_eq_one (he σ)) (orderOf_dvd_of_pow_eq_one hm'))
  refine ⟨τ, fun g => ?_⟩
  obtain ⟨x,hx,h⟩ := hall g.property
  rwa [← Subtype.ext (a1 := x) h]

lemma inertia_mod_factor (χ : localInertia F →* Multiplicative (ZMod p.val))
    (hcont : Continuous χ) (hn : ∃ g, χ g ≠ 1) (g : localInertia F) (hg : χ g = 1) :
    f g = 1 := by
  have hχ (x) : χ x ^ p.val = 1 := by
    simpa only [show Nat.card (Multiplicative (ZMod p.val)) = p.val from Nat.card_zmod _]
      using pow_card_eq_one' (x := χ x)
  obtain ⟨τ,hτ⟩ := its_tame hp (f.prod χ) (hc.prodMk hcont)
    (fun x => Prod.ext (he x) (hχ x))
  have cover (x) : ∃ i : ℤ, f τ ^ i = f x ∧ χ τ ^ i = χ x := by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (hτ x)
    exact ⟨i, congrArg Prod.fst hi, congrArg Prod.snd hi⟩
  have ht : χ τ ≠ 1 := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨i,-,hi⟩ := cover x
    exact fun h => hx (by rw [← hi, h, one_zpow])
  obtain ⟨i,hi,hi'⟩ := cover g
  rw [hg, ← orderOf_dvd_iff_zpow_eq_one, orderOf_eq_prime (hχ τ) ht] at hi'
  obtain ⟨k,rfl⟩ := hi'
  rw [← hi, zpow_mul, zpow_natCast, he, one_zpow]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
