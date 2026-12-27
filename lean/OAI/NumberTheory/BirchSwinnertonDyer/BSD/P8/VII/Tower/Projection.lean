module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Tower.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.ComparatorDensity
public import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The compositum and the density calculation
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

namespace Tower

open BSDSpec.P8.VII Filter Equiv Perm Classical

abbrev Leaves := Branch (AlgebraicClosure ℚ)
abbrev Target := Perm Leaves × (ZMod 8)ˣ

def two : Nat.Primes := ⟨2,Nat.prime_two⟩

theorem five_cycle {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    {σ : Perm (Branch L)} (h : orderOf σ = 5) :
    σ.IsCycle ∧ σ.support = Finset.univ := by
  have hc : σ.IsCycle :=
    isCycle_of_prime_order' (by rw [h]; decide) (by rw [h, Branch.card]; decide)
  exact ⟨hc, Finset.eq_univ_of_card _ (by rw [← hc.orderOf, h, Branch.card])⟩

theorem perm_surj : Function.Surjective (perm ℚ) := by
  have h := (order_arith two (by decide)).mpr mod_two
  obtain ⟨σ, _, hσ⟩ := exists_swap
  have hclos := closure_prime_cycle_swap (by rw [Branch.card]; decide)
    (five_cycle h).1 (five_cycle h).2 hσ
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hclos, Subgroup.closure_le]
  rintro _ (rfl | h)
  · exact ⟨_,rfl⟩
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨_,rfl⟩

open BSD.Common

def pair : GalAbs ℚ →* Target := (perm ℚ).prod (cycMod ℚ 8)

lemma lift_first (τ : Perm Leaves) :
    ∃ g : GalAbs ℚ, perm ℚ g = τ ∧ cycMod ℚ 8 g = 1 := by
  obtain ⟨σ,hσ,hs⟩ := exists_swap
  have trivial : cycMod ℚ 8 σ = 1 :=
    cycMod_inertia (ratPlace special) (by change ¬2297 ∣ 8; decide) hσ
  induction τ using swap_induction_on with
  | one => exact ⟨1,map_one _,map_one _⟩
  | swap_mul τ a b hab ih =>
    have hc : IsConj (perm ℚ σ) (swap a b) := by
      have ht : (swap a b).IsSwap := ⟨a,b,hab,rfl⟩
      rw [isConj_iff_cycleType_eq, hs.isCycle.cycleType, ht.isCycle.cycleType,
        card_support_eq_two.mpr hs, card_support_eq_two.mpr ht]
    obtain ⟨u,hu⟩ := isConj_iff.mp hc
    obtain ⟨g,rfl⟩ := perm_surj u
    obtain ⟨k,hk,hk'⟩ := ih
    refine ⟨g*σ*g⁻¹*k, ?_, ?_⟩
    · rw [map_mul, map_mul, map_mul, map_inv, hk, hu]
    · rw [map_mul, map_mul, map_mul, map_inv, trivial, hk', mul_one, mul_one, mul_inv_cancel]

lemma pair_surj : Function.Surjective pair := by
  rintro ⟨τ,u⟩
  have ran : (ratPlace two).inertia.map (cycMod ℚ 8) = ⊤ :=
    inertia_cycMod_prime_pow (ratPlace two) 3
  obtain ⟨σ,_,hσ⟩ : u ∈ (ratPlace two).inertia.map (cycMod ℚ 8) := ran ▸ trivial
  obtain ⟨g,hg,hg'⟩ := lift_first (τ * (perm _ σ)⁻¹)
  refine ⟨g*σ, Prod.ext ?_ ?_⟩
  · change perm _ (g*σ) = τ
    rw [map_mul,hg,inv_mul_cancel_right]
  · change cycMod ℚ 8 (g*σ) = u
    rw [map_mul,hg',one_mul,hσ]

def good : Set Target := {x | orderOf x.1 = 5 ∧ x.2 = 1}

lemma card_good : good.ncard = 24 := by
  let s : Finset (Perm Leaves) := {g | g.cycleType = {5}}
  have e : good = (s : Set (Perm Leaves)) ×ˢ {1} := by
    have key (g : Perm Leaves) : orderOf g = 5 ↔ g.cycleType = {5} := by
      constructor
      · intro h
        obtain ⟨hc,-⟩ := five_cycle h
        rw [hc.cycleType, ← hc.orderOf, h]
      · intro h
        rw [← lcm_cycleType, h]; simp
    ext x
    simp [good,s,key]
  rw [e, Set.ncard_prod, Set.ncard_singleton, mul_one, Set.ncard_coe_finset]
  unfold s
  rw [card_of_cycleType_singleton (by decide) (by rw [Branch.card]), Branch.card, Nat.choose_self]
  rfl

lemma card_target : Nat.card Target = 480 := by
  unfold Target
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm, Branch.card,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

open scoped Topology

lemma continuous_pair [TopologicalSpace Target] : Continuous pair := by
  have h : ∀ᶠ g in 𝓝 1, pair g = 1 := by
    have hfst : ∀ᶠ g : GalAbs ℚ in 𝓝 1, ∀ b : Leaves, g b.x = b.x :=
      eventually_all.mpr fun b => gal_eventually_one b.x
    filter_upwards [hfst, (cycMod_open_ker ℚ 8).mem_nhds ((cycMod ℚ 8).ker.one_mem)]
      with g hg he
    exact Prod.ext (Equiv.ext fun b => Branch.ext (hg b)) he
  refine continuous_iff_continuousAt.mpr fun g => tendsto_nhds_of_eventually_eq ?_
  have ht : Tendsto (fun u => u * g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (show Tendsto (fun u => u) (𝓝 g) _ from tendsto_id).mul_const g⁻¹
  filter_upwards [ht.eventually h] with u hu
  rwa [map_mul,map_inv,mul_inv_eq_one] at hu

lemma conj_mem (x y : Target) : x*y*x⁻¹ ∈ good ↔ y ∈ good := by
  have h : IsConj y.1 (x.1*y.1*x.1⁻¹) := isConj_iff.mpr ⟨_,rfl⟩
  change orderOf (x.1*y.1*x.1⁻¹) = 5 ∧ x.2*y.2*x.2⁻¹ = 1 ↔ orderOf y.1 = 5 ∧ y.2 = 1
  rw [mul_comm x.2, mul_inv_cancel_right, ← lcm_cycleType, ← lcm_cycleType y.1,
    ← isConj_iff_cycleType_eq.mp h]

lemma event : ∀ᶠ p in cofinite, ∀ g : GalAbs ℚ,
    pair (g * (ratPlace p).arithFrob * g⁻¹) ∈ good ↔ p ∈ spots := by
  filter_upwards [eventually_cofinite_ne two, eventually_cofinite_ne special] with p h2 hp g
  have hnd : ¬ p.val ∣ 8 := fun h =>
    h2 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp
      (p.prop.dvd_of_dvd_pow (show p.val ∣ 2^3 from h))))
  rw [map_mul, map_mul, map_inv, conj_mem]
  change orderOf (perm _ _) = 5 ∧ cycMod _ _ _ = 1 ↔ p.val % 8 = 1 ∧ _
  have : Fact (1 < 8) := ⟨by decide⟩
  rw [order_arith p (fun e => hp (Subtype.ext e)), Units.ext_iff, Units.val_one,
    cycMod_arithFrob (ratPlace p) hnd, ← (ZMod.val_injective 8).eq_iff, ZMod.val_natCast, ZMod.val_one]
  exact and_comm

open MeasureTheory BSDSpec

theorem density : HasPrimeDensity spots (1/20) := by
  let : TopologicalSpace Target := ⊥
  have : DiscreteTopology Target := ⟨rfl⟩
  let := borel (GalAbs ℚ)
  have : BorelSpace (GalAbs ℚ) := ⟨rfl⟩
  let μ : Measure (GalAbs ℚ) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  let f : GalAbs ℚ →ₜ* Target := ⟨pair,continuous_pair⟩
  have h : IsClopen (f ⁻¹' good) := (isClopen_discrete _).preimage f.continuous
  have hd : HasPrimeDensity spots _ := hasPrimeDensity_of_clopen μ h event
  rw [quotient_weight μ f pair_surj, card_good, card_target] at hd
  norm_num at hd ⊢
  exact hd

end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
