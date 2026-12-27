module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Prime powers and Frobenius powers

We use the filter with residue characteristic tending to infinity,
while the Galois element tends to the identity. Eventual properties
are eventually stable by further powering.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter
open scoped Topology

namespace BSD.Weight

abbrev K := AlgebraicClosure ℚ

abbrev cx : K →+* ℂ := qbarComplex.toRingHom

structure Fr where
  p : ℕ
  [prime : Fact p.Prime]
  n : ℕ
  n_pos : 0 < n

namespace Fr

attribute [instance] prime

variable (f : Fr)

def q : ℕ := f.p ^ f.n

def v : FPlace ℚ := ratPlace ⟨f.p, Fact.out⟩

def g : GalAbs ℚ := f.v.arithFrob ^ f.n

abbrev σ : K →+* K := f.g.toRingHom

theorem bijective_σ : Function.Bijective f.σ := f.g.bijective

theorem p_prime : f.p.Prime := Fact.out
theorem one_lt_p : 1 < f.p := f.p_prime.one_lt
theorem one_lt_q : 1 < f.q := one_lt_pow₀ f.one_lt_p f.n_pos.ne'
theorem p_le_q : f.p ≤ f.q := le_self_pow₀ f.one_lt_p.le f.n_pos.ne'

theorem q_pos : 0 < f.q := Nat.zero_lt_one.trans f.one_lt_q
instance : NeZero f.q := ⟨f.q_pos.ne'⟩
instance : NeZero f.n := ⟨f.n_pos.ne'⟩

theorem p_eq : f.v.p = f.p := rfl
theorem q_eq : f.v.q ^ f.n = f.q := rfl

def power (r : ℕ) (hr : 0 < r) : Fr := ⟨f.p, f.n*r, mul_pos f.n_pos hr⟩

@[simp] theorem power_p (r : ℕ) (hr : 0 < r) : (f.power r hr).p = f.p := rfl
@[simp] theorem power_n (r : ℕ) (hr : 0 < r) : (f.power r hr).n = f.n * r := rfl
theorem power_q (r : ℕ) (hr : 0 < r) : (f.power r hr).q = f.q ^ r := pow_mul _ _ _
theorem power_g (r : ℕ) (hr : 0 < r) : (f.power r hr).g = f.g ^ r := pow_mul _ _ _

/-- The governing filter for weights. -/
def filter : Filter Fr := comap p atTop ⊓ comap g (𝓝 1)

theorem tendsto_p : Tendsto p filter atTop := tendsto_iff_comap.mpr inf_le_left
theorem tendsto_g : Tendsto g filter (𝓝 1) := tendsto_iff_comap.mpr inf_le_right
theorem tendsto_q : Tendsto q filter atTop := tendsto_atTop_mono p_le_q tendsto_p

theorem eventually_ne_p (ℓ : ℕ) : ∀ᶠ f in filter, ℓ ≠ f.p :=
  (tendsto_p.eventually (eventually_gt_atTop ℓ)).mono fun _ h => h.ne

theorem filter_hasBasis : filter.HasBasis
    (fun _ : ℕ × OpenNormalSubgroup (GalAbs ℚ) => True ∧ True)
    (fun i => {f | i.1 ≤ f.p ∧ f.g ∈ i.2}) := by
  have h : (𝓝 (1 : GalAbs ℚ)).HasBasis
      (fun _ : OpenNormalSubgroup (GalAbs ℚ) => True) (fun H => H) := by
    refine ⟨fun s => ⟨fun hs => ?_, ?_⟩⟩
    · obtain ⟨u, hu, ho, he⟩ := mem_nhds_iff.mp hs
      obtain ⟨H, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho he
      exact ⟨H, trivial, h.trans hu⟩
    · rintro ⟨H, -, h⟩
      exact mem_of_superset H.mem_nhds_one h
  exact (atTop_basis.comap p).inf (h.comap g)

instance : filter.NeBot := by
  rw [filter_hasBasis.neBot_iff]
  rintro ⟨N, H⟩ -
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes N
  have : Fact p.Prime := ⟨hp'⟩
  have h : H.toSubgroup.FiniteIndex := H.finiteIndex_of_finite_quotient
  exact ⟨⟨p, H.index, Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp h)⟩,
    hp, H.pow_index_mem _⟩

theorem eventually_power {P : Fr → Prop} (h : ∀ᶠ f in filter, P f) :
    ∀ᶠ f in filter, ∀ r hr, P (f.power r hr) := by
  obtain ⟨i, hi, h⟩ := filter_hasBasis.eventually_iff.mp h
  refine filter_hasBasis.eventually_iff.mpr ⟨i, hi, ?_⟩
  rintro f ⟨hp, hg⟩ r hr
  exact h ⟨hp, by rw [power_g]; exact i.2.pow_mem hg _⟩

open scoped IntermediateField in
private theorem eventually_fixed_aux {L : Type} [Field L] (x : AlgebraicClosure L) :
    ∀ᶠ a : GalAbs L in 𝓝 1, a x = x := by
  let E := L⟮x⟯
  have : FiniteDimensional L E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : ∀ᶠ a in 𝓝 1, a ∈ E.fixingSubgroup :=
    E.fixingSubgroup_isOpen.mem_nhds E.fixingSubgroup.one_mem
  exact this.mono fun _ h => (E.mem_fixingSubgroup_iff _).mp h x
    (IntermediateField.mem_adjoin_simple_self _ _)

theorem eventually_fixed (x : K) : ∀ᶠ a : GalAbs ℚ in 𝓝 1, a x = x :=
  eventually_fixed_aux x

theorem eventually_σ (x : K) : ∀ᶠ f in filter, f.σ x = x :=
  tendsto_g.eventually (eventually_fixed x)

/-- Local workaround if automatic `DivisionRing.toRatAlgebra` causes
typeclass failures on ℚ-algebraic facts: use
`attribute [local instance high] Fr.kalg`.
(Usually better to avoid the ℚ-algebra structure on K altogether.)
-/
abbrev kalg : Algebra ℚ K :=
  @AlgebraicClosure.instAlgebra ℚ _ ℚ _ (Algebra.id ℚ)

end Fr
end BSD.Weight

end OAI.NumberTheory.BirchSwinnertonDyer
