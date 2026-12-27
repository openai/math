module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Transfer

/-!
# Unit subgroup for index comparison
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open NumberField Function Filter

variable {K L : Type} [Field K] [Field L]
variable {G : Type} [CommGroup G]
variable [Algebra K L] [Fintype G]
open scoped Classical

variable (σ : G ≃* Gal(L/K)) (w : InfinitePlace L)

variable (a b : G) (y : Lˣ) (q : ℕ) (p : Nat.Primes)
local notation "R" => MonoidHom.range (Rill.rise L)
local notation "P" => mask (ride q σ) a b
local notation "Y" => orbitY q σ y

section
omit [Fintype G]

def stack : Subgroup Lˣ where
  carrier := {x | x ∈ R ∧ P (cl q x) ∈ (Y).map P}
  one_mem' := ⟨one_mem _, by rw [cl_one, map_zero]; exact zero_mem _⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, by rw [cl_mul, map_add]; exact add_mem hx.2 hy.2⟩
  inv_mem' hx := ⟨inv_mem hx.1, by rw [cl_inv, map_neg]; exact neg_mem hx.2⟩

local notation "H" => stack σ a b y q

lemma mem_stack {x} : x ∈ H ↔ x ∈ R ∧ P (cl q x) ∈ (Y).map P := Iff.rfl

lemma stack_le : H ≤ R := fun _ hx => hx.1

lemma stack_y (hy : y ∈ R) : y ∈ H := ⟨hy, _, orbitY_self q σ y, rfl⟩

private lemma holds (g : G) (x) (hx : x ∈ H) : un (σ g).toRingHom x ∈ H := by
  refine ⟨rise_un _ hx.1, ?_⟩
  obtain ⟨z, hz, e⟩ := hx.2
  refine ⟨_, stable_orbitY q σ y g z hz, ?_⟩
  change P z = _ at e
  change P (ride q σ g z) = _
  rw [mask_acts, e, ← mask_acts, ride_cl]

lemma stack_index :
    ((H).comap (Rill.rise L)).index = ((Y).map P).relIndex ((U L q).map P) := by
  let f : Additive (𝓞 L)ˣ →+ M L q := AddMonoidHom.comp P (Rill.ray L q).toAdditive
  have c : ((H).comap (Rill.rise L)).toAddSubgroup = ((Y).map P).comap f := by
    ext x
    change Rill.rise L _ ∈ H ↔ _
    rw [mem_stack, and_iff_right (show _ ∈ R from ⟨_, rfl⟩)]
    rfl
  have e : f.range = (U L q).map P := by
    rw [show _ = _ from AddMonoidHom.range_comp _ _]
    rfl
  rw [← e, ← AddSubgroup.index_comap, ← c, Subgroup.index_toAddSubgroup]

variable [NumberField L]

private lemma card_pow (n : ℕ) (hn : q = p.val ^ n) :
    ∃ k : ℕ, Nat.card ((U L q).map P) = p.val^k := by
  have : NeZero q := ⟨hn ▸ NeZero.ne _⟩
  have := finite_map (U L q) P
  have h : IsPGroup p.val (Multiplicative ↥((U L q).map P)) := by
    intro x
    refine ⟨n, ?_⟩
    rw [← hn]
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change q • _ = (0 : M L q)
    rw [← Nat.cast_smul_eq_nsmul (ZMod q), ZMod.natCast_self, zero_smul]
  exact h.exists_card_eq

private lemma index_pow (n : ℕ) (hn : q = p.val ^ n) :
    ∃ k : ℕ, ((H).comap (Rill.rise L)).index = p.val ^ k := by
  rw [stack_index]
  obtain ⟨k, hk⟩ := card_pow σ a b q p n hn
  have hd := AddSubgroup.relIndex_dvd_card ((Y).map P) ((U L q).map P)
  rw [hk] at hd
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow p.property).mp hd
  exact ⟨_, ht⟩

lemma stack_idx_cost (n : ℕ) (hn : q = p.val ^ n) :
    cost p (((H).comap (Rill.rise L)).index) = ((Y).map P).relIndex ((U L q).map P) := by
  obtain ⟨k, hk⟩ := index_pow σ a b y q p n hn
  rw [← stack_index, hk, Nat.cast_pow, map_pow, cost_tint,
    Complex.ofReal_natCast, tint_p, inv_inv]

end

local notation "H" => stack σ a b y q
variable [NumberField L] [IsGalois K L] [Subsingleton (InfinitePlace K)]

lemma stack_roll (hp : p.val.Coprime (Nat.card G)) (hw : w.IsUnramified K)
    (n : ℕ) (hn : q = p.val ^ n)
    (ht : ∀ x ∈ T L q, P x = 0) : Roll σ w p H := by
  obtain ⟨k, e⟩ := index_pow σ a b y q p n hn
  apply roll σ w p _ hp hw (stack_le ..) (holds σ a b y q) _ (e.symm ▸ NeZero.ne _)
  intro x hx
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [ht _ (mem_T.mpr ⟨_, hx, rfl⟩)]
  exact zero_mem _

lemma all_roll (hp : p.val.Coprime (Nat.card G)) (hw : w.IsUnramified K) :
    Roll σ w p R :=
  roll σ w p _ hp hw le_rfl (fun _ _ => rise_un _) (fun x _ => ⟨x, rfl⟩) (by simp)

omit [IsGalois K L] [Subsingleton (InfinitePlace K)] in
lemma Roll.product (r : Roll σ w p R) :
    ∏ ξ : Away (Ch G), volume σ w p R ξ = cost p (Units.regulator L) := by
  rw [r.total]; simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
