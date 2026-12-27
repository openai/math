module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate.Projects
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Definitions

/-!
# The pushforward packet; extracting a direct summand by trace identities

One seam in the Tate proof between the étale and non-étale parts.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory BSDSpec.Moon BSDSpec.Abelian BSDSpec.Trace

variable {k K : Type} [Field k] [Field K]
variable {X B : Scheme.{0}}

def chosen (η : Spec (.of k) ⟶ X) (x : CP X) : Galois k :=
  Classical.epsilon (Lift η x x.q)

/-- Input after shrinking and semisimplifying. -/
structure Input (η : Spec (.of k) ⟶ X) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (w : ℕ) (V : Rho (Galois k)) : Prop where
  semi : V.Semisimple
  weak : Weak ℓ V.char
  unram : ∀ x : CP X, Unram η V x
  good : Good (fiber η V) w

/-- The bounds on the packet, apart from bounds on the very top weights
(which will come from the top projection). -/
structure Bounds (θ : Spec (.of K) ⟶ B) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (w d : ℕ) (M : ℕ → Rho (Galois K)) : Prop where
  soft : Soft ℓ (M (2*d))
  unram : ∀ y : CP B, Unram θ (M (2*d)) y
  lower : ∀ i, i < 2*d → ∀ y : CP B, ∀ z ∈ fiber θ (M i) y,
    ‖z‖ ≤ (y.q : ℝ) ^ ((↑(w+2*d : ℕ) : ℝ) / 2 - 1/2)

/-- Packet on the base resulting from pushing the generic coefficient
system with compact support. -/
structure Packet [FiniteTypeZ X] [FiniteTypeZ B]
    (r : Galois k →* Galois K)
    (η : Spec (.of k) ⟶ X) (θ : Spec (.of K) ⟶ B) (g : X ⟶ B)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (w d : ℕ)
    (V : Rho (Galois k)) (M : ℕ → Rho (Galois K)) : Prop where
  bounds : Bounds θ ℓ w d M
  project : ∃ p, Projects r V ((M (2*d)).twist (cyclo K ℓ ^ d)) p
  pushes : Pushes d g (fiber η V) (fun i ↦ fiber θ (M i))

variable {η : Spec (.of k) ⟶ X} {θ : Spec (.of K) ⟶ B} {g : X ⟶ B}
variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {w d : ℕ}
variable {V W : Rho (Galois k)} {M N : ℕ → Rho (Galois K)}

lemma fiber_bound : ∃ n, ∀ x : CP X, (fiber η V x).card ≤ n :=
  ⟨V.dim, fun _ ↦ le_of_eq (V.card_roots _)⟩

lemma Bounds.lower_weights (h : Bounds θ ℓ w d M) :
    Lower w d (fun i ↦ fiber θ (M i)) :=
  fun i hi ↦ ⟨fiber_bound, h.lower i hi⟩

lemma Bounds.retract (h : Bounds θ ℓ w d N) (t : ∀ i, Split (M i) (N i)) :
    Bounds θ ℓ w d M where
  soft := h.soft.of_surjective (.ofLinearMap _ (t _).pmap) fun x ↦ ⟨_, (t _).retract x⟩
  unram y σ hσ := (t _).ker_le (h.unram y σ hσ)
  lower i hi y z hz := h.lower i hi y z (Multiset.mem_of_le ((t i).roots_le _) hz)

abbrev Pair (W : Rho (Galois k)) (N : ℕ → Rho (Galois K)) :=
  Module.End ℂ W × ((i : ℕ) → Module.End ℂ (N i))

variable [FiniteTypeZ X] [FiniteTypeZ B]
variable {F : Type} [Field F] [Finite F]

def atSample (η : Spec (.of k) ⟶ X) (x : Spec (.of F) ⟶ X) : Galois k :=
  (chosen η (CP.atPt x)) ^ CP.degPt x

def trace (η : Spec (.of k) ⟶ X) (V : Rho (Galois k)) (x : Spec (.of F) ⟶ X) :
    Module.End ℂ V →ₗ[ℂ] ℂ :=
  LinearMap.trace ℂ V ∘ₗ LinearMap.mulLeft ℂ (V.ρ (atSample η x))

lemma Split.trace_eq (s : Split V W) (x : Spec (.of F) ⟶ X) :
    Tate.trace η W x s.e = tracePt (fiber η V) x :=
  (s.trace _).trans (V.sum_roots_pow _ _).symm

structure Compatible (η : Spec (.of k) ⟶ X) (θ : Spec (.of K) ⟶ B) (g : X ⟶ B)
    (d : ℕ) (W : Rho (Galois k)) (N : ℕ → Rho (Galois K))
    (p : W →ₗ[ℂ] (N (2*d))) (m : Pair W N) : Prop where
  equiv : ∀ i σ x, m.2 i ((N i).ρ σ x) = (N i).ρ σ (m.2 i x)
  top : ∀ x, p (m.1 x) = m.2 (2*d) (p x)
  formula : ∀ (F : Type) [Field F] [Finite F] (y : Spec (.of F) ⟶ B),
    (∑ᶠ x : {x : Spec (.of F) ⟶ X // x ≫ g = y}, trace η W x.1 m.1) =
      ∑ i ∈ Finset.range (2*d+1), (-1)^i * trace θ (N i) y (m.2 i)

variable {p : W →ₗ[ℂ] (N (2*d))}

lemma compatible_span
    (hfin : ∀ (F : Type) [Field F] [Finite F], Finite (Spec (.of F) ⟶ X))
    {S : Set (Pair W N)} (h : ∀ m ∈ S, Compatible η θ g d W N p m)
    {m : Pair W N} (hm : m ∈ Submodule.span ℂ S) :
    Compatible η θ g d W N p m := by
  induction hm using Submodule.span_induction with
  | mem => exact h _ ‹_›
  | zero => constructor <;> simp
  | add a b _ _ ha hb =>
    constructor
    · simp [ha.equiv, hb.equiv]
    · simp [ha.top, hb.top]
    · intro K _ _ y
      have := hfin K
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, mul_add]
      rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
        ha.formula, hb.formula, Finset.sum_add_distrib]
  | smul c a _ ha =>
    constructor
    · simp [ha.equiv]
    · simp [ha.top]
    · intro K _ _ y
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_eq_mul]
      rw [← mul_finsum, ha.formula, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..

/-- Extract the packet given a compatible pair of idempotents. -/
lemma packet_of_pair {r : Galois k →* Galois K}
    (hb : Bounds θ ℓ w d N)
    (hp : Projects r W ((N (2*d)).twist (cyclo K ℓ ^ d)) p)
    (s : Split V W)
    (m : Pair W N) (he : IsIdempotentElem m)
    (hf : m.1 = s.e) (hm : Compatible η θ g d W N p m) :
    ∃ M, Packet r η θ g ℓ w d V M := by
  have hi (i) : IsIdempotentElem (m.2 i) :=
    congrArg (fun x : Pair W N ↦ x.2 i) he.eq
  choose M t ht using fun i ↦ Split.of_idem (V := N i) _ (hi i) (hm.equiv i)
  refine ⟨M, hb.retract t, ⟨_, hp.retract s ((t _).twist _) ?_⟩, ?_⟩
  · intro x
    change _ = (t _).e _
    rw [← hf, hm.top, ht]
  · intro F _ _ y
    have top x := s.trace_eq (η := η) (F := F) x
    have bot i := (t i).trace_eq (η := θ) y
    simp only [← top, ← bot, ht, ← hf]
    exact hm.formula F y

lemma finite_family (N : ℕ → Rho (Galois K))
    (h : ∀ i, 2*d < i → Subsingleton (N i)) :
    FiniteDimensional ℂ ((i : ℕ) → Module.End ℂ (N i)) := by
  let r : ((i : ℕ) → Module.End ℂ (N i)) →ₗ[ℂ]
      ((i : Set.Iic (2*d)) → Module.End ℂ (N i)) :=
    LinearMap.pi fun i ↦ LinearMap.proj i.1
  refine FiniteDimensional.of_injective r ?_
  intro a b e
  funext i
  rcases lt_or_ge (2*d) i with hi|hi
  · have := h i hi
    exact Subsingleton.elim ..
  · exact congrFun e ⟨i, hi⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate
