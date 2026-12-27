module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection.Balance
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Principal flag and dévissage

We study intersection multiplicity with a principal divisor inside a
codimension at-most-two point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection

open Function Length

variable {R : Type} [CommRing R]

lemma finite_sum {a b : ℕ∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a + b ≠ ⊤ := by
  simp [ha,hb]

structure Flag (R : Type) [CommRing R] where
  x : R
  cut : Ideal R
  [cut_prime : cut.IsPrime]
  principal : cut = Ideal.span {x}
  one : cut.height = 1
  base : Ideal R
  [base_prime : base.IsPrime]
  two : base.height ≤ 2
  le : cut ≤ base

attribute [instance] Flag.cut_prime Flag.base_prime


/-- The flag from cutting by a nonzero principal element, at
the preimage of a height-one point on the cut. -/
def over [IsDomain R] [IsNoetherianRing R]
    {S : Type} [CommRing S] [IsDomain S] {f : R →+* S} (h : Surjective f)
    {x : R} (nz : x ≠ 0) (ker : RingHom.ker f = Ideal.span {x})
    {v : Ideal S} [v.IsPrime] (ht : v.height = 1) :
    Flag R where
  x := x
  cut := RingHom.ker f
  cut_prime := RingHom.ker_isPrime f
  principal := ker
  one := by
    rw [ker]
    refine Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero nz) fun u => (RingHom.ker_isPrime f).ne_top ?_
    rw [ker, Ideal.span_singleton_eq_top.mpr u]
  base := v.comap f
  two := by
    have hx : x ∈ v.comap f := Ideal.ker_le_comap f (by rw [ker]; exact Ideal.subset_span rfl)
    apply (Ideal.height_le_height_add_one_of_mem hx).trans
    let e := RingHom.quotientKerEquivOfSurjective h
    rw [← ker, ← e.height_map]
    change (Ideal.map e.toRingHom (Ideal.map _ _)).height + _ ≤ _
    rw [Ideal.map_map,
      show e.toRingHom.comp (Ideal.Quotient.mk _) = f from rfl, Ideal.map_comap_of_surjective f h, ht]
    decide
  le := Ideal.ker_le_comap f

namespace Flag

variable (F : Flag R) {q : Ideal R} [q.IsPrime]

lemma mem : F.x ∈ F.base :=
  F.le (by rw [F.principal]; exact Ideal.subset_span rfl)

lemma interior [IsDomain R] (n : ¬ q ≤ F.cut) (l : q < F.base) :
    q.height = 1 := by
  apply le_antisymm
  · apply (ENat.add_le_add_iff_right (by decide : (1:ℕ∞) ≠ ⊤)).mp
    exact (Ideal.height_add_one_le_of_lt_of_isPrime l).trans F.two
  · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    rintro rfl
    exact n bot_le

variable [IsNoetherianRing R]

omit [q.IsPrime] in
lemma avoids (n : ¬ q ≤ F.cut) (one : q.height = 1) : F.x ∉ q := by
  intro m
  have l : F.cut ≤ q := by
    rwa [F.principal, Ideal.span_singleton_le_iff_mem]
  exact n (F.cut.eq_of_le_of_height_le l (one.trans F.one.symm).le).ge

/-- Prime filtration dévissage for modules vanishing at the generic point
of the cut. Only quotients by primes not contained in the cut need be
checked. -/
lemma devissage
    (P : (M : Type) → [AddCommGroup M] → [Module R M] → Prop)
    (zero : ∀ (M : Type) [AddCommGroup M] [Module R M] [Subsingleton M], P M)
    (prime : ∀ (q : Ideal R) [q.IsPrime], ¬ q ≤ F.cut → P (R ⧸ q))
    (step : ∀
      (A : Type) [AddCommGroup A] [Module R A] [Module.Finite R A]
      (B : Type) [AddCommGroup B] [Module R B] [Module.Finite R B]
      (C : Type) [AddCommGroup C] [Module R C] [Module.Finite R C]
      (i : A →ₗ[R] B) (j : B →ₗ[R] C),
      Injective i → Exact i j → Surjective j →
      mass F.cut A = 0 → mass F.cut C = 0 → P A → P C → P B)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    mass F.cut M = 0 → P M := by
  induction ‹Module.Finite R M› using
      IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton M => exact fun _ => zero _
  | quotient M q e =>
    intro h
    have m : mass F.cut (R ⧸ q.1) = 0 := (gauge_equiv _ e.symm).trans h
    exact step _ M PUnit e.symm.toLinearMap 0 e.symm.injective
      (fun x => ⟨fun _ => e.symm.surjective x, fun _ => rfl⟩) (fun _ => ⟨0,rfl⟩)
      m (subsingleton ..) (prime _ (not_le m)) (zero _)
  | exact A B C i j a c b ih₁ ih₂ =>
    intro h
    obtain ⟨u,v⟩ := add_eq_zero.mp ((gauge_exact _ b a c).symm.trans h)
    exact step _ B _ i j a b c u v (ih₁ u) (ih₂ v)

variable [IsDomain R]
variable (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Finite point-mass for a module on the cut, generically zero. -/
lemma finite (h : mass F.cut M = 0) : (∀ y : M, F.x • y = 0) → mass F.base M ≠ ⊤ := by
  refine F.devissage (fun M _ _ => (∀ y : M, F.x • y = 0) → mass F.base M ≠ ⊤) ?_ ?_ ?_ M h
  · intro M _ _ _ _
    rw [subsingleton]; simp
  · intro q _ n e
    have mx : F.x ∈ q := by
      specialize e 1
      rwa [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem] at e
    by_cases l : q ≤ F.base
    · rcases l.eq_or_lt with rfl | l
      · rw [diagonal]; simp
      · exact (F.avoids n (F.interior n l) mx).elim
    · rw [off l]; simp
  · intro A _ _ _ B _ _ _ C _ _ _ i j a b c _ _ ih₁ ih₂ e
    have u := ih₁ fun _ => a (by rw [map_zero,map_smul,e])
    have v := ih₂ fun z => by obtain ⟨y,rfl⟩ := c z; rw [← map_smul,e,map_zero]
    exact (gauge_exact _ b a c).trans_ne (finite_sum u v)

lemma finite_upper (h : mass F.cut M = 0) : mass F.base (Upper F.x M) ≠ ⊤ :=
  F.finite _ (nonpos_iff_eq_zero.mp ((upper_le ..).trans_eq h)) (killed_upper _ _)

lemma finite_lower (h : mass F.cut M = 0) : mass F.base (Lower F.x M) ≠ ⊤ :=
  F.finite _ (nonpos_iff_eq_zero.mp ((lower_le ..).trans_eq h)) (killed_lower _ _)

end Flag

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection
