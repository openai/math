module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl.Tame

/-!
# Averaging coefficient and cochain modules

On vectors fixed by an open normal subgroup, average over the image
of A in the corresponding quotient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl
open Function

namespace Tower
variable {K : Type} [Group K] [TopologicalSpace K] {m : ℕ} (t : Tower m K)

lemma normal : t.A.Normal := by
  constructor
  intro a ha k
  rw [t.kern] at ha ⊢
  intro n
  simp [ha]

variable [IsTopologicalGroup K] [CompactSpace K]
    {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]
    (ρ : K →* Module.End R X)

lemma averaging (V : OpenNormalSubgroup K) :
    ∃ P : X →ₗ[R] X,
      (∀ x, (∀ v ∈ V, ρ v x = x) → ∀ k k' : K, k * k'⁻¹ ∈ t.A →
        ρ k (P x) = P (ρ k' x)) ∧
      (∀ {Y : Type} [AddCommGroup Y] (f : X →+ Y) (x), m • x = 0 →
        (∀ a ∈ t.A, f (ρ a x) = f x) → f (P x) = f x) := by
  let q := QuotientGroup.mk' V.toSubgroup
  let B := t.A.map q
  have hB : B.Normal := t.normal.map _ (QuotientGroup.mk'_surjective _)
  choose a ha e using (fun b : B => b.property)
  let : Fintype B := Fintype.ofFinite _
  let n := Nat.card B
  refine ⟨m.gcdB n • ∑ b : B, ρ (a b), ?_, ?_⟩
  · intro x hx k k' h
    have h₀ : q k * (q k')⁻¹ ∈ B := ⟨_, h, by simp⟩
    let j (b : B) : B := ⟨q k * b.1 * (q k')⁻¹, by
      simpa [mul_assoc] using B.mul_mem (hB.conj_mem _ b.2 (q k)) h₀⟩
    have hj : Injective j := fun _ _ e => Subtype.ext <|
      mul_left_cancel <| mul_right_cancel <| congrArg Subtype.val e
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, LinearMap.sum_apply,
      LinearMap.sum_apply, map_sum]
    congr 1
    refine Fintype.sum_bijective j ⟨hj, Finite.surjective_of_injective hj⟩ _ _ fun b => ?_
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    have eq : q (k * a b) = q (a (j b) * k') := by
      rw [map_mul, map_mul, e, e]; simp [j]
    calc
      _ = ρ (k * a b) (ρ _ x) :=
        congrArg _ (hx _ (QuotientGroup.eq.mp eq)).symm
      _ = _ := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  · intro Y _ f x hx h
    rw [LinearMap.smul_apply, map_zsmul, LinearMap.sum_apply, map_sum,
      Finset.sum_congr rfl (fun b _ => h _ (ha b)), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    have hbez := Nat.gcd_eq_gcd_ab m n
    rw [(show m.Coprime n from t.primeTo V).gcd_eq_one, Nat.cast_one] at hbez
    rw [mul_comm _ (m.gcdA n), mul_comm _ (m.gcdB n)] at hbez
    rw [← map_nsmul, ← map_zsmul]
    congr 1
    simpa [n, add_smul, mul_smul, hx] using congrArg (· • x) hbez.symm

variable {Y : Type} [AddCommGroup Y] [Module R Y]

structure Coinvariants (π : X →ₗ[R] Y) : Prop where
  onto : Surjective π
  invariant (k : K) (x : X) : π (ρ k x) = π x
  ker (Z : Submodule R X) :
    (∀ k : K, ∀ x, ρ k x - x ∈ Z) → LinearMap.ker π ≤ Z

lemma fixed_coinvariants (ho : IsOpen (ρ.ker : Set K)) (hm : ∀ x : X, m • x = 0)
    {π : X →ₗ[R] Y} (h : Coinvariants ρ π) :
    (∀ y, ∃ x, π x = y ∧ ∀ a ∈ t.A, ρ a x = x) ∧
    (∀ x, π x = 0 → (∀ a ∈ t.A, ρ a x = x) →
      ∃ z, ρ t.τ z - z = x ∧ ∀ a ∈ t.A, ρ a z = z) := by
  let V : OpenNormalSubgroup K := { toSubgroup := ρ.ker, isOpen' := ho }
  obtain ⟨P, hP, hval⟩ := t.averaging ρ V
  replace hP (x) := hP x (fun _ hv => by rw [show ρ _ = 1 from hv]; rfl)
  have hinv (x) (a) (ha : a ∈ t.A) : ρ a (P x) = P x := by
    rw [hP x a 1 (by simpa), map_one]; rfl
  constructor
  · rintro y
    obtain ⟨x, rfl⟩ := h.onto y
    exact ⟨P x, hval π.toAddMonoidHom x (hm x) (fun _ _ => h.invariant ..), hinv x⟩
  -- Detecting the kernel. Project to invariants; modulo (τ−1) the
  -- projection is invariant, by generation.
  let D := LinearMap.range ((ρ t.τ - 1).comp P)
  let Z := D.comap P
  let S : Subgroup K := {
    carrier := {k | ∀ x, ρ k x - x ∈ Z}
    one_mem' := by simp
    mul_mem' := by
      intro k g hk hg x
      rw [map_mul, Module.End.mul_apply, ← sub_add_sub_cancel _ (ρ g x) _]
      exact Z.add_mem (hk _) (hg _)
    inv_mem' := by
      intro k hk x
      have := Z.neg_mem (hk (ρ k⁻¹ x))
      rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply, neg_sub] at this
  }
  have hS : S = ⊤ := by
    apply t.gen
    · apply S.isClosed_of_isOpen
      exact S.isOpen_of_mem_nhds (Filter.mem_of_superset
        (ho.mem_nhds (ρ.ker.one_mem)) (fun k (hk : ρ k = 1) x => by simp [hk]))
    · intro x
      rw [Submodule.mem_comap, map_sub, ← hP x t.τ t.τ (by simp)]
      exact ⟨x, rfl⟩
    · intro a ha x
      rw [Submodule.mem_comap, map_sub, ← hP x a a (by simp),
        hinv x a ha, sub_self]
      exact D.zero_mem
  intro x hx hx'
  obtain ⟨z, hz⟩ := h.ker Z (fun k => show k ∈ S by rw [hS]; trivial)
    (LinearMap.mem_ker.mpr hx)
  exact ⟨P z, hz.trans (hval (.id _) x (hm x) hx'), hinv z⟩

omit [IsTopologicalGroup K] in
lemma period (U : OpenSubgroup K) (h : t.A ≤ U.toSubgroup) :
    ∃ k : ℕ, t.τ ^ (m ^ k) ∈ U := by
  let S (i) := {x | t.χ i x = 1}
  have hc i : IsClosed (S i) := isClosed_eq (t.χ i).continuous continuous_const
  obtain ⟨s, hs⟩ := U.isOpen'.isClosed_compl.isCompact.elim_finite_subfamily_closed
    S hc (Set.disjoint_left.mpr (fun _ hx hs =>
      hx (h ((t.kern _).mpr (Set.mem_iInter.mp hs)))))
  obtain ⟨k, hk⟩ := s.finite_toSet.bddAbove
  refine ⟨k, by_contra fun hn => Set.disjoint_left.mp hs hn
    (Set.mem_iInter₂.mpr fun i hi => ?_)⟩
  change t.χ i (t.τ ^ (m ^ k)) = 1
  apply Multiplicative.toAdd.injective
  rw [map_pow, toAdd_pow, t.step, nsmul_one, toAdd_one, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow _ (hk hi)

end Tower

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl
