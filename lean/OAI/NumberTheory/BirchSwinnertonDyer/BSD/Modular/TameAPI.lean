module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameFacts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat.ZHatLift

/-!
# Wild and tame API over ℚ_[q]
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular


open Filter Topology
variable {q : Nat.Primes}

attribute [local instance] Wq_normal

lemma Wq_conj {x : Gq q} (hx : x ∈ Wq q) (y : Gq q) :
    y * x * y⁻¹ ∈ Wq q :=
  (Wq_normal q).conj_mem x hx y

namespace IsTameGen

variable {τ : Gq q} (ht : IsTameGen τ)

include ht

lemma mul {x : Gq q} (hx : x ∈ Wq q) :
    IsTameGen (τ * x) where
  mem := (Iq q).mul_mem ht.mem (Wq_le _ hx)
  le S hc h hw := ht.le S hc ((S.mul_mem_cancel_right (hw hx)).mp h) hw

lemma factors {σ : Gq q} (hσ : σ ∈ Iq q) :
    ∃ n w, w ∈ Wq q ∧ ZHat.lift τ n * w = σ := by
  let H := (ZHat.lift τ).toMonoidHom.range
  have h : Iq q ≤ H ⊔ Wq q := by
    refine ht.le _ ?_ ?_ le_sup_right
    · rw [Subgroup.mul_normal]
      have hc : IsCompact (H : Set (Gq q)) := isCompact_range (ZHat.lift τ).continuous
      exact (hc.mul (Wq_closed q).isCompact).isClosed
    · exact Subgroup.mem_sup_left ⟨ZHat.gen,ZHat.lift_gen _⟩
  have hh : σ ∈ (↑(H ⊔ Wq q) : Set (Gq q)) := h hσ
  rw [Subgroup.mul_normal] at hh
  obtain ⟨_,⟨n,rfl⟩,w,hw,rfl⟩ := hh
  exact ⟨n,w,hw,rfl⟩

lemma induction {P : Gq q → Prop} {σ : Gq q} (hσ : σ ∈ Iq q)
    (closed : IsClosed {x | P x})
    (pow : ∀ (n : ℕ) w, w ∈ Wq q → P (τ ^ n * w)) :
    P σ := by
  obtain ⟨n,w,hw,rfl⟩ := ht.factors hσ
  refine ZHat.denseRange_pow_gen.induction_on n
    (closed.preimage ((ZHat.lift τ).continuous.mul_const w)) ?_
  intro m
  simpa only [map_pow,ZHat.lift_gen] using pow m w hw

lemma induction' {P : Iq q → Prop} (σ : Iq q)
    (closed : IsClosed {x | P x})
    (pow : ∀ (n : ℕ) (w : Iq q), w.val ∈ Wq q → P (⟨τ,ht.mem⟩ ^ n * w)) :
    P σ := by
  have h : σ.val ∈ Subtype.val '' {x | P x} := by
    refine ht.induction (P := fun x => x ∈ _) σ.property ?_ ?_
    · exact (isClosed_localInertia _).isClosedEmbedding_subtypeVal.isClosedMap _ closed
    · intro n w hw
      exact ⟨_,pow n ⟨w,Wq_le _ hw⟩ hw,rfl⟩
  obtain ⟨x,hx,h⟩ := h
  exact (Subtype.ext h : x = σ) ▸ (hx : P x)
end IsTameGen

lemma Iq_comm_mod_wild {a b : Gq q} (ha : a ∈ Iq q) (hb : b ∈ Iq q) :
    (a * b)⁻¹ * (b * a) ∈ Wq q := by
  obtain ⟨τ,ht⟩ := exists_isTameGen q
  obtain ⟨n,v,hv,rfl⟩ := ht.factors ha
  obtain ⟨m,w,hw,rfl⟩ := ht.factors hb
  rw [← QuotientGroup.eq]
  simp_rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hv,
    (QuotientGroup.eq_one_iff _).mpr hw, mul_one,
    ← QuotientGroup.mk_mul, ← map_mul, mul_comm m n]

/-- Projection Gᵩ → closure of Frobenius along inertia. -/
@[expose] def unramProj (q : Nat.Primes) : Gq q →ₜ* Gq q :=
  (ZHat.lift (Fq q)).comp (localDegreeMap _)

lemma unramProj_inertia {x : Gq q} (hx : x ∈ Iq q) : unramProj q x = 1 := by
  change ZHat.lift (Fq q) (localDegreeMap _ x) = _
  rw [localDegreeMap_eq_one_iff.mpr hx,map_one]

lemma unramProj_Fq : unramProj q (Fq q) = Fq q := by
  change ZHat.lift (Fq q) (localDegreeMap _ (localFrob _)) = _
  rw [localDegreeMap_frob,ZHat.lift_gen]

lemma unramProj_mod (x : Gq q) : x * (unramProj q x)⁻¹ ∈ Iq q := by
  have h : (localDegreeMap _).comp (unramProj q) = localDegreeMap _ :=
    GalAbs.local_ext (fun τ hτ => by
      change localDegreeMap _ (unramProj q τ) = _
      rw [unramProj_inertia hτ,map_one,
        localDegreeMap_eq_one_iff.mpr hτ])
      (congrArg (localDegreeMap _) unramProj_Fq)
  apply localDegreeMap_eq_one_iff.mp
  rw [map_mul,map_inv,mul_inv_eq_one]
  exact (DFunLike.congr_fun h x).symm

lemma extends_invariant {M : Type*} [Monoid M] [TopologicalSpace M] {f : Gq q → M}
    (cont : Continuous f)
    (one : f 1 = 1)
    (mul : ∀ x ∈ Iq q, ∀ y ∈ Iq q, f (x * y) = f x * f y)
    (inv : ∀ g x, x ∈ Iq q → f (g * x * g⁻¹) = f x) :
    ∃ χ : Gq q →ₜ* M, χ (Fq q) = 1 ∧ ∀ x ∈ Iq q, χ x = f x := by
  let χ : Gq q →ₜ* M := {
    toFun x := f (x * (unramProj q x)⁻¹)
    continuous_toFun := cont.comp (continuous_id.mul (unramProj q).continuous.inv)
    map_one' := by rw [map_one,inv_one,mul_one,one]
    map_mul' x y := by
      rw [← inv (unramProj q x) _ (unramProj_mod y),
        ← mul _ (unramProj_mod x) _
          (Subgroup.Normal.conj_mem inferInstance _ (unramProj_mod y) _),
        map_mul,mul_inv_rev]
      simp [mul_assoc]
  }
  refine ⟨χ,?_,fun x hx => ?_⟩
  · change f _ = _
    rw [unramProj_Fq,mul_inv_cancel,one]
  · change f _ = _
    rw [unramProj_inertia hx,inv_one,mul_one]

section
variable {M : Type*} [Monoid M] [TopologicalSpace M]

lemma tame_conj {ρ : Gq q →ₜ* M} (hw : ∀ w ∈ Wq q, ρ w = 1)
    {τ : Gq q} (hτ : τ ∈ Iq q) :
    ρ (Fq q) * ρ τ = ρ τ ^ q.1 * ρ (Fq q) := by
  conv_lhs =>
    rw [← map_mul, ← inv_mul_cancel_right (Fq q * τ) (Fq q), map_mul]
    lhs
    rw [← mul_inv_cancel_left (τ ^ q.1) (Fq q * τ * (Fq q)⁻¹), map_mul, hw _ (Fq_conj hτ),
      mul_one, map_pow]

lemma Wq_pow_discrete [DiscreteTopology M]
    (ρ : Gq q →ₜ* M) {w : Gq q} (hw : w ∈ Wq q) :
    ∃ n : ℕ, ρ w ^ (q.1 ^ n) = 1 := by
  have h := ((map_continuous ρ).tendsto 1).comp (Wq_tendsto hw)
  rw [map_one] at h
  obtain ⟨n,hn⟩ := (h.eventually (show ∀ᶠ x in 𝓝 (1:M), x = 1 by simp [nhds_discrete])).exists
  exact ⟨n, by rw [← map_pow]; exact hn⟩

lemma tame_unram [T2Space M]
    {ρ : Gq q →ₜ* M} {τ : Gq q} (ht : IsTameGen τ)
    (hw : ∀ w ∈ Wq q, ρ w = 1) (hτ : ρ τ = 1) :
    ∀ σ ∈ Iq q, ρ σ = 1 :=
  fun _ hσ => ht.le ρ.ker (isClosed_eq ρ.continuous continuous_const) hτ
    (fun _ => hw _) hσ

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
