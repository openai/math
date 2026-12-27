module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Recovery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Density


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery

open Abelian BSD Filter

variable (m : Mark) (K : Base)

lemma galAxis_axis (g : K.fixingSubgroup) (x : Ω) :
    galAxis K g (axis K x) = axis K ((g : G) x) := by
  change axis K ((g : G) ((axis K).symm (axis K x))) = _
  rw [AlgEquiv.symm_apply_apply]

lemma abs_nat {F : Type} [Field F] [NumberField F] [Places F] (v : FPlace F) (n : ℕ) :
    v.abs (n : F) = ‖(n : ℚ_[v.p])‖ := by
  rw [v.abs_apply, ← norm_algebraMap' v.Completion (n : ℚ_[v.p]), map_natCast, map_natCast]

namespace Mark

abbrev size : ℝ := (m.p.val : ℝ)⁻¹

lemma size_lt : m.size < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast m.p.prop.one_lt)

lemma abs_p : m.w.abs (m.p.val : Ω) = m.size := m.w.normalization _ m.dvd

section
variable [NumberField K]

def Above (g : G) (v : FPlace K) : Prop :=
  ∀ x : K, m.w.abs (g (algebraMap K Ω x)) = v.abs x

lemma exists_above (g : G) : ∃ v : FPlace K, m.Above K g v := by
  let i := g.toAlgHom.toRingHom.comp (algebraMap K Ω)
  obtain ⟨v, e⟩ := FPlace.exists_abs (m.w.abs.comp i.injective)
    (fun x y => by change m.w.abs (i _) ≤ _; rw [map_add]; exact m.w.nonarch _ _)
    m.p (by change m.w.abs (i _) = _; rw [map_natCast]; exact m.abs_p)
  exact ⟨v, fun x => (DFunLike.congr_fun e x).symm⟩

namespace Above

variable {m K} {g : G} {v : FPlace K}

lemma prime (h : m.Above K g v) : v.p = m.p := by
  have he := h (m.p.val : K)
  rw [map_natCast, map_natCast, abs_p, abs_nat] at he
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.prop m.p.prop).mp
    (Padic.norm_natCast_lt_one_iff.mp (he ▸ m.size_lt)))

lemma align (h : m.Above K g v) : ∃ σ : GalAbs K, ∀ x : Ω,
    m.w.abs (g x) = v.absClosure (σ (axis K x)) := by
  let i := g.toAlgHom.toRingHom.comp (axis K).symm.toAlgHom.toRingHom
  let w : Prolong v.toPrime :=
    { abs := m.w.abs.comp i.injective
      nonarch := fun x y => by change m.w.abs (i _) ≤ _; rw [map_add]; exact m.w.nonarch _ _
      above := fun x => by
        change m.w.abs (g ((axis K).symm _)) ≤ _ ↔ _
        rw [AlgEquiv.commutes, h]
        exact v.norm_le_one_iff x
      normalization := fun p hp => by
        change m.w.abs (i _) = _
        rw [map_natCast, (Prolong.dvd_q_iff v p).mp hp, h.prime]
        exact m.abs_p }
  obtain ⟨σ, hσ⟩ := w.conjugate v
  refine ⟨σ, fun x => ?_⟩
  rw [← hσ]
  change _ = m.w.abs (g ((axis K).symm (axis K x)))
  rw [AlgEquiv.symm_apply_apply]

lemma same (h₁ : m.Above K 1 v) (h : m.Above K g v) (hb : GoodBase m K) :
    g ∈ K.fixingSubgroup := by
  obtain ⟨σ, e⟩ := h.align
  obtain ⟨σ₁, e₁⟩ := h₁.align
  obtain ⟨d, hd⟩ := (galAxis K).surjective (σ⁻¹ * σ₁)
  apply (K.fixingSubgroup.mul_mem_cancel_right d.property).mp
  apply hb.marked
  intro x
  calc
    m.w.abs ((g * (d : G)) x)
      = v.absClosure (σ (axis K ((d : G) x))) := e _
    _ = v.absClosure (σ₁ (axis K x)) := by rw [← galAxis_axis, hd]; simp
    _ = m.w.abs x := (e₁ x).symm

lemma inertia (h : m.Above K g v) (d : K.fixingSubgroup) (τ : G) (hτ : m.I τ)
    (hd : (d : G) = g⁻¹ * τ * g) :
    ∃ σ, σ * galAxis K d * σ⁻¹ ∈ v.inertia := by
  obtain ⟨σ, e⟩ := h.align
  refine ⟨σ, ?_⟩
  have eq (x) : g ((d : G) x) = τ (g x) := by rw [hd]; simp
  have eq' (x) : (σ * galAxis K d * σ⁻¹) (σ (axis K x)) = σ (axis K ((d : G) x)) := by
    rw [← galAxis_axis]; simp
  rw [v.mem_inertia_iff, v.mem_decomp_iff]
  constructor
  · intro x
    obtain ⟨x, rfl⟩ := σ.surjective x
    obtain ⟨x, rfl⟩ := (axis K).surjective x
    rw [eq', ← e, ← e, eq, hτ.1]
  · intro x
    obtain ⟨x, rfl⟩ := σ.surjective x
    obtain ⟨x, rfl⟩ := (axis K).surjective x
    rw [eq', ← map_sub, ← map_sub, ← e, ← e, map_sub, eq]
    exact hτ.2 _

end Above
end

open scoped LocalNorm in
lemma gap (x : Ω) (fixed : ∀ τ : G, m.I τ → τ x = x)
    (h : m.w.abs x < 1) : m.w.abs x ≤ m.size := by
  obtain ⟨p, v, hp, w⟩ := m
  obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective v
  change Prolong v.toPrime at w
  change w.abs x ≤ (p.val : ℝ)⁻¹
  rw [(Prolong.dvd_q_iff v p).mp hp]
  obtain ⟨σ, e⟩ := Prolong.conjugate v w
  have hf (t) (ht : t ∈ localInertia v.Completion) :
      t (v.prolong (σ x)) = v.prolong (σ x) := by
    have hi : w.Inertia (σ⁻¹ * v.loc t * σ) := by
      rw [Prolong.inertia_iff v w e, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
        mul_assoc, mul_inv_cancel, mul_one]
      exact ⟨t, ht, rfl⟩
    have hh : v.loc t (σ x) = σ x := by simpa using congrArg σ (fixed _ hi)
    rw [← v.loc_apply, hh]
  obtain ⟨y, hy⟩ := exists_norm_eq_of_inertia_fixed _ hf
  change w.abs x < 1 at h
  rw [e, FPlace.absClosure_apply, hy] at h ⊢
  simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (p := v.p) y 0).mp (by simpa using h)

def standard (p : Nat.Primes) : Mark where
  p := p
  v := (ratPlace p).toPrime
  dvd := (Prolong.dvd_q_iff _ _).mpr rfl
  w := Prolong.canon _

lemma decomp_standard (p : Nat.Primes) (d : G) :
    (standard p).D d ↔ d ∈ (ratPlace p).decomp :=
  (ratPlace p).mem_decomp_iff.symm

end Mark

lemma Split.base (s : Split m K) : GoodBase m K :=
  ⟨fun g _ h => s g _ h.1, fun _ h => by simpa using s 1 _ h⟩

variable [NumberField K]

lemma frequent_split : ∃ᶠ p in cofinite, Split (Mark.standard p) K := by
  have hc : IsClopen (K.fixingSubgroup : Set G) :=
    ⟨K.fixingSubgroup_isClosed, K.fixingSubgroup_isOpen⟩
  have := Subgroup.quotient_finite_of_isOpen _ hc.2
  have := K.fixingSubgroup.finiteIndex_of_finite_quotient
  let N := K.fixingSubgroup.normalCore
  have hcN : IsClosed (N : Set G) := Subgroup.normalCore_isClosed _ hc.1
  have hoN : IsOpen (N : Set G) := N.isOpen_of_isClosed_of_finiteIndex hcN
  have hnorm : N.Normal := inferInstance
  have hf : ∃ᶠ p in cofinite, (ratPlace p).arithFrob ∈ N := by
    apply (Modular.frequent_frob (g := 1) (P := fun g => g ∈ N)
      (hoN.mem_nhds N.one_mem)).mono
    rintro p ⟨u, hu⟩
    have := hnorm.conj_mem' _ hu u
    simpa [mul_assoc] using! this
  have hi : ∀ᶠ p in cofinite, (ratPlace p).inertia ≤ N :=
    FPlace.eventually_inertia_le hoN
  apply (hf.and_eventually hi).mono
  rintro p ⟨hp, hpi⟩ g d hd
  apply K.fixingSubgroup.normalCore_le
  apply hnorm.conj_mem'
  obtain ⟨σ, rfl⟩ := (Mark.decomp_standard _ _).mp hd
  apply GalAbs.local_induction σ
  · exact fun τ hτ => hpi ⟨τ, hτ, rfl⟩
  · exact hp
  · intro a b ha hb
    rw [map_mul]
    exact N.mul_mem ha hb
  · exact hcN.preimage (ratPlace p).loc.continuous

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
