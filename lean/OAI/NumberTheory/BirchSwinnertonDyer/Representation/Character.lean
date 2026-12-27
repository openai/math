module

public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition

/-!
# Characters and isomorphism
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Module
open scoped RepNotation

namespace Representation
open _root_.Representation

variable {k G V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

section

variable [Monoid G] (ρ : Representation k G V)

@[simp] lemma character_baseChange [FiniteDimensional k V] (K : Type*) [Field K] [Algebra k K]
    (g : G) :
    (ρ.baseChange K).character g = algebraMap k K (ρ.character g) :=
  LinearMap.trace_baseChange ..

@[simp] lemma character_twist (χ : G →* k) (g : G) :
    (ρ.twist χ).character g = χ g * ρ.character g := by
  simp [character]

end

lemma IntertwiningMap.nonempty_range_equiv [Monoid G]
    {ρ : Representation k G V} {σ : Representation k G W}
    (f : ρ →ᵣ σ) (P : Subrepresentation ρ)
    (hp : IsCompl f.ker.toSubmodule P.toSubmodule) :
    Nonempty (P.toRepresentation ≃ᵣ f.range.toRepresentation) := by
  let g : P.toRepresentation →ᵣ f.range.toRepresentation :=
    .ofLinearMap (f.toLinearMap.rangeRestrict ∘ₗ P.toSubmodule.subtype)
      (fun x v => Subtype.ext (f.comm x v))
  refine ⟨g.ofBijective ⟨?_, ?_⟩⟩
  · apply (injective_iff_map_eq_zero g).mpr
    intro v hv
    exact Subtype.ext (Submodule.disjoint_def.mp hp.disjoint _
      (show f v = 0 from congrArg Subtype.val hv) v.2)
  · rintro ⟨_, x, rfl⟩
    have : x ∈ f.ker.toSubmodule ⊔ P.toSubmodule := by rw [hp.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp this
    refine ⟨⟨b,hb⟩, Subtype.ext ?_⟩
    change f b = f (a + b)
    rw [map_add, show f a = 0 from ha, zero_add]

variable [Group G] [Finite G] [CharZero k]
    [FiniteDimensional k V] [FiniteDimensional k W]
    {ρ : Representation k G V} {σ : Representation k G W}

lemma exists_nonzero_of_character_eq [Nontrivial V] (h : ρ.character = σ.character) :
    ∃ f : ρ →ᵣ σ, f ≠ 0 := by
  let := Fintype.ofFinite G
  have he : finrank k (ρ →ᵣ ρ) = finrank k (ρ →ᵣ σ) := by
    apply Nat.cast_injective (R := k)
    rw [← character_hom_dim, ← character_hom_dim, h]
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have : Nontrivial (ρ →ᵣ ρ) :=
    ⟨⟨.id _, 0, fun h => hx (DFunLike.congr_fun h x)⟩⟩
  have : Nontrivial (ρ →ᵣ σ) :=
    Module.nontrivial_of_finrank_pos (R := k) (he ▸ Module.finrank_pos)
  exact exists_ne _

theorem equiv_of_character_eq (h : ρ.character = σ.character) :
    Nonempty (ρ ≃ᵣ σ) := by
  induction hn : finrank k V using Nat.strong_induction_on generalizing V W with
  | h n ih =>
    subst n
    cases subsingleton_or_nontrivial V
    · have he : finrank k W = finrank k V := by
        simpa [char_one] using congrFun h.symm 1
      have : Subsingleton W := by
        contrapose! he
        rw [finrank_zero_of_subsingleton (M := V)]
        exact Module.finrank_pos.ne'
      exact ⟨(0 : ρ →ᵣ σ).ofBijective
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩
    · obtain ⟨f, hf⟩ := exists_nonzero_of_character_eq h
      obtain ⟨P, hp⟩ := exists_complement f.ker
      obtain ⟨Q, hq⟩ := exists_complement f.range
      obtain ⟨e⟩ := f.nonempty_range_equiv P hp
      let e₁ := f.ker.split P hp
      let e₂ := Q.split f.range hq.symm
      rw [← char_iso e₁, ← char_iso e₂, character_prod, character_prod, char_iso e] at h
      have hk : f.ker.toSubmodule ≠ ⊤ := by
        intro he
        exact hf (DFunLike.ext _ _ fun x =>
          show x ∈ f.ker.toSubmodule by rw [he]; trivial)
      obtain ⟨e'⟩ := ih _ (Submodule.finrank_lt hk) (add_right_cancel h) rfl
      exact ⟨e₁.symm.trans ((e'.prodEquiv e).trans e₂)⟩

theorem character_eq_iff :
    ρ.character = σ.character ↔ Nonempty (ρ ≃ᵣ σ) :=
  ⟨equiv_of_character_eq, fun ⟨e⟩ => char_iso e⟩

end Representation

namespace Representation
open _root_.Representation

variable {k G ι : Type*} [Field k] [Monoid G] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)]

open LinearMap

lemma trace_pi [DecidableEq ι] (T : Module.End k (∀ i, V i)) :
    trace k _ T = ∑ i, trace k _ ((proj i ∘ₗ T) ∘ₗ single k V i) := by
  have ht : T = ∑ i, single k V i ∘ₗ proj i ∘ₗ T :=
    LinearMap.ext fun x => by simp [LinearMap.sum_apply, Finset.univ_sum_single]
  conv_lhs => rw [ht, map_sum]
  exact Finset.sum_congr rfl (fun _ _ => trace_comp_comm' ..)

lemma character_pi (ρ : ∀ i, Representation k G (V i)) (g : G) :
    (Representation.pi ρ).character g = ∑ i, (ρ i).character g := by
  classical
  rw [character, trace_pi]
  apply Finset.sum_congr rfl
  intro i _
  rw [character]
  congr 1
  ext x
  simp

end Representation

end OAI.NumberTheory.BirchSwinnertonDyer
