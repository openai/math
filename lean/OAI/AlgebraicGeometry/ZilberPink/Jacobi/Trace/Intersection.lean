module

public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-! # Intertwining on finite-index subgroups -/

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace

variable {Γ H P : Type*} [Group Γ] [Group H] [Group P] (i : Γ →* H) (ρ : Γ →* P)

/-- Conjugation by h intertwines ρ with its p-conjugate
on some finite-index subgroup of Γ. -/
def Inter (h : H) (p : P) : Prop :=
  ∃ Δ : Subgroup Γ, Δ.FiniteIndex ∧ ∀ g ∈ Δ,
    ∃ b, i b = h * i g * h⁻¹ ∧ ρ b = p * ρ g * p⁻¹

/-- Trivial centralizer, even on restriction. -/
def Full : Prop :=
  ∀ Δ : Subgroup Γ, Δ.FiniteIndex → ∀ p, (∀ g ∈ Δ, Commute p (ρ g)) → p = 1

namespace Inter

lemma incl (g : Γ) : Inter i ρ (i g) (ρ g) :=
  ⟨⊤, inferInstance, fun b _ => ⟨g*b*g⁻¹, by simp⟩⟩

lemma one : Inter i ρ 1 1 := by simpa using incl i ρ 1

variable {i ρ}

lemma unique (hinj : Function.Injective i) (hf : Full ρ) {h : H} {p q : P}
    (hp : Inter i ρ h p) (hq : Inter i ρ h q) : p = q := by
  obtain ⟨Δ,fΔ,pΔ⟩ := hp
  obtain ⟨D,fD,pD⟩ := hq
  refine (inv_mul_eq_one.mp (hf (Δ ⊓ D) inferInstance (p⁻¹*q) ?_))
  intro g hg
  obtain ⟨a,ha,e⟩ := pΔ g hg.1
  obtain ⟨b,hb,f⟩ := pD g hg.2
  obtain rfl := hinj (ha.trans hb.symm)
  unfold Commute SemiconjBy
  calc
    _ = p⁻¹ * (q * ρ g * q⁻¹) * q := by group
    _ = _ := by rw [← f, e]; group

lemma mul (hinj : Function.Injective i) {h k : H} {p q : P}
    (hp : Inter i ρ h p) (hq : Inter i ρ k q) : Inter i ρ (h*k) (p*q) := by
  obtain ⟨Δ,fΔ,pΔ⟩ := hp
  obtain ⟨D,fD,pD⟩ := hq
  choose b eb rb using fun g : D => pD _ g.property
  let u : D →* Γ :=
    { toFun := b
      map_one' := hinj (by simp [eb])
      map_mul' := fun g g' => hinj (by simp [eb, mul_assoc]) }
  refine ⟨(Δ.comap u).map D.subtype, ?_, ?_⟩
  · rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype, Subgroup.index_comap]
    exact mul_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := Δ.subgroupOf u.range))
      Subgroup.FiniteIndex.index_ne_zero
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨a,ea,ra⟩ := pΔ (b g) hg
  exact ⟨a, by simp [ea, ra, eb, rb, mul_assoc]⟩

end Inter

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace
