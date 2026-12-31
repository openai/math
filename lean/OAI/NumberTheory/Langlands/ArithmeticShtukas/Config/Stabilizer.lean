module

public import OAI.NumberTheory.Langlands.Geometry
public import OAI.NumberTheory.Langlands.FieldMotionGroups

/-!
# Motion fixing the distinguished factor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

namespace Config

variable (g)
omit [Evaluators K]

private lemma emb (a : F) :
    g.split.emb (g.σ₀ a) = g.ι.emb g.ι.finite a := by
  have h := g.ι.emb_of_comp g.ι.finite g.split.base g.split.base.finite g.incl g.square a
  rwa [LField.base_emb] at h

lemma perm_σ₀_iff (x : TimeGroup K) :
    g.perm x g.σ₀ = g.σ₀ ↔ ∃ z, ZF.subtype K g.ι z = x := by
  have h (a : F) :
      g.perm x g.σ₀ a = g.σ₀ a ↔
      TimeGroup.gal K x (g.ι.emb g.ι.finite a) = g.ι.emb g.ι.finite a := by
    rw [← emb, ← g.split.emb_proj, g.split.emb.injective.eq_iff]
    rfl
  change _ ↔ x ∈ (ZF.subtype K g.ι).toMonoidHom.range
  rw [ZF.range_subtype]
  change _ ↔ True ∧ x.2 ∈ KF K g.ι
  rw [true_and, mem_KF]
  change _ ↔ TimeGroup.gal K x ∈ g.ι.range
  rw [ClosureHom.mem_range_iff _ g.ι.finite]
  exact ⟨fun e a => (h a).mp (by rw [e]),
    fun e => AlgHom.ext fun a => (h a).mpr (e a)⟩

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
