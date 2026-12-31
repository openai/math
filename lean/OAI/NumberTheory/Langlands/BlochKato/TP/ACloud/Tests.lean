module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Defs

/-! Compact tests on tame vectors. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X)

/-- Uncurried graph based at a compact subset of tame vectors. -/
def diagram {Y : Type} (f : A.tame → Y) (S : Set X) : Set (X × Y) :=
  {p | p.1 ∈ S ∧ ∃ h : p.1 ∈ A.tame, f ⟨p.1,h⟩ = p.2}

theorem compact_diagram {Y : Type} [MulAction E.M Y]
    (f : A.tame → Y) (hf : E.Equivar f) {S : Set X}
    (hc : E.Compact S) (hs : S ⊆ A.tame) :
    E.Compact (A.diagram f S) := by
  rcases hc with rfl|⟨x,h⟩
  · exact Or.inl (by simp [diagram])
  right
  let u : A.tame := ⟨x, hs (h ▸ MulAction.mem_orbit_self _)⟩
  refine ⟨(x,f u), Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨m,rfl⟩
    refine ⟨?_, (m • u).property, hf m u⟩
    rw [← h]
    exact ⟨m,rfl⟩
  · rintro ⟨y,z⟩ ⟨hy,t,e⟩
    dsimp only at hy
    rw [← h] at hy
    obtain ⟨m,rfl⟩ := hy
    exact ⟨m,Prod.ext rfl ((hf m u).symm.trans e)⟩

theorem compact_test {Y : Type} [MulAction E.M Y] (ys : E.Stone Y)
    (f : A.tame → Y) (hf : E.Equivar f) {S : Set X}
    (hc : E.Compact S) (hs : S ⊆ A.tame) {T : Set Y} (ht : E.Compact T) :
    E.Compact {x ∈ S | ∃ h : x ∈ A.tame, f ⟨x,h⟩ ∈ T} := by
  let R := A.diagram f S ∩ Prod.snd ⁻¹' T
  have p := A.stone.prod ys
  have r : E.Compact R := p.inter (A.compact_diagram f hf hc hs)
    (p.preimage ys Point.equivar_snd ht)
  convert r.image Point.equivar_fst using 1
  ext x
  constructor
  · rintro ⟨hx,h,k⟩
    exact ⟨(x,f ⟨x,h⟩), ⟨⟨hx,h,rfl⟩, k⟩,rfl⟩
  · rintro ⟨p,⟨⟨hx,h,e⟩,k⟩,rfl⟩
    exact ⟨hx,h,e ▸ k⟩

theorem compact_linearTest {Y : Type} [AddCommGroup Y] [Module E.R Y]
    (B : ACloud E Y) (f : A.tame →ₗ[E.R] B.tame) {T : Set Y}
    (h : E.Compact T) (r) :
    E.Compact (A.ball r ∩ {x | ∃ h : x ∈ A.tame, (f ⟨x,h⟩:Y) ∈ T}) :=
  A.compact_test B.stone (fun x => (f x:Y))
    (fun m x => congrArg Subtype.val (f.map_smul (E.of m) x))
    (A.compact r) (fun _ => A.bounded) h

theorem ball_tame (r) : A.ball r ⊆ A.tame := fun _ => A.bounded

include A in
theorem compact_criterion {ι : Sort*} (S : Set X) (h : E.Compact S)
    (p : ι → X → Prop) (c : ∀ i, E.Compact (S ∩ {x | p i x})) :
    E.Compact (S ∩ {x | ∀ i, p i x}) := by
  convert A.stone.inter h (A.stone.iInter c) using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
  exact and_congr_right fun hx => by simp only [hx, true_and]

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
