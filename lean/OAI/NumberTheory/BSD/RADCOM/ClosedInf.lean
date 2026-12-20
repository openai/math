module

public import Mathlib.Topology.Order.MonotoneConvergence

/-! Nonempty infima/suprema in closed subsemilattices. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter Topology Set

lemma of_isClosed_inf_of_isGLB {L : Type*} [SemilatticeInf L] [TopologicalSpace L]
    [InfConvergenceClass L] {P : L → Prop} (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊓ y))
    {s : Set L} (hs : s.Nonempty) (hp : ∀ x ∈ s, P x)
    {a : L} (ha : IsGLB s a) : P a := by
  let t := {x | P x ∧ a ≤ x}
  have hst : s ⊆ t := fun x hx => ⟨hp x hx, ha.1 hx⟩
  have ht : IsGLB t a := ⟨fun _ hx => hx.2, fun _ h => ha.2 (fun _ hx => h (hst hx))⟩
  have : Nonempty t := (hs.mono hst).to_subtype
  have : IsCodirectedOrder t :=
    ⟨fun x y => ⟨⟨x.val ⊓ y.val, hi x.2.1 y.2.1, le_inf x.2.2 y.2.2⟩, inf_le_left, inf_le_right⟩⟩
  exact hc.mem_of_tendsto (InfConvergenceClass.tendsto_coe_atBot_isGLB _ _ ht)
    (Eventually.of_forall fun x => x.2.1)

lemma of_isClosed_sup_of_isLUB {L : Type*} [SemilatticeSup L] [TopologicalSpace L]
    [SupConvergenceClass L] {P : L → Prop} (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊔ y))
    {s : Set L} (hs : s.Nonempty) (hp : ∀ x ∈ s, P x)
    {a : L} (ha : IsLUB s a) : P a :=
  of_isClosed_inf_of_isGLB (L := Lᵒᵈ) hc hi hs hp ha

variable {L : Type*} [ConditionallyCompleteLattice L] [TopologicalSpace L]
variable {ι : Sort*} [Nonempty ι] {f : ι → L} {P : L → Prop}

lemma closed_ciInf [InfConvergenceClass L] (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊓ y))
    (hb : BddBelow (range f)) (hp : ∀ i, P (f i)) :
    P (⨅ i, f i) :=
  of_isClosed_inf_of_isGLB hc hi (range_nonempty f) (forall_mem_range.mpr hp) (isGLB_ciInf hb)

lemma closed_ciSup [SupConvergenceClass L] (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊔ y))
    (hb : BddAbove (range f)) (hp : ∀ i, P (f i)) :
    P (⨆ i, f i) :=
  of_isClosed_sup_of_isLUB hc hi (range_nonempty f) (forall_mem_range.mpr hp) (isLUB_ciSup hb)

end OAI.NumberTheory.BSD.RADCOM
