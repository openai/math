module

public import OAI.NumberTheory.Langlands.FRep.SelmerMap

/-!
# Functorial subspaces of first cohomology
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k G : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [Group G] [TopologicalSpace G]
    {X Y Z : FRep k G}

/-- The subspaces are natural in the representation. -/
def H1Functorial (m : (X : FRep k G) → Submodule k X.H1) : Prop :=
  ∀ ⦃X Y : FRep k G⦄ (f : X.Hom Y) {z}, z ∈ m X → f.pushH1 z ∈ m Y

variable {m : (X : FRep k G) → Submodule k X.H1}

namespace H1Functorial

variable (hm : H1Functorial m)

include hm

def map (f : X.Hom Y) : m X →ₗ[k] m Y :=
  f.pushH1.restrict (fun _ => hm f)

@[simp] lemma map_val (f : X.Hom Y) (z) : (hm.map f z).val = f.pushH1 z := rfl

lemma congr_mem_iff (e : X.Equiv Y) (z) : e.congrH1 z ∈ m Y ↔ z ∈ m X := by
  refine ⟨fun h => ?_, hm e.toIntertwiningMap⟩
  rw [← e.congrH1.symm_apply_apply z]
  exact hm e.symm.toIntertwiningMap h

def congr (e : X.Equiv Y) : m X ≃ₗ[k] m Y where
  __ := hm.map e.toIntertwiningMap
  invFun := hm.map e.symm.toIntertwiningMap
  left_inv z := Subtype.ext (e.congrH1.symm_apply_apply z)
  right_inv z := Subtype.ext (e.congrH1.apply_symm_apply z)

@[simp] lemma congr_val (e : X.Equiv Y) (z) : (hm.congr e z).val = e.congrH1 z := rfl

lemma finrank_eq (e : X.Iso Y) :
    Module.finrank k (m X) = Module.finrank k (m Y) := by
  obtain ⟨e⟩ := e
  exact (hm.congr e).finrank_eq

end H1Functorial

lemma h1Functorial_iSup {ι : Sort*} {m : ι → (X : FRep k G) → Submodule k X.H1}
    (hm : ∀ i, H1Functorial (m i)) : H1Functorial (fun X => ⨆ i, m i X) := by
  intro X Y f
  change (⨆ i, m i X) ≤ (⨆ i, m i Y).comap f.pushH1
  refine iSup_le fun i z hz => ?_
  exact (le_iSup (fun j => m j Y) i) (hm i f hz)

end OAI.NumberTheory.Langlands.FRep
