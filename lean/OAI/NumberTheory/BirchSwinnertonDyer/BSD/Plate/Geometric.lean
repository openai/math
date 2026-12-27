module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Generator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.API

/-!
# Eligibility of geometric objects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

theorem Rzn.Graded.eligible_iff {A : DG} [Module ℚ A] [A.Linear ℚ] {X : Rzn A}
    (h : X.Graded) :
    X.Eligible ↔ ∀ i, (h.slice i).Eligible := by
  refine ⟨fun ha i => ha.piece (h.piece i), fun ha => Eligible.of_detect ?_⟩
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i, A.part i x ≠ 0 := by
    by_contra! hn
    obtain ⟨s,hs⟩ := A.sum_part x
    exact hx (hs.symm.trans (by simp [hn]))
  exact ⟨(h.slice i).pack,A.sliceProjLinear ℚ i,ha i,h.hom_proj i,
    fun e => hi (congrArg (fun z : A.slice i => z.val) e)⟩

theorem Dia.realize_eligible_iff (D : Dia (QP R)) (b : R →+* Qbar) :
    (D.realize b).Eligible ↔ ∀ i, (D.realizeN b i).Eligible :=
  (D.graded_realize b).eligible_iff

namespace QP

theorem realizeN_eligible (X : QP R) (b : R →+* Qbar) (i) :
    (X.realizeN b i).Eligible :=
  (Rzn.Eligible.of_geometric (Rzn.geometric_generator (X.bc b) i)).of_inj
    (X.hom_bc_seatN b (.id _) i).of_seat injective_id

theorem realize_eligible (X : QP R) (b : R →+* Qbar) :
    (X.realize b).Eligible :=
  (X.graded_realize b).eligible_iff.mpr (X.realizeN_eligible b)

theorem realize_global (X : QP ℚ) (b : ℚ →+* Qbar) :
    (X.realize b).Global :=
  ⟨X.realize_acts b, X.realize_realGood b, X.realize_eligible b⟩

theorem realizeN_global (X : QP ℚ) (b : ℚ →+* Qbar) (i) :
    (X.realizeN b i).Global :=
  ⟨X.realizeN_acts b i, X.realizeN_realGood b i, X.realizeN_eligible b i⟩

end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
