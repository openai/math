module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.InflateBij
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Per
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Accessor

/-!
# De Rham forms of diagram and variety cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

local notation "incl" => qbarComplex.toRingHom

namespace Dia

variable (D : Dia (QP R)) (b : R →+* Qbar)

/-- Description as period image (over Qbar). -/
theorem mem_realize_D (x) :
    x ∈ (D.realize b).D ↔
    (D.pt (arch b)).inflate ℂ x ∈ Set.range ((D.bc b).per incl) := by
  exact (D.loom_realize b).per x

theorem mem_realizeN_D (n x) :
    x ∈ (D.realizeN b n).D ↔
    ((D.pt (arch b)).inflateN ℂ n x).val ∈ Set.range ((D.bc b).per incl) := by
  rw [coe_inflateN, ← D.mem_realize_D b]
  exact (((D.graded_realize b).hom_in (l := ⊤) n).mem_D
    (DG.sliceIn_injective ..) x).symm

/-- Periods without base change suffice to test membership in one direction. -/
theorem mem_realize_D_of {x}
    (h : (D.pt (arch b)).inflate ℂ x ∈ Set.range (D.per (arch b))) :
    x ∈ (D.realize b).D := by
  obtain ⟨y,hy⟩ := h
  exact (D.mem_realize_D b x).mpr ⟨_,(D.per_extDR b incl y).trans hy⟩

theorem mem_realizeN_D_of (n) {x}
    (h : ((D.pt (arch b)).inflateN ℂ n x).val ∈ Set.range (D.per (arch b))) :
    x ∈ (D.realizeN b n).D := by
  obtain ⟨y,hy⟩ := h
  exact (D.mem_realizeN_D b n x).mpr ⟨_,(D.per_extDR b incl y).trans hy⟩

variable (D : Dia (QP Qbar))

theorem mem_realize_D_id (x) :
    x ∈ (D.realize (.id _)).D ↔
    (D.pt incl).inflate ℂ x ∈ Set.range (D.per incl) :=
  D.mem_realize_D (.id _) x

theorem mem_realizeN_D_id (n x) :
    x ∈ (D.realizeN (.id _) n).D ↔
    ((D.pt incl).inflateN ℂ n x).val ∈ Set.range (D.per incl) :=
  D.mem_realizeN_D (.id _) n x

end Dia

namespace QP

variable (X : QP R) (b : R →+* Qbar)

theorem mem_realize_D (x) :
    x ∈ (X.realize b).D ↔
    inflate (X.pt (arch b)) ℂ x ∈ Set.range ((X.bc b).per incl) :=
  (Dia.of X).mem_realize_D b x

theorem mem_realizeN_D (n x) :
    x ∈ (X.realizeN b n).D ↔
    (inflateN (X.pt (arch b)) ℂ n x).val ∈ Set.range ((X.bc b).per incl) :=
  (Dia.of X).mem_realizeN_D b n x

theorem mem_realize_D_of {x}
    (h : inflate (X.pt (arch b)) ℂ x ∈ Set.range (X.per (arch b))) :
    x ∈ (X.realize b).D :=
  (Dia.of X).mem_realize_D_of b h

theorem mem_realizeN_D_of (n) {x}
    (h : (inflateN (X.pt (arch b)) ℂ n x).val ∈ Set.range (X.per (arch b))) :
    x ∈ (X.realizeN b n).D :=
  (Dia.of X).mem_realizeN_D_of b n h

variable (X : QP Qbar)

theorem mem_realize_D_id (x) :
    x ∈ (X.realize (.id _)).D ↔
    inflate (X.pt incl) ℂ x ∈ Set.range (X.per incl) :=
  (Dia.of X).mem_realize_D_id x

theorem mem_realizeN_D_id (n x) :
    x ∈ (X.realizeN (.id _) n).D ↔
    (inflateN (X.pt incl) ℂ n x).val ∈ Set.range (X.per incl) :=
  (Dia.of X).mem_realizeN_D_id n x

end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
