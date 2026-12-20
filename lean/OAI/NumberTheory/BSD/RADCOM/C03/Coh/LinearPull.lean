module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Linear
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map

/-!
# Pulling linear structure through full maps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Map
open Sheet

variable {U W V : Coh} [U.Strict] [W.Strict] [V.Strict]
variable (F : W.Map V)
variable (K : Type*) [Field K]

section
variable [F.c.Full] [V.Linear K]

@[instance_reducible]
def pullLinear : W.Linear K :=
  let := F.c.pullLinear K
  let := F.c.compatible_pull K
  W.linearOfC K

theorem linear_pull :
    letI := F.pullLinear K
    F.Linear K := by
  let := F.pullLinear K
  exact F.linear_of_c (F.c.linear_pull K)

theorem exists_pullLinear : ∃ _ : W.Linear K, F.Linear K :=
  ⟨F.pullLinear K, F.linear_pull K⟩

end

variable {K} [W.Linear K] [V.Linear K] [F.Linear K]

theorem linear_comp_iff_right [U.Linear K] (P : U.Map W) :
    (F.comp P).Linear K ↔ P.Linear K := by
  refine ⟨fun h => P.linear_of_c (P.c.linear_iff_unit_strict.mpr fun a => ?_),
    fun _ => inferInstance⟩
  rwₒ [← F.c.arr_inj, F.c.arr_sca_one]
  exact (F.comp P).c.arr_sca_one a

variable {L : Type*} [Field L] [Algebra K L] [W.Linear L] [V.Linear L] [F.Linear L]

include F in
theorem tower_iff : W.Tower K L ↔ V.Tower K L := by
  constructor
  · intro h
    apply Tower.of_c
    apply Sheet.Tower.of_unit
    intro a
    rw [← F.c.arr_sca_one, h.c.sca, F.c.arr_sca_one]
  · intro h
    apply Tower.of_c
    apply Sheet.Tower.of_unit
    intro a
    rwₒ [← F.c.arr_inj, F.c.arr_sca_one, F.c.arr_sca_one, h.c.sca]

end OAI.NumberTheory.BSD.RADCOM.Coh.Map
