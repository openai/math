module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.KernelDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Ops

/-!
# Profile slots

Given a phase restriction family `F`, for any regular profile `P` in a
box `B`, we concretely restrict to `P` by quotienting the box slot
by the corresponding profile kernel. Do this at every width to form
`F.prSlot B P`; its objects are `F.PS B P w`. Full-box case agrees
literally with the box slot under strictness assumptions.

If `P` isn't in the box, this slot only tests the clipping of `P` to `B`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet

variable {W : Coh} {S : GoodSet} {G : QGroup}
  (F : PhaseRF W S G) (hv : F.fam.Valid) (B : Box) (P : Profile G) (A : Box) (Q : Profile G) (w : ℝ)

/-- Integral kernel for the profile inside this box, lifting `slotKer`. -/
def prKer : W.C.Cut :=
  W.sat (F.fam.S B w) (F.slotKer B w P)

/-- Restriction to a profile, as a radial family (objects: `F.PS B P w`). -/
def prSlot : W.C.Radial :=
  (F.fam.slot B).quot (F.prKer B P)

abbrev PS : W.C.Ob :=
  (F.prSlot B P).obj w

/-- Exit from box slot onto profile. -/
def prExit : W.C.Arr :=
  (F.fam.S B w).proj (F.prKer B P w)

/-- Evaluate tape at profile. -/
def prEval : W.C.Arr :=
  F.prExit B P w ⊚ F.fam.eval B w

/-- Restrict profile slot `P` in `B` to `Q` in `A` (`A ≤ B`, `Q ≤ P`). -/
def prRes : W.C.Arr :=
  (F.fam.res B A w).quotMap (F.prKer B P w) (F.prKer A Q w)

theorem PS_eq :
    F.PS B P w = W.post (F.fam.S B w) (F.slotKer B w P) := rfl

theorem prExit_eq :
    F.prExit B P w = W.proj (F.fam.S B w) (F.slotKer B w P) := rfl

theorem prExit_on :
    F.prExit B P w :ₒ F.fam.S B w ⟶ F.PS B P w :=
  Ob.proj_on ..

theorem epi_prExit : (F.prExit B P w).Epi := Ob.epi_proj ..

variable {F}
include hv

theorem prEval_on :
    F.prEval B P w :ₒ F.fam.T w ⟶ F.PS B P w :=
  (F.prExit_on ..).comp (hv.eval ..)

theorem prRes_on :
    F.prRes B P A Q w :ₒ F.PS B P w ⟶ F.PS A Q w := by
  constructor
  · rw [prRes, Arr.src_quotMap, (hv.res ..).1]; rfl
  · rw [prRes, Arr.tgt_quotMap, (hv.res ..).2]; rfl

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
