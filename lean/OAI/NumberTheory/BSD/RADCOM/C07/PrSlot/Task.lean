module

public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Phase
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.FlowCutDefs

/-!
# Profile slot laws

Including slot charge affine dependence on width, and asymptotic
recovery from tape costs in full restriction families.

Assume `[OAI.NumberTheory.BSD.RADCOM.PhaseRF.PrSlotTheory]`. Then for `h : F.Valid`
access `h.ps`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF
open Sheet Filter Topology

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)

structure PrSlotLaw : Prop where
  charge {P} (hP : F.Regular P) (B w) :
    F.charge B w P = ↑(W.d (F.PS B P w) / F.fam.ρ : ℝ)
  charge_add (B : Box) (P : Profile G) (w t : ℝ) :
    F.charge B (w+t) P = F.charge B w P + ↑(t * F.intensity.M (P ⊓ B.profile) : ℝ)
  recover (full : F.fam.IsRF S) {B : Box} {P} (hb : P ≤ B.profile) (w) :
    Tendsto (fun v => F.h v P - ↑((v-w) * F.intensity.M P : ℝ)) atTop (𝓝 (F.charge B w P))
  rank {P} (hP : F.Regular P) (B w) :
    W.r (F.PS B P w) = F.fam.ρ * F.intensity.m (P ⊓ B.profile)
  d {P} (hP : F.Regular P) (B w t) :
    W.d (F.PS B P (w+t)) = W.d (F.PS B P w) + t * (F.fam.ρ * F.intensity.M (P ⊓ B.profile))
  bundle {P} (hP : F.Regular P) (B w) : W.Bundle (F.PS B P w)
  slot_box (B : Box) : F.prSlot B B.profile = F.fam.slot B
  PS_box (B : Box) (w : ℝ) : F.PS B B.profile w = F.fam.S B w
  exit_box (B : Box) (w : ℝ) : F.prExit B B.profile w = (F.fam.S B w).id
  eval_box (B : Box) (w : ℝ) : F.prEval B B.profile w = F.fam.eval B w
  exit_ker {P} (hP : F.Regular P) (B w) : (F.prExit B P w).ker = F.prKer B P w
  eta_exit_ker {P} (hP : F.Regular P) (B w) :
    (W.η.arr (F.prExit B P w)).ker = F.slotKer B w P
  eval_ker {P} (hP : F.Regular P) (B w) :
    (W.η.arr (F.prEval B P w)).ker = F.ker w (P ⊓ B.profile)
  flow {P} (hP : F.Regular P) (B) : (F.prSlot B P).FlowsIn S B
  exit {P} (hP : F.Regular P) (B) :
    (F.fam.slot B).IsHom (F.prSlot B P) (F.prExit B P)
  eval {P} (hP : F.Regular P) (B) :
    F.fam.tape.IsHom (F.prSlot B P) (F.prEval B P)
  res {P Q} (hP : F.Regular P) (hQ : F.Regular Q) (hle : Q ≤ P) {B A} (ha : A ≤ B) :
    (F.prSlot B P).IsHom (F.prSlot A Q) (F.prRes B P A Q)
  res_exit {P Q} (hP : F.Regular P) (hQ : F.Regular Q) (hle : Q ≤ P) {B A} (ha : A ≤ B) (w) :
    F.prRes B P A Q w ⊚ F.prExit B P w = F.prExit A Q w ⊚ F.fam.res B A w
  res_eval {P Q} (hP : F.Regular P) (hQ : F.Regular Q) (hle : Q ≤ P) {B A} (ha : A ≤ B) (w) :
    F.prRes B P A Q w ⊚ F.prEval B P w = F.prEval A Q w
  res_epi (full : F.fam.IsRF S) {P Q} (hP : F.Regular P) (hQ : F.Regular Q) (hle : Q ≤ P)
    {B A} (ha : A ≤ B) (w) : (F.prRes B P A Q w).Epi

class PrSlotTheory : Prop where
  law {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G} :
    F.Valid → F.PrSlotLaw

theorem Valid.ps [PrSlotTheory] {F : PhaseRF W S G} (h : F.Valid) : F.PrSlotLaw :=
  PrSlotTheory.law h

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
