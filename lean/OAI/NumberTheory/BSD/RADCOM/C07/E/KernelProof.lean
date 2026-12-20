module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.E.Cost
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic

/-!
# Local kernels; service for the kernel calculus

Along complementary masks the specialized kernels split too, so their
lattice laws mirror the generic laws.
-/

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet Coh.Place

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}

private theorem Valid.basis [SlotTheory] (h : F.Valid) : F.Basis where
  toValid := h
  toMaxEval := h.rf.maxEval
  iso_rad B _ hq _ _ hu := (h.rf.sharp B hq hu).generic
  epi_res := h.rf.epi_eta_res
  local_epi_res hp _ hd _ _ ha w := h.rf.localEpi_res hp ha w _ hd

namespace Basis

variable [LocalTheory] (h : F.Basis) {p : Nat.Primes} (hp : p ∈ S) {d : ℝ} (hd : 0 ≤ d)
include h hp hd


private theorem locSplit (B w) :
    SplitLaw ((W.place p).red d (F.fam.S B w))
      (F.loc p d B w) (F.locSlotKer p d B w) where
  masks := (h.local hp hd).masks B w
  le P := ((W.extended p).dom (h.slotLaw.host_slotKer ..)).spec_le hd
  zero := by
    rw [locSlotKer, h.slotKer_zero, spec_full _ hd (h.rf.bundle_S ..)]
  map he hle :=
    (h.specializes hp hd B w he).map_spec (W.extended p) (h.slotKer_le ..)
      (h.slotKer_le ..) ((h.slotSplit B w).map he hle)

private theorem loc : F.LocalLaw p d where
  le B w := (h.locSplit hp hd B w).le
  zero B w := (h.locSplit hp hd B w).zero
  box B w := by
    rw [locSlotKer, h.slotKer_box, spec_bot _ hd (h.rf.bundle_S ..)]
  piece B w := (h.locSplit hp hd B w).piece
  sup B w := (h.locSplit hp hd B w).sup
  inf B w := (h.locSplit hp hd B w).inf
  anti B w := (h.locSplit hp hd B w).anti
  res {B A} ha w P := by
    have s := (W.place p).specializes_arr hd (h.rf.bundle_S ..) (h.rf.bundle_S ..)
      (h.rf.valid.res B A w)
    rw [locSlotKer, locSlotKer, ← h.slotLaw.slotKer_res ha]
    exact (s.spec_comap_of_epi (W.extended p) (h.local_epi_res hp hd ha w)
      (h.slotKer_le ..)).symm
  eval B w P :=
    ((W.place p).specializes_arr hd (h.rf.bundle_T w) (h.rf.bundle_S ..)
      (h.rf.valid.eval B w)).map_spec (W.extended p) (h.ker_le ..) (h.slotKer_le ..)
        (h.map_ker_le ..)

end Basis


public theorem kernelTheory [SlotTheory] [LocalTheory] : KernelTheory where
  law h := {
    toSlotLaw := h.basis.slotLaw
    toTapeLaw := h.basis.tapeLaw
    toRegLaw := h.basis.regLaw
    toCostLaw := h.basis.costLaw
    loc hp _ hd := h.basis.loc hp hd
  }

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
