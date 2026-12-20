module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Period
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic

/-!
# Generic consequences of the period laws
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

open Filter

variable {W : Coh} [W.Here] {F : W.C.RF} {P : GoodSet}
  {ι : Type} [Finite ι]

theorem BaseRF.iso_period (h : F.BaseRF P)
    {p : Nat.Primes} (hp : p ∈ P) {t : ℝ} {A : ι → Box} (part : Box.Period p t A) :
    (W.η.arr (F.joint A (t * logPrime p))).Iso :=
  (h.period hp part).generic (F.joint_on ..) (by wt) (h.bundle_slots ..)

namespace PeriodRF

variable (h : F.PeriodRF P)
include h

section
variable {p : Nat.Primes} (hp : p ∈ P)
include hp

theorem epi_period {t : ℝ} {A : ι → Box} (part : Box.Period p t A)
    {w : ℝ} (hw : t * logPrime p ≤ w) :
    (W.η.arr (F.joint A w)).Epi :=
  (h.localEpi_joint hp part hw).generic (F.tgt_joint ..) (h.bundle_slots ..)

theorem epi_eval {B : Box} {w : ℝ} (hw : B.h * logPrime p ≤ w) :
    (W.η.arr (F.eval B w)).Epi :=
  (h.localEpi_eval hp hw).generic (by wt) (h.bundle_S B w)

theorem isogeny_rad (B : Box) {u v : ℝ} (hu : u ≤ v) :
    W.Isogeny (F.S B u) (F.S B v) ((F.slot B).rad p u v) := by
  obtain ⟨q,hq,ne⟩ := P.exists_mem_ne p
  exact (h.other B hq hp ne hu).isogeny (by wt) (by wt) (by wt)

theorem generic_isoRad (B : Box) : (W.η.table (F.slot B)).IsoRad p :=
  fun _ _ hu ↦ (h.isogeny_rad hp B hu).generic

theorem localIso_jointRes {B : Box} {A : ι → Box} (part : B.Split A) (w : ℝ) :
    (W.place p).LocalIso (F.jointRes B A w) := by
  cases nonempty_fintype ι
  refine (h.localEpi_jointRes hp part w).localIso
    (F.jointRes_on ..) (by wt) (h.bundle_slots ..) ?_
  rw [h.rank_S, h.rank_slots, part.sum_mass]

end

theorem eventually_epi_eval (B : Box) :
    ∀ᶠ w in atTop, (W.η.arr (F.eval B w)).Epi := by
  obtain ⟨_,hp⟩ := P.exists_mem
  exact (eventually_ge_atTop _).mono fun _ hw ↦ h.epi_eval hp hw

theorem epi_eta_res {B A : Box} (ha : A ≤ B) (w : ℝ) : (W.η.arr (F.res B A w)).Epi := by
  obtain ⟨_,hp⟩ := P.exists_mem
  exact (h.localEpi_res hp ha w).generic (by wt) (h.bundle_S A w)

theorem iso_jointRes {B : Box} {A : ι → Box} (part : B.Split A) (w : ℝ) :
    (W.η.arr (F.jointRes B A w)).Iso := by
  obtain ⟨_,hp⟩ := P.exists_mem
  exact (h.localIso_jointRes hp part w).generic (F.jointRes_on ..) (by wt) (h.bundle_slots ..)

end PeriodRF
end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
