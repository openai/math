module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PriceTable.Tariff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Finish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Control
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.MarkCris
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

namespace Common.OneMotive

open P4 Hodge

variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape}
    (M : OneMotive Y a) {q : Nat.Primes}

/-- Semistability version of MarkCris's potential semistability. -/
lemma cof_st (h : IsST (base q) (Y.cof.localRep q).V) :
    IsST (base q) (M.cof.localRep q).V := by
  apply h.extension (M.ι.localV q) (M.π.localV q).hom
    (M.exact_atPrimeV q q).linearMap_ker_eq.le (Pi.basisFun ℚ_[q] a).span_eq
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  exact ⟨_, _, M.π_atPrimeV_mark q q i, M.mark_shiftV q q i, M.mark_hasPrimitive_st q i⟩

lemma cof_tameBound (h : Y.cof.LocalBound (base q) 0) :
    M.cof.LocalBound (base q) 0 where
  st := M.cof_st h.st
  stops hp u hu g hg := Coeff.v_act_one_iff g |>.mp <|
    Coeff.upper_extension M.splitting hp hu
      (fun x hx => (Coeff.v_act_one_iff x).mpr (h.stops hp u hu x hx))
      (fun x _ => (Coeff.v_act_one_iff x).mpr rfl) g hg

open GS GS.Gm

lemma gm_good (q) : (Gm ℚ).cof.GoodAt q :=
  (Coeff.GoodAt.tate q).of_iso Gm.cofIso

lemma gm_tameBound (M : OneMotive (Gm ℚ) a) (q : Nat.Primes) :
    M.cof.LocalBound (base q) 0 :=
  M.cof_tameBound ((gm_good q).localBound (base q) 0)

lemma gm_goodAt (M : OneMotive (Gm ℚ) a)
    (h : ∀ i, ‖((unit (M.point i)).val : ℚ_[q])‖ = 1) :
    M.cof.GoodAt q :=
  M.cof_goodAt (gm_good q) fun i =>
    (Gm.mem_bounded_iff (F := ℚ_[q]) ((Gm ℚ).extend ℚ ℚ_[q] (M.point i))).mpr (h i)

lemma gm_goodAt_prime (M : OneMotive (Gm ℚ) a)
    (h : ∀ i, ∃ r : Nat.Primes, r ≠ q ∧ (unit (M.point i)).val = (r : ℕ)) :
    M.cof.GoodAt q := by
  apply M.gm_goodAt
  intro i
  obtain ⟨r,ne,e⟩ := h i
  rw [e, Rat.cast_natCast]
  exact Padic.norm_natCast_eq_one_iff.mpr
    ((Nat.coprime_primes q.prop r.prop).mpr fun h => ne (Subtype.ext h.symm))

end Common.OneMotive

namespace P4.PriceTable

open Common P2 Real

variable {X : Coeff} {q : Nat.Primes} {E : Seam}

/-- Free at a single winding, even at a bad prime of the whole system,
if the individual away action is unramified. -/
lemma fare_still {p} (ne : p ≠ q) (h : Still X q p) (sw : SingleWinding E q) :
    fare X p E q = 0 := by
  rw [fare, _root_.ite_eq_right ne, _root_.ite_eq_left ⟨sw,h⟩]

section
variable (h : X.LocalBound (Hodge.base q) 0)
include h

/-- The single-winding price even if this q is bad. -/
lemma fare_single (sw : SingleWinding E q) (p) :
    fare X p E q ≤ bulk E * log q := by
  have m := winding_one_iff.mpr sw
  by_cases ne : p = q
  · subst p
    simpa [diskCharge] using fare_disk m (MatRep.fee_le_one h.st) (le_refl (bulk E))
  simpa using fare_away ne m le_rfl (h.stops ne) (le_refl (bulk E))

/-- The general price. Take η=0 unless paying at a bad coefficient prime;
even there η=1 suffices. -/
lemma fare_multi (hE : E.Compact) {η : ℝ} (hη : 0 ≤ η) (p)
    (bad : p = q → ¬ X.GoodAt q → 1 ≤ η) :
    fare X p E q ≤ bulk E * (winding E q + η) * log q := by
  have m := hasWinding hE q
  by_cases ne : p = q
  · subst p
    have cod : (X.localRep q).fee ≤ η := by
      by_cases g : X.GoodAt q
      · rwa [g.isCris.fee_eq_zero]
      exact (MatRep.fee_le_one h.st).trans (bad rfl g)
    exact (fare_disk m cod le_rfl).trans (diskCharge_le_basic _ _ _ (bulk_nonneg E))
  exact fare_away ne m hη ((h.stops ne).mono hη) le_rfl

end
end P4.PriceTable
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
