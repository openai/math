module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
## Binary splitting of tapes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

open Filter

namespace Map.Valid

private lemma sat_factor {X Y Z : R.C} [IsBundle X]
    {f : Mor X Y} {g : Mor Y Z} (mg : g.Monic) (h : (f ≫ₐ g).SatMono)
    (e : R.rk X = R.rk Y) : f.IsIso := by
  have mf := Mor.Monic.of_seq h.monic
  have ep := (len_faithful R.G).epic_of_rk
    (((len R.G).rk_monic ((R.η_monic_iff f).mpr mf)).trans e)
  have le : g.range ≤ (f ≫ₐ g).range := by
    rw [← (f ≫ₐ g).range.ker_proj, Mor.range_le_ker_iff]
    have := h.bundle
    apply IsBundle.detect
    rw [← ep.cancel, ← AF.map_seq, ← Mor.seq_assoc, (f ≫ₐ g).exact_range.seq_eq_zero,
      AF.map_zero, Mor.seq_zero]
  refine mf.isIso (Mor.epic_iff_range.mpr (top_unique ?_))
  rwa [← mg.push_le_push, Mor.push_top, ← Mor.range_seq]

variable {u v : ETape P L} {f : Map t u} {g : Map t v}

/-- A binary decomposition at source level splits every slot too. -/
lemma split (hf : f.Valid) (hg : g.Valid) (ht : t.Valid) (hu : u.Valid) (hv : v.Valid)
    (h : ∀ᶠ w in atTop, (bip.lift (f.T w) (g.T w)).IsIso) (B w) :
    (bip.lift (f.S B w) (g.S B w)).IsIso := by
  obtain ⟨z,hz,b,k⟩ := (h.and ((eventually_gt_atTop B.mass).and (eventually_ge_atTop w))).exists
  have pos := B.mass_pos.trans b
  have m : t.mult = u.mult + v.mult := by
    have e := R.rk_iso hz.iso
    rw [R.rk_bip, ← (t.T z).rank_eq_rk, ← (u.T z).rank_eq_rk, ← (v.T z).rank_eq_rk,
      ht.rank pos.le, hu.rank pos.le, hv.rank pos.le, ← add_mul] at e
    exact mul_right_cancel₀ pos.ne' e
  have e x : R.rk (t.S B x).obj = R.rk (bip (u.S B x).obj (v.S B x).obj) := by
    rw [R.rk_bip, ← (t.S B x).rank_eq_rk, ← (u.S B x).rank_eq_rk, ← (v.S B x).rank_eq_rk,
      ht.rankS, hu.rankS, hv.rankS, m, add_mul]
  let i (x) := bip.lift (f.S B x) (g.S B x)
  have broad : (i z).IsIso := by
    let j := bip.map (u.ev B z) (v.ev B z)
    have mj : j.Monic := bip.monic_map (hu.ev_sat b).monic (hv.ev_sat b).monic
    refine sat_factor (mj.seq hz.iso.inv_monic) ?_ (e z)
    have sq : i z ≫ₐ j = t.ev B z ≫ₐ hz.iso.hom := by
      change _ = t.ev B z ≫ₐ bip.lift (f.T z) (g.T z)
      apply bip.ext_in
      · simpa [i, j] using (hf.ev B pos.le).symm
      · simpa [i, j] using (hg.ev B pos.le).symm
    rw [← Mor.seq_assoc, sq, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
    exact ht.ev_sat b
  refine R.isIso_of_deg ?_ (e w) ?_
  · let p : Nat.Primes := default
    have sq : t.radS p B w z ≫ₐ i w =
        i z ≫ₐ bip.map (u.radS p B w z) (v.radS p B w z) := by
      apply bip.ext_in
      · simpa [i] using hf.radS p B k
      · simpa [i] using hg.radS p B k
    have mk : (t.radS p B w z ≫ₐ i w).Monic := by
      rw [sq]
      exact broad.monic.seq (bip.monic_map
        ((R.η_monic_iff _).mp (hu.sharp p B k).generic.monic)
        ((R.η_monic_iff _).mp (hv.sharp p B k).generic.monic))
    let j := (ht.sharp p B k).generic.iso
    have mono := j.inv_monic.seq ((R.η_monic_iff _).mpr mk)
    rw [AF.map_seq] at mono
    change (j.inv ≫ₐ j.hom ≫ₐ _).Monic at mono
    rw [← Mor.seq_assoc, j.inv_hom, Mor.aid_seq] at mono
    exact (R.η_monic_iff _).mp mono
  · have eq := R.deg_iso broad.iso
    rw [R.deg_bip] at eq ⊢
    change (t.S B z).deg = (u.S B z).deg + (v.S B z).deg at eq
    change (u.S B w).deg + (v.S B w).deg ≤ (t.S B w).deg
    have et := (ht.runsAt_deg B).diff w z
    rw [m] at et
    linarith only [et, (hu.runsAt_deg B).diff w z, (hv.runsAt_deg B).diff w z, eq]

end Map.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
