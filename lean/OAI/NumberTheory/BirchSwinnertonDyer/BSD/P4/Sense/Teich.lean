module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Durations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Valuation

/-!
# Pin durations of Teichmüller actions
-/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

open _root_.MeasureTheory MeasureTheory Common.Hodge Filter
open scoped NNRat

variable (x : Wrd I) (i : I)

theorem op_ae {a b : SimpleFunc (Phase p) (WInt p S.n)} (h : a =ᵐ[volume] b) :
    (S.sky x).op i a = (S.sky x).op i b := by
  exact S.equal_ae x i h

theorem teich_levelDuration (b : SimpleFunc (Phase p) (TiltInt p))
    (hb : ∀ q, b q ≠ 0) :
    LevelDuration ((S.sky x).op i (b.map (WInt.teich p S.n)))
      (STw.dur i (Duration.valuationCut b)) := by
  exact S.exact_teich x i b hb

theorem teich_levelDuration_ae (b : SimpleFunc (Phase p) (TiltInt p))
    (hb : ∀ᵐ q, b q ≠ 0) :
    LevelDuration ((S.sky x).op i (b.map (WInt.teich p S.n)))
      (STw.dur i (Duration.valuationCut b)) := by
  classical
  let c := b.map fun t => if t = 0 then 1 else t
  have hc q : c q ≠ 0 := by by_cases h : b q = 0 <;> simp [c,h]
  have e : b =ᵐ[volume] c := hb.mono fun q hq => by simp [c, hq]
  rw [S.op_ae x i (b := c.map (WInt.teich p S.n)) (e.fun_comp (WInt.teich p S.n)),
    show Duration.valuationCut b = Duration.valuationCut c from
      Subtype.ext (Duration.valuation_eq_of_ae_eq (e.fun_comp Subtype.val))]
  exact S.teich_levelDuration x i c hc

theorem zPow_levelDuration (r : ℚ≥0) :
    LevelDuration ((S.sky x).op i (SimpleFunc.const _ (WInt.map p S.n (AInf.zPow p r))))
      (STw.exp p i r) := by
  have hb : pFlatPow p r ≠ 0 := fun h => by simpa [h] using v_pFlatPow p r
  have h := S.teich_levelDuration x i (SimpleFunc.const _ (pFlatPow p r)) (fun _ => hb)
  change LevelDuration _ (STw.plainCut (durationPin i _)) at h
  rw [durationPin_valuationCut_const] at h
  have e : (⟨Duration.exponentOf (pFlatPow p r).val, Duration.exponentOf_nonneg _⟩ : NNReal) = r :=
    Subtype.ext (by simp [Duration.exponentOf, v_pFlatPow]; rfl)
  rw [e] at h
  exact h

theorem duration_slot (a) {c}
    (h : LevelDuration ((S.sky x).op i a) c) (hc : ∃ n : ℕ, c ≤ n • S.net.c i)
    {ps} (hp : QSlot.Live (S.X x) [S.net.c i] ps) :
    NatDuration (TowerEnd.slot ps hp ((S.sky x).op i a)) c :=
  slot_duration_of_testTower ((S.sky x).reg i) hc
    (fun _ => testTower_duration _ ((S.sky x).reg i) hc h) hp

theorem teich_duration_slot (b : SimpleFunc (Phase p) (TiltInt p))
    (hb : ∀ q, b q ≠ 0)
    {ps} (hp : QSlot.Live (S.X x) [S.net.c i] ps) :
    NatDuration (TowerEnd.slot ps hp ((S.sky x).op i (b.map (WInt.teich p S.n))))
      (STw.dur i (Duration.valuationCut b)) :=
  S.duration_slot _ _ _ (S.teich_levelDuration x i b hb) (S.dur_bounded ..) hp

theorem zPow_duration_slot (r : ℚ≥0)
    {ps} (hp : QSlot.Live (S.X x) [S.net.c i] ps) :
    NatDuration (TowerEnd.slot ps hp
      ((S.sky x).op i (SimpleFunc.const _ (WInt.map p S.n (AInf.zPow p r)))))
      (STw.exp p i r) :=
  S.duration_slot _ _ _ (S.zPow_levelDuration x i r) (by
    obtain ⟨n,h⟩ := exists_nat_ge (r : NNReal)
    exact ⟨n, by rw [nsmul_net_c]; exact (STw.exp p i).monotone' h⟩) hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
