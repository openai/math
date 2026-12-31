module

public import OAI.ArithmeticGeometry.Langlands.FoamSpray.FoamBasic
public import OAI.NumberTheory.Langlands.Meter.InWire
public import OAI.NumberTheory.Langlands.MeterScore
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ThermometerLift
import OAI.NumberTheory.Langlands.MeterBiscore
import OAI.NumberTheory.Langlands.Biscore.BiscorePair
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Thermal splitting
-/

public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FoamSpray

open NumberTheory.Langlands

open scoped Ac SG

variable {Γ : SG} {C : Ac} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
  (F : FoamSpray Γ C) (S : WireSys C) [S.Complete] (hS : S.mass = len C) {A : Γ}

abbrev meter (A) : Meter (S.pred (F.rep 0 A)) ℝ :=
  (F.therm.m A).inWire S hS

theorem split_iff (x : Score2 (S.pred (F.rep 0 A))) :
    F.Split S x ↔ ∀ t, (F.meter S hS A).Splits (x.ge t) := by
  constructor
  · intro h t
    refine Meter.splits_of_generateFrom Real.borel_eq_generateFrom_Ici_rat.symm ?_
    rintro _ h'
    obtain ⟨q, rfl⟩ := Set.mem_iUnion.mp h'
    apply (Meter.binary_inWire_iff _ _ _ measurableSet_Ici _).mpr
    apply le_trans _ (x.toScore.ge_eq t).symm.le
    refine le_iInf₂ fun r hr => ?_
    obtain ⟨s, l, u⟩ := exists_rat_btwn hr
    exact (S.map_mono _ (x.toScore.ge_antitone u.le)).trans
      ((h q s).trans (x.toScore.ge_antitone l.le))
  · intro h q r
    exact (Meter.binary_inWire_iff _ _ hS measurableSet_Ici _).mp
      (h r _ measurableSet_Ici)



omit [S.Complete] in
theorem integrable_meter (A) :
    MeasureTheory.Integrable (fun x => x^2) (F.meter S hS A).measure := by
  rw [meter, Meter.measure_inWire]
  exact F.therm.integrable A

def pos (A) : Score2 (S.pred (F.rep 0 A)) :=
  (F.meter S hS A).score₂ (F.integrable_meter S hS A)

def neg (A) : Score2 (S.pred (F.rep 0 A)) :=
  (F.meter S hS A).negScore₂ (F.integrable_meter S hS A)

@[simp] theorem pos_toScore :
    (F.pos S hS A).toScore = (F.meter S hS A).score := by rfl

@[simp] theorem neg_toScore :
    (F.neg S hS A).toScore = (F.meter S hS A).negScore := by rfl

theorem split_iff_pairing (x : Score2 (S.pred (F.rep 0 A))) :
    F.Split S x ↔ pairing (F.pos S hS A) x + pairing (F.neg S hS A) x = 0 := by
  rw [Score2.pairing_eq, Score2.pairing_eq, F.split_iff S hS]
  simp_rw [← Meter.biscore_splits]
  exact Biscore.respects_iff_pair (F.pos S hS A).l2 (F.neg S hS A).l2 x.l2

theorem split_pos : F.Split S (F.pos S hS A) := by
  rw [F.split_iff S hS]
  simp_rw [← Meter.biscore_splits]
  exact Biscore.respects_pos _

theorem split_neg : F.Split S (F.neg S hS A) := by
  rw [F.split_iff S hS]
  simp_rw [← Meter.biscore_splits]
  exact Biscore.respects_neg _

variable {B : Γ}

theorem pos_natural (e : GA A B) :
    (S.rankIso ((F.rep 0).map e)).mapScore2 (F.pos S hS A) = F.pos S hS B := by
  apply Score2.toScore_injective
  rw [RankHom.toScore_mapScore2, pos_toScore, pos_toScore, ← Meter.score_push]
  unfold meter
  rw [← Meter.inWire_via, F.therm.natural]

theorem neg_natural (e : GA A B) :
    (S.rankIso ((F.rep 0).map e)).mapScore2 (F.neg S hS A) = F.neg S hS B := by
  apply Score2.toScore_injective
  rw [RankHom.toScore_mapScore2, neg_toScore, neg_toScore, ← Meter.negScore_push]
  unfold meter
  rw [← Meter.inWire_via, F.therm.natural]

variable [S.Independent]

omit [S.Complete] in
theorem meter_mul (A B) :
    F.meter S hS (A ⋄₉ B) =
      (((F.meter S hS A).tensor (F.meter S hS B) (S.pair _ _)).map
        (fun p => p.1 + p.2) (by fun_prop)).push
        (S.rankIso ((F.rep 0).mul A B)) := by
  unfold meter
  rw [F.therm.mul, Meter.inWire_via, (F.therm.joint A B).inWire_tensorAdd S hS]

theorem pos_mul (A B) :
    F.pos S hS (A ⋄₉ B) = (S.rankIso ((F.rep 0).mul A B)).mapScore2
      ((S.pair _ _).tensor2 (F.pos S hS A) (F.pos S hS B)) := by
  apply Score2.toScore_injective
  rw [RankHom.toScore_mapScore2, IndepPair.toScore_tensor2, pos_toScore,
    pos_toScore, pos_toScore, meter_mul, Meter.score_push, Meter.score_tensor_add]

theorem neg_mul (A B) :
    F.neg S hS (A ⋄₉ B) = (S.rankIso ((F.rep 0).mul A B)).mapScore2
      ((S.pair _ _).tensor2 (F.neg S hS A) (F.neg S hS B)) := by
  apply Score2.toScore_injective
  rw [RankHom.toScore_mapScore2, IndepPair.toScore_tensor2, neg_toScore,
    neg_toScore, neg_toScore, meter_mul, Meter.negScore_push, Meter.negScore_tensor_add]


/-- Anchors are also Foam. -/
structure Hot : Prop where
  foam_pos (A : Γ) : F.Foam S (F.pos S hS A)
  foam_neg (A : Γ) : F.Foam S (F.neg S hS A)

end OAI.ArithmeticGeometry.Langlands.FoamSpray
