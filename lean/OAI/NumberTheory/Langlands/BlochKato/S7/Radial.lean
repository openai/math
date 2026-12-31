module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Stage
public import OAI.NumberTheory.Langlands.FuelChainDefs
import OAI.NumberTheory.Langlands.BlochKato.Joint.Units
import OAI.NumberTheory.Langlands.FuelAlgebra

/-!
# Positive polar energies

Bridge raw chain fuel ↔ joint tablets and general-ray coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open MeasureTheory Joint Section
open scoped ENNReal NNReal

section

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {S : House L}
  (A : Lot S)

lemma lot_raw : IsRaw S.good A.bill where
  bot := S.bot
  top := S.top
  zero := A.zero
  bounded := ⟨A.call.A 0, fun _ hx => by simpa [Lot.ask] using A.test 0 hx⟩

lemma lot_profit (t : ℝ) : rawProfit S.good A.bill t = A.call.A (-t) := by
  refine le_antisymm ((lot_raw A).profit_le fun x hx => ?_) (A.call_le fun x hx => ?_)
  · simpa [Lot.ask,sub_eq_add_neg] using A.test (-t) hx
  · simpa [Lot.ask,sub_eq_add_neg] using (lot_raw A).net_le hx t

lemma lot_fuel : fuel S.good A.bill = A.call.energy := by
  have mp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume := ⟨measurable_neg, by
    simpa using Real.map_volume_mul_left (by simp : (-1:ℝ) ≠ 0)⟩
  have m := (lot_raw A).measurable_kernel.ennreal_ofReal
  have e : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext; simp
  rw [fuel, ← lintegral_add_compl _ (measurableSet_Ioi (a := (0:ℝ))), Set.compl_Ioi,
    ← mp.setLIntegral_comp_preimage measurableSet_Iic m,
    e, Call.energy, ← Measure.restrict_congr_set Ioi_ae_eq_Ici, ← lintegral_add_left m]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht; dsimp only
  have p : 0 < t := ht
  rw [IsRaw.kernel_pos p, IsRaw.kernel_neg (neg_nonpos.mpr p.le),
    lot_profit, rawPut, lot_profit, neg_neg, neg_mul, sub_neg_eq_add, ← A.total,
    Call.density, ENNReal.ofReal_add (A.call.nonneg _) (A.call.L_nonneg _)]
  rfl

end

lemma echo_fuel {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {T : Raw.Tablet L} {x y : L} {h : x ≤ y} {S : House (RankIcc h)}
    {A : Lot S} (e : Echo T A) :
    cellFuel T.good T.bill h = T.energy x y := by
  unfold cellFuel
  rw [← show S.good = _ from funext fun _ => propext (e.good _),
      ← show A.bill = _ from funext e.bill, lot_fuel, e.energy]

private lemma echo_scale {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {U T : Raw.Tablet L} {x y : L} {h : x ≤ y} {S : House (RankIcc h)}
    {A : Lot S} (old : Echo U A) {b : ℝ≥0} (pb : 0 < (b:ℝ))
    (g : U.good = T.good) (bill : ∀ z, (b:ℝ) * U.bill z = T.bill z) :
    cellFuel T.good T.bill h = T.energy x y ∧ T.energy x y = b^2 * U.energy x y := by
  have e : Echo T (A.scale pb) := by
    refine ⟨g ▸ old.good, fun z => ?_⟩
    change (b:ℝ) * A.bill z = _
    rw [old.bill, mul_sub, bill, bill]
  refine ⟨echo_fuel e, ?_⟩
  rw [← e.energy, ← lot_fuel]
  change fuel _ (fun z => (b:ℝ) * A.bill z) = _
  rw [(lot_raw A).fuel_mul pb.le, lot_fuel, old.energy, ENNReal.ofReal_coe_nnreal]

variable {D : DivSys} {F : Fam D} {x y : F.Generic}
  {P : Page x y} {W : Sheet (RankIcc P.le)}

/-- Scaling onto a ray of slope `a/b`. -/
lemma radial (s : P.Stages W) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    cellFuel F.Good (Raw.polar P.M a b).bill P.le = (Raw.polar P.M a b).energy x y ∧
    (Raw.polar P.M a b).energy x y = b^2 * P.square (a/b) := by
  let A := W.D ((a/b : ℝ≥0) : ℝ) (NNReal.coe_pos.mpr (div_pos ha hb))
  have pb : 0 < (b:ℝ) := hb
  have old : Echo (P.combo (a/b)) A := s.combo (div_pos ha hb)
  have bill z : (b:ℝ) * (P.combo (a/b)).bill z = (Raw.polar P.M a b).bill z := by
    simp only [Page.combo, Raw.polar, NNReal.coe_div, NNReal.coe_one, one_mul]
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ pb.ne']
  exact echo_scale old pb (T := Raw.polar P.M a b) rfl bill

lemma normalized (s : P.Stages W) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (f : (Raw.polar P.M a b).energy x y ≠ ∞) :
    P.square (a/b) ≠ ∞ ∧
    (P.square (a/b)).toReal / (4 * (a/b : ℝ≥0)) =
      ((Raw.polar P.M a b).energy x y).toReal / (4*a*b) := by
  rw [(radial s ha hb).2] at f ⊢
  refine ⟨fun e => f ?_,?_⟩
  · rw [e, ENNReal.mul_top (by positivity)]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_div]
    field_simp

end OAI.NumberTheory.Langlands.BlochKato.S7
