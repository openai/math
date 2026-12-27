module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.DigitBall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalLength
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectTest


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial

open Probe Probe.RAb _root_.CategoryTheory CategoryTheory Filter Topology Real
open scoped ENNReal

open P2 P3 CoeffMod Box Log SharedCat

variable {R : Realization} {D E F : R.Rect} {m : ℕ}

abbrev Op (D E : R.Rect) := R.rectW.obj D ⟶ R.rectW.obj E

private def modOp (m : ℕ) :
    Op D E →+ ((R.label D).obj (cyc m) ⟶ (R.label E).obj (cyc m)) :=
  .mk' (fun f => (R.readLabel f).app _) ((R.labelAction _).read_add)

structure Price (m : ℕ) (f : Op D E) (a c : ℝ) : Prop where
  nn : 0 ≤ a
  charge : 0 ≤ c
  bound (r : ℝ) (hr : 0 < r) :
    R.digitCost (R.readLabel f) m r (r*a) ≤ ENNReal.ofReal c

namespace Price

variable {f g : Op D E} {a b c d : ℝ}

lemma mono (hf : Price m f a c) (ab : a ≤ b) (cd : c ≤ d) : Price m f b d where
  nn := hf.nn.trans ab
  charge := hf.charge.trans cd
  bound _ hr := (R.digitCost_mono _ _ le_rfl
    (mul_le_mul_of_nonneg_left ab hr.le)).trans
      ((hf.bound _ hr).trans (ENNReal.ofReal_le_ofReal cd))

private lemma bound' (hf : Price m f a c) (r : ℝ) :
    h (R.digitBall D m r) ((R.digitBall E m (r*a)).preimage (modOp m f))
      ≤ ENNReal.ofReal c := by
  by_cases hr : 0 < r
  · exact hf.bound _ hr
  · rw [R.digitBall_small _ _ (by linarith), h_bot_left]; exact bot_le

lemma comp {g : Op E F} (hf : Price m f a c) (hg : Price m g b d) :
    Price m (f ≫ g) (a*b) (c+d) where
  nn := mul_nonneg hf.nn hg.nn
  charge := add_nonneg hf.charge hg.charge
  bound r _ := by
    rw [Realization.digitCost, R.readLabel_app, (R.labelAction _).read_comp,
      Part.preimage_comp, ← mul_assoc, ENNReal.ofReal_add hf.charge hg.charge]
    exact (h_triangle ..).trans
      (add_le_add (hf.bound' _) ((h_preimage_le ..).trans (hg.bound' _)))

lemma zero : Price m (0 : Op D E) 0 0 where
  nn := le_rfl
  charge := le_rfl
  bound r _ := by
    simp [Realization.digitCost,R.readLabel_app]
    intro U x _
    simp

lemma add (hf : Price m f a c) (hg : Price m g b d) :
    Price m (f+g) (a+b) (c+d) where
  nn := add_nonneg hf.nn hg.nn
  charge := add_nonneg hf.charge hg.charge
  bound r hr := by
    rw [ENNReal.ofReal_add hf.charge hg.charge]
    change h _ ((R.digitBall _ _ _).preimage (modOp m (f+g))) ≤ _
    refine (h_anti_right _ ?_).trans
      ((h_inf_le ..).trans (add_le_add (hf.bound' _) (hg.bound' _)))
    rintro U x ⟨xf,xg⟩
    rw [Part.preimage_apply, map_add, RAb.add_apply, mul_add]
    exact R.digitBall_add E m (mul_nonneg hr.le hf.nn) (mul_nonneg hr.le hg.nn)
      (Part.mem_add xf xg)

lemma sum {ι : Type*} [Fintype ι] {f : ι → Op D E} (hf : ∀ i, Price m (f i) a c) :
    Price m (∑ i, f i) (Fintype.card ι * a) (Fintype.card ι * c) := by
  classical
  suffices ∀ s : Finset ι, Price m (∑ i ∈ s, f i) (∑ _ ∈ s, a) (∑ _ ∈ s, c) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

lemma mute (f : Op D E) (m : ℕ) (hm : 1 < m) :
    Price m f 0 (R.rankA.raw f * log m) where
  nn := le_rfl
  charge := mul_nonneg (R.rankA.raw_nonneg f) (log_nonneg (by exact_mod_cast hm.le))
  bound r _ := by
    have : NeZero m := ⟨by omega⟩
    rw [Realization.digitCost]
    refine (h_mono le_top (Part.preimage_mono _ bot_le)).trans ?_
    rw [← h_image]
    change h _ 0 ≤ _
    rw [← erk_eq,R.readLabel_app, ← erk_epi_comp (R.evalRect _ D).hom,
      ← R.evalRect_read, erk_comp_mono]
    simpa using R.erk_eval_le (cyc m) f


private lemma pay_image {P : Probe} {X Y : P.RAb} (A B : Y.Part) (i : X ⟶ Y) [Mono i]
    (C : ℝ≥0∞) (hx : X.entropy ≠ ∞) (hy : Y.entropy = C + X.entropy) :
    h A B ≤ C + h (A.preimage i) (B.preimage i) := by
  have e := h_add_top (Part.image ⊤ i)
  rw [h_image_zero, hy] at e
  rw [← h_image, Part.image_preimage]
  refine (h_triangle ..).trans (add_le_add ?_ le_rfl)
  refine (h_inf_le ..).trans ?_
  rw [h_self, add_zero]
  exact (h_mono_left le_top _).trans ((ENNReal.add_left_inj hx).mp e).le


/-- It is enough to price f after lowering the source profile, paying
the volume loss to impose that the input lies in the lowered wire. -/
lemma lower (hm : 1 < m) (l : F ≤ D)
    (hf : Price m (inc R.rectW l ≫ f) a c) :
    Price m f a ((D.volume - F.volume) * log m + c) := by
  have nn := log_nonneg (show 1 ≤ (m : ℝ) by exact_mod_cast hm.le)
  have ne := mul_nonneg (sub_nonneg.mpr (Box.volume_mono l)) nn
  have : NeZero m := ⟨by omega⟩
  refine ⟨hf.nn, add_nonneg ne hf.charge, fun r hr => ?_⟩
  rw [ENNReal.ofReal_add ne hf.charge, Realization.digitCost]
  refine (pay_image _ _ ((R.labelDiagram (cyc m)).map (homOfLE l)) _ ?_ ?_).trans
    (add_le_add le_rfl (le_trans ?_ (hf.bound r hr)))
  · rw [entropy_eq_elen, R.labelDiagram_obj, R.elen_label]; exact ENNReal.ofReal_ne_top
  · rw [entropy_eq_elen, entropy_eq_elen, R.labelDiagram_obj, R.labelDiagram_obj,
      R.elen_label, R.elen_label, show Nat.card (cyc m) = m from Nat.card_zmod m,
      ← ENNReal.ofReal_add ne (mul_nonneg F.volume_nonneg nn), ← add_mul, sub_add_cancel]
  · rw [R.preimage_digitBall, Realization.digitCost,
      R.readLabel_app, R.readLabel_app, Rep.Action.read_comp, (R.labelAction _).read_inc l,
      Part.preimage_comp]

end Price
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial
