module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Shear
public import OAI.NumberTheory.Langlands.BlochKato.StampCost
import OAI.NumberTheory.Langlands.BlochKato.MixedStamp
import Mathlib.Tactic.LinearCombination

/-!
# Sky prices through the jets

Cost of a gap (or upper bound) expressed as a sky fee: finite a.e.,
integrable, with explicit budget for its sky mean, before the belt's
normalization. Here and below the jets are scaled like areas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

open Transverse _root_.MeasureTheory
open _root_.Filter hiding map_sup map_top
open scoped ENNReal

def jet (k : Sky G) : Gap F := ENNReal.ofReal (D.u^2) • D.radar.j k.p k.z

lemma jet_eq (k : Sky G) (x y) :
    D.jet k x y = ENNReal.ofReal (D.u^2) * D.radar.j k.p k.z x y := rfl

variable {D}
  {s : Scale} {b a : Band B} {w : Belt b a}

lemma Valid.jet (h : D.Valid) {k : Sky G} (hk : k.p ∈ B.good)
    {σ} (m : D.radar.symm σ) (x y) :
    D.jet k (σ x) (σ y) = D.jet k x y := by
  rw [jet_eq, jet_eq, (h.inv_j hk k.z).aut m]

structure Price (w : Belt b a) (f : Sky G → ℝ≥0∞) (c : ℝ) : Prop where
  fin : ∀ᶠ k in w.weather, f k ≠ ⊤
  fair : w.Fair (fun k => (f k).toReal)
  cost : b.T * a.T * w.air (fun k => (f k).toReal) ≤ c

namespace Price

variable {f : Sky G → ℝ≥0∞} {c : ℝ}

lemma mono (p : Price w f c) {r} (l : c ≤ r) : Price w f r := ⟨p.fin, p.fair, p.cost.trans l⟩

lemma congr (p : Price w f c) {g} (e : f =ᶠ[w.weather] g) : Price w g c := by
  have eq := e.fun_comp ENNReal.toReal
  refine ⟨?_, p.fair.congr eq, ?_⟩
  · filter_upwards [e, p.fin] with k e fin using e ▸ fin
  · exact ((congrArg (_ * ·) (w.air_congr eq)).symm.trans_le p.cost)

end Price

lemma Valid.price (h : D.Valid) (V : w.Valid s) {x y : F} {c}
    (t : Stamp x y 0 0 c) :
    Price w (fun k => D.jet k x y) (D.u^2*c) := by
  have j := h.toJetLaws
  have hf := t.finite_cost j
  have integ p hp := j.integrable hf (V.ok.good p hp)
  have clear : w.Clear (fun k => (D.jet k x y).toReal) := by
    intro p hp
    simp only [jet_eq, ENNReal.toReal_mul]
    exact (integ _ hp).restrict.const_mul _
  refine ⟨w.often fun p hp => ?_, clear.fair, ?_⟩
  · exact (j.ae_finite hf (V.ok.good p hp)).mono fun _ z =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top z
  · rw [w.air_total clear, abs_of_pos V.prod_pos, mul_div_cancel₀ _ V.prod_pos.ne']
    simp only [Matches.total, jet_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      integral_const_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have cost := j.cost_sum_real w.primes V.ok.good hf
    rw [t.cost j, ENNReal.toReal_ofReal t.nonneg] at cost
    exact (Finset.sum_le_sum fun _ hp => setIntegral_le_integral (integ _ hp)
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).trans cost

/-- Leakage inbilled when replacing a cell by a generic cut. -/
def soot (D : Deck F) (d : B.D) (x : F.Generic) (k) :=
  D.jet k ((D.line d).sect x ⊤) ((D.line d).val ⊔ F.rep x)

lemma line_symm (D : Deck F) (σ : F.Aut) (d) : σ (D.line d).val = (D.line d).val := by
  rw [line, ← FamSym.val_model, σ.model_line]

lemma Valid.soot_relit (h : D.Valid) {k : Sky G} (hk : k.p ∈ B.good)
    (d) {x y} (r : D.relit x y) :
    D.soot d y k = D.soot d x k := by
  rcases r with rfl | ⟨σ, m, rfl⟩
  · rfl
  unfold soot
  symm
  rw [← h.jet hk m, σ.sect, map_sup, D.line_symm, σ.rep, Deck.line, σ.model_line, map_top]

variable [F.Sound] [VentAPI]

lemma fullCell : F.Cell ⊥ ⊤ := ⟨bot_le, F.rr.regular_bot, F.rr.regular_top⟩

lemma Valid.price_soot (h : D.Valid) (V : w.Valid s) (d)
    {x} {r} (hx : D.Safe x r) :
    Price w (D.soot d x) (2*r^2) := by
  have t := stamp_link (h.adm_line d).finite
    ⟨bot_le, F.rr.regular_bot, hx.regular⟩ ⟨le_top, hx.regular, F.rr.regular_top⟩
  rw [F.ax.sect_all] at t
  refine (h.price V t).mono ((le_of_eq ?_).trans hx.split)
  rw [← h.split_line d hx.regular, split, pay]
  unfold χ
  ring

def dross (D : Deck F) (M N : F.Model) (k) :=
  D.jet k (M ⊔ N).val (M.val ⊔ N.val)

lemma Valid.price_dross (h : D.Valid) (V : w.Valid s) {M N : F.Model}
    (hm : M.Tame) (hn : N.Tame) :
    Price w (D.dross M N)
      (D.pay (M ⊔ N) + D.pay (M ⊓ N) - D.pay M - D.pay N) := by
  refine (h.price V (stamp_join hm.adm.finite hn.adm.finite)).mono (le_of_eq ?_)
  unfold pay χ Model.chi
  ring

lemma line_sub (D : Deck F) (t d) :
    twist (-D.phys d) (D.line t) = D.line (t-d) := by
  rw [line, F.basic.twist_line, add_comm, line, map_sub, sub_eq_add_neg]

lemma Valid.price_cross (h : D.Valid) (V : w.Valid s) (t : B.D) :
    Price w
      (fun k => D.jet k (D.line t).val
        ((D.line (t-b.D)).val ⊔ (D.line (t-a.D)).val))
      (B.cross b.D a.D) := by
  have q g : (twist g (D.line t)).FiniteChi := by
    rw [Deck.line, F.basic.twist_line]
    exact F.ax.finiteChi_line _
  have z := stamp_neg_cross q fullCell (D.apart V.apart)
  simp only [← map_add, line_sub, F.ax.sect_all] at z
  refine (h.price V z).mono (le_of_eq ?_)
  have cost d : D.u^2 * (D.line d).euler ⊥ ⊤ = B.form d := h.pay_line d
  rw [mul_sub, mul_add, mul_add, cost, cost, cost, cost]
  rw [B.form_sub, B.form_add, map_add, B.form_sub, B.form_sub]
  ring

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
