module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Calibration
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Near
public import OAI.CategoryTheory.Langlands.SingularAPI
public import Mathlib.Topology.Order.WithTop
import OAI.Probability.Langlands.Thermal
import OAI.NumberTheory.Langlands.Tensor.Scale
import OAI.Probability.Langlands.CappedBasic
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Heat continuity through approximating flags
-/

public section

noncomputable section

open OAI.Probability.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open _root_.MeasureTheory Filter Real Set
open scoped _root_.Topology

variable {μ : Measure ℝ} {ν : ℕ → Measure ℝ}
  (h : Capped μ) (k : ∀ n, Capped (ν n))

private lemma cooler {μ ν : Measure ℝ} (h : Capped μ) (k : Capped ν)
    {a : ℝ} (hk : ∀ t, callPayoff ν (t + a) ≤ callPayoff μ t) :
    thermal ν 0 ≤ thermal μ 0 + ↑a := by
  by_contra! lt
  obtain ⟨x,x1,x2⟩ := exists_between lt
  induction x using WithBot.recBotCoe with | bot => exact not_lt_bot x1 | coe x => ?_
  obtain ⟨y,rfl⟩ : ∃ y, x = y + a := ⟨_,(sub_add_cancel x a).symm⟩
  have m : ↑y < thermal μ 0 :=
    h.lt_thermal_zero.mpr (lt_of_lt_of_le (k.lt_thermal_zero.mp x2) (hk y))
  exact x1.not_ge (by rw [WithBot.coe_add]; gcongr)

variable {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
  (left : ∀ n t, callPayoff μ (t + a n) ≤ callPayoff (ν n) t)
  (right : ∀ n t, callPayoff (ν n) (t + a n) ≤ callPayoff μ t)
include h k ha left right


omit k in
private lemma calls (t : ℝ) :
    Tendsto (fun n => callPayoff (ν n) t) atTop (𝓝 (callPayoff μ t)) := by
  have p : Tendsto (fun n => t + a n) atTop (𝓝 t) := by simpa using ha.const_add t
  have m : Tendsto (fun n => t - a n) atTop (𝓝 t) := by simpa using ha.const_sub t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h.continuous.tendsto t |>.comp p)
    (h.continuous.tendsto t |>.comp m) (fun n => left n t) (fun n => ?_)
  simpa using right n (t - a n)

omit h k ha left right in
private lemma val_tendsto {x : WithBot ℝ} {y : ℕ → WithBot ℝ}
    (l : ∀ t : ℝ, ↑t < x → ∀ᶠ n in atTop, ↑t < y n)
    (r : ∀ t : ℝ, x < ↑t → ∀ᶠ n in atTop, y n < ↑t) :
    Tendsto y atTop (𝓝 x) := by
  refine tendsto_order.2 ⟨fun b lt => ?_, fun b lt => ?_⟩
  · obtain ⟨t,bt,tx⟩ := exists_between lt
    induction t using WithBot.recBotCoe with
    | bot => exact (not_lt_bot bt).elim
    | coe t => exact (l t tx).mono fun n => lt_trans bt
  · induction b using WithBot.recBotCoe with
    | bot => exact (not_lt_bot lt).elim
    | coe t => exact r t lt

private lemma zero : Tendsto (fun n => thermal (ν n) 0) atTop (𝓝 (thermal μ 0)) := by
  refine val_tendsto (fun t lt => ?_) (fun t lt => ?_)
  · exact ((calls h ha left right t).eventually
      (lt_mem_nhds (h.lt_thermal_zero.mp lt))).mono fun n => (k n).lt_thermal_zero.mpr
  · obtain ⟨u,x,y⟩ := exists_between lt
    induction u using WithBot.recBotCoe with | bot => exact (not_lt_bot x).elim | coe u => ?_
    filter_upwards [ha.eventually (gt_mem_nhds (sub_pos.mpr (WithBot.coe_lt_coe.mp y)))] with n hn
    refine (cooler h (k n) (right n)).trans_lt ?_
    apply lt_of_le_of_lt (add_le_add x.le le_rfl)
    rw [←WithBot.coe_add,WithBot.coe_lt_coe]
    exact add_lt_of_lt_sub_left hn

theorem heat (mass : ∀ n, (ν n).real univ = μ.real univ) {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun n => thermal (ν n) d) atTop (𝓝 (thermal μ d)) := by
  rcases hd.eq_or_lt with rfl|hd
  · exact zero h k ha left right
  obtain ⟨c,hc⟩ := h.cap
  obtain ⟨b,hb⟩ := ha.bddAbove_range
  let d' := c + max b 0
  have mc := h.thermal_zero_le.mpr hc
  have m' : thermal μ 0 ≤ ↑d' :=
    mc.trans (WithBot.coe_le_coe.mpr (le_add_of_nonneg_right (le_max_right _ _)))
  have t : Tendsto (fun n => thermalZ (ν n) d) atTop (𝓝 (thermalZ μ d)) := by
    refine tendsto_thermalZ hd h k (calls h ha left right)
      le_rfl (fun n => (mass n).le) (h.thermal_zero_le.mp m') fun n =>
        (k n).thermal_zero_le.mp ((cooler h (k n) (right n)).trans ?_)
    unfold d'
    rw [WithBot.coe_add]
    exact add_le_add mc (WithBot.coe_le_coe.mpr ((hb (mem_range_self n)).trans (le_max_left _ _)))
  refine val_tendsto (fun x => ?_) (fun x => ?_)
  · simp only [lt_thermal_pos hd]
    exact fun lt => t.eventually (lt_mem_nhds lt)
  · have eq (ν : Measure ℝ) : thermal ν d < ↑x ↔ thermalZ ν d < Real.exp (x/d) := by
      rw [← not_le, le_thermal_pos hd, not_le]
    simp only [eq]
    exact fun lt => t.eventually (gt_mem_nhds lt)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Arith Filter
open scoped Ac _root_.Topology NNReal

open _root_.MeasureTheory

theorem Price.Heated.warm {C : Ac.{0}} [Tensor C] {H : Type}
    {p : Price C H} {x y} {f : Mor x y} {c d} {r} {μ : Measure ℝ}
    (h : p.Heated r c d f μ) (hr : 0 ≤ r) {t : ℝ}
    (k : μ (Set.Ioi t) = 0) :
    p.size c d f ≤ ↑(r * t) := by
  rw [Price.size,h.cost le_rfl, sub_self,zero_div,WithBot.coe_mul]
  exact mul_le_mul_of_nonneg_left (h.capped.thermal_zero_le.mpr k) (by exact_mod_cast hr)

namespace Folio

open CategoryTheory.Langlands

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] [SingAPI C]
  {x y : C} {F : Score (Sb x)} {G : Score (Sb y)}

theorem capped (hf : F.Bounded) (hg : G.Bounded) (f : Mor x y) :
    Capped (singLaw F G f) := by
  obtain ⟨a,h⟩ := bounded_iff.mp hf
  obtain ⟨b,k⟩ := bounded_iff.mp hg
  refine ⟨inferInstance, a+b, (singLaw_ceiling_iff ..).mpr ?_⟩
  have m : (aid _ ≫ₐ f ≫ₐ aid _).ScoreCost F G (a + (0+b)) :=
    h.1.seq ((Mor.scoreCost_zero f).seq k.2)
  simpa using m

theorem slide {x' y'} {F' G'} {i : IsoA x' x} {j : IsoA y' y} {a b : ℝ}
    (hf : F.Bounded) (hg : G.Bounded) (f : Mor x y)
    (h : Near i F' F a) (k : Near j G' G b) (t) :
    singCall F' G' (i.hom ≫ₐ f ≫ₐ j.inv) (t+(a+b)) ≤ singCall F G f t := by
  have u := hf.l2.l1
  have v := hg.l2.l1
  have u' := (h.bounded hf).l2.l1
  have v' := (k.bounded hg).l2.l1
  rw [add_left_comm]
  apply (singCall_seq u' u v' i.hom _ _ _).trans
  rw [(singCall_eq_zero_iff u' u _ _).mpr h.1,zero_add]
  apply (singCall_seq u v v' f j.inv _ _).trans
  rw [(singCall_eq_zero_iff v v' _ _).mpr k.2, add_zero]

theorem mild {z w : ℕ → C} {i : ∀ n, IsoA (z n) x} {j : ∀ n, IsoA (w n) y}
    {F' : ∀ n, Score (Sb (z n))} {G' : ∀ n, Score (Sb (w n))}
    (hf : F.Bounded) (hg : G.Bounded) (f : Mor x y)
    (h : ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ n, Near (i n) (F' n) F (a n))
    (k : ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n, Near (j n) (G' n) G (b n))
    {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) :
    Tendsto (fun n => ↑r * thermal (singLaw (F' n) (G' n) ((i n).hom ≫ₐ f ≫ₐ (j n).inv)) d)
      atTop (𝓝 (↑r * thermal (singLaw F G f) d)) := by
  obtain ⟨a,la,ha⟩ := h
  obtain ⟨b,lb,hb⟩ := k
  have hf' (n) := (ha n).bounded hf
  have hg' (n) := (hb n).bounded hg
  refine Tensor.tendsto_mul_price tendsto_const_nhds ?_ (.inr hr)
  refine heat (capped hf hg _) (fun n => capped (hf' n) (hg' n) _)
    (a := fun n => a n + b n) (by simpa using la.add lb) ?_
    (fun n => slide hf hg _ (ha n) (hb n)) ?_ hd
  · intro n t
    simpa using slide (hf' n) (hg' n) ((i n).hom ≫ₐ f ≫ₐ (j n).inv) (ha n).symm (hb n).symm t
  · intro n
    rw [singLaw_mass,singLaw_mass,Length.rk_epic_seq _ (i n).hom_isIso.epic,
      Length.rk_seq_monic _ _ (j n).inv_isIso.monic]

end Folio

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
