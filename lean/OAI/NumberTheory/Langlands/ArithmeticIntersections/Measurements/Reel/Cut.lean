module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Identity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
# Countable collections of tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel

open ArithmeticGeometry.Langlands

open Digit Reading Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D]
local notation "R" => AinfC p
variable {N : Type} [Nontrivial N] [VerticalSystem]
variable {c : LocalScene p N} {a : Apt N} {t : ℝ}

structure Cut (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] [Finite D] where
  I : Type
  [countable : Countable I]
  r : I → Row p D
  d : I → Plane → ℝ
  valid : ∀ i, IsDepth (d i)

attribute [instance] Cut.countable

namespace Cut

variable (P : Cut p D)

def kernel (u : Finset P.I) (q) :=
  balls (fun i : u => (P.r i).reading) (fun i => P.d i q)

def fee (u : Finset P.I) (q) := boxOut p ⊤ (P.kernel u q)

def length (q) := ⨆ u, P.fee u q

def item (c : LocalScene p N) (a t) (i) := c.test a t (P.r i).reading (P.d i)

def state (c : LocalScene p N) (a t) :=
  c.D.record (0,t) id ⊔ ⨆ i, P.item c a t i

section
omit [VerticalSystem]

lemma le_kernel {u : Finset P.I} {q} {Z} :
    Z ≤ P.kernel u q ↔ ∀ i ∈ u, Z ≤ (P.r i).reading.ball (P.d i q) := by
  simp [kernel,balls]

lemma kernel_anti {u v} (h : u ⊆ v) (q) : P.kernel v q ≤ P.kernel u q :=
  P.le_kernel.mpr fun i hi => P.le_kernel.mp le_rfl i (h hi)

lemma fee_mono : Monotone P.fee :=
  fun _ _ h q => boxOut_mono le_rfl (P.kernel_anti h q)

lemma fee_le (u q) : P.fee u q ≤ P.length q := le_iSup (fun u => P.fee u q) u

@[fun_prop]
lemma measurable_fee (u) : Measurable (P.fee u) := by
  let C : Capacity p (D → R) := ⟨boxOut p ⊤, {⊤}, by simp [DirectedOn]⟩
  have hc := (C.continuous_balls (fun i : u => (P.r i).valid_reading)).measurable.comp
    (Measurable.of_eval (fun i : u => (P.valid i).measurable_posPart))
  convert hc using 1
  symm
  funext q
  unfold Function.comp fee kernel balls
  refine congrArg C (iInf_congr fun i => ?_)
  dsimp only
  rcases le_total 0 (P.d i q) with h|h
  · rw [posPart_eq_self.mpr h]
  rw [posPart_eq_zero.mpr h,(P.r i).valid_reading.ball_top h,
    (P.r i).valid_reading.ball_top le_rfl]

@[fun_prop]
lemma measurable_length : Measurable P.length := Measurable.iSup P.measurable_fee

def bill := ∫⁻ q, P.length q ∂Λ Plane

lemma bill_eq : P.bill = ⨆ u, ∫⁻ q, P.fee u q ∂Λ Plane :=
  lintegral_iSup_directed (fun i => (P.measurable_fee i).aemeasurable) P.fee_mono.directed_le

end

lemma held (c : LocalScene p N) (a t) :
    c.Held (P.state c a t) (0,t) id := c.held_iff.mpr le_sup_left

lemma item_le (c : LocalScene p N) (a t i) :
    P.item c a t i ≤ P.state c a t :=
  (le_iSup (P.item c a t) i).trans le_sup_right

end Cut

variable {s : State c.D.data D}

omit [Nontrivial N] [VerticalSystem] in
lemma nonneg (h : c.Held s (0,t) id) : 0 ≤ s.val.price :=
  (c.D.price_record_id _).symm.le.trans (Probe.price_mono (c.held_iff.mp h))

omit [Nontrivial N] [VerticalSystem] in
lemma price_gap (h : c.Held s (0,t) id) (s' : State c.D.data D) :
    s'.val.price.toENNReal ≤ s.val.price.toENNReal + s.gap s' := by
  by_cases hg : s.gap s' = ∞
  · simp [hg]
  have e := Probe.price_mono (Probe.gap_bound hg)
  rw [Probe.price_shift] at e
  have := EReal.toENNReal_le_toENNReal e
  simpa [State.gap,EReal.toENNReal_add (nonneg h) (EReal.coe_ennreal_nonneg _)] using this

variable [TestAPI]

namespace Cut
variable (P : Cut p D)

lemma state_le : P.state c a t ≤ s ↔
    c.Held s (0,t) id ∧
      ∀ i, ∀ᵐ q ∂Λ Plane, ENNReal.ofReal (P.d i q) ≤
        (c.spectrum s).profile a t id (P.r i).reading q := by
  simp only [state,sup_le_iff,iSup_le_iff,← c.held_iff,item,
    c.test_le_iff_id (P.r _).valid_reading (P.valid _),
    (c.spectrum s).accepts_iff (P.r _).valid_reading (P.valid _)]
  exact and_congr_right fun h => forall_congr' fun i => and_iff_right h

lemma credit {q : Plane} (hq : q ≠ 0) (u K) :
    P.fee u q + (c.spectrum (P.state c a t)).capacity a t id q K ≤
    boxOut p ⊤ (P.kernel u q ⊓ K) := by
  rw [← boxOut_add le_top inf_le_left,boxOut_inf_right]
  refine add_le_add le_rfl (Capacity.le_boxOut _ ?_ _)
  exact (Capacity.iInf_eq_zero ..).mpr fun i =>
    (Spectrum.le_profile _ (P.r _).valid_reading).mp (((c.test_le_iff_id
      (P.r _).valid_reading (P.valid _)).mp (P.item_le _ _ _ i)).2 q hq)

lemma gap_le (h : c.Held s (0,t) id) :
    s.gap (P.state c a t) ≤
    ⨆ u, ∫⁻ q, (c.spectrum s).capacity a t id q (P.kernel u q) ∂Λ Plane := by
  calc
    _ ≤ s.gap (s ⊔ ⨆ i, P.item c a t i) := State.gap_mono le_rfl
      (sup_le_sup (c.held_iff.mp h) le_rfl)
    _ ≤ _ := by
      rw [State.gap_sup,State.gap_iSup]
      refine iSup_mono fun u => ?_
      have := c.colength (a:=a) h (fun i : u => (P.r i).valid_reading) (fun i : u => P.valid i)
      simp only [State.pull_id] at this
      refine (State.gap_mono le_rfl ?_).trans this
      exact Finset.sup_le fun i hi => le_iSup_of_le (⟨i,hi⟩ : u) le_rfl

lemma gap_bill (h : c.Held s (0,t) id) :
    s.gap (P.state c a t) ≤ P.bill :=
  (P.gap_le h).trans (iSup_le fun u => lintegral_mono fun _ =>
    (Capacity.le_boxOut _ (Capacity.top _) _).trans (P.fee_le u _))

lemma upper (c : LocalScene p N) (a t) :
    (P.state c a t).val.price.toENNReal ≤ P.bill := by
  have h : c.Held (c.D.record (0,t) (id : D → D)) (0,t) id := c.held_iff.mpr le_rfl
  simpa [Scene.price_record_id] using (price_gap h _).trans
    (add_le_add le_rfl (P.gap_bill (a:=a) h))

/-- If Q includes P, incremental bound. -/
lemma increment (Q : Cut p D) (c : LocalScene p N) (a t)
    (h : ∀ᵐ q ∂Λ Plane, ∀ u, ∃ v, Q.kernel v q ≤ P.kernel u q) :
    P.bill + (P.state c a t).gap (Q.state c a t) ≤ Q.bill := by
  classical
  refine (add_le_add le_rfl (Q.gap_le (P.held c a t))).trans ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun w => ?_
  rw [bill,← lintegral_add_left P.measurable_length]
  apply lintegral_mono_ae
  filter_upwards [Λ_ae_ne_zero,h] with q hq e
  rw [length,ENNReal.iSup_add]
  refine iSup_le fun u => ?_
  obtain ⟨v,hv⟩ := e u
  exact (P.credit hq ..).trans ((boxOut_mono le_rfl (le_inf
    ((Q.kernel_anti Finset.subset_union_left _).trans hv)
    (Q.kernel_anti Finset.subset_union_right _))).trans (Q.fee_le (v ∪ w) q))

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel
