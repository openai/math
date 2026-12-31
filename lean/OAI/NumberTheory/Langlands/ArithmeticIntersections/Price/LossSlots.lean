module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotPrism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Capture

/-!
# Arithmetic scalar slot loss

Packages the data needed to compute the loss explicitly on scalar
slots, using aperture at evaluations. Gives capture widths also.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Filter _root_.MeasureTheory

variable {R : Arith} [R.Coherent] {u : R.Place} {K : GField}

/-- Slot laws at one place, `σ` the sector at each evaluation. -/
structure LossSlots (s : Arith.Specialization u)
    (X : R.Bundle) (r w : ℝ) (P : Profile K.G → X.Cut)
    (σ : u.Eval → FinPlace K) : Prop extends IsSlots X r w P where
  prism {len} (hl : u.Focus len) : s.Prismatic len
  eval (e : u.Eval) : EvalSlot s e X r w P (σ e)
  sectors : (Set.range σ).Finite
  rules (e : u.Eval) : OverlapRules (σ e)

variable {s : Arith.Specialization u} {X : R.Bundle} {r w : ℝ}
    {P : Profile K.G → X.Cut} {σ : u.Eval → FinPlace K}

lemma EvalSlot.slotPrism {e : u.Eval} {v : FinPlace K}
    (h : EvalSlot s e X r w P v) (hp : IsSlots X r w P)
    {Z : Type} [Lattice Z] [Ranked Z] [BT Z] {o : Z}
    {p : Prism X.Cut o} (hm : s.PrismModel e.len X p) : SlotPrism r w P p v where
  toIsSlots := hp
  lengths d := (h.aperture d.property.le (hm d)).toApertureLengthsAt

namespace LossSlots

variable (h : LossSlots s X r w P σ)

include h

/-- Uniform depth over the evaluations. -/
lemma depth (a b : Profile K.G) :
    ∃ D, 0 ≤ D ∧ ∀ e, DepthBound (σ e) a b D := by
  have : Finite (Set.range σ) := h.sectors
  have hv (v : Set.range σ) : ∀ᶠ D in atTop, DepthBound v.val a b D := by
    obtain ⟨_,e,rfl⟩ := v
    obtain ⟨d,_,hd⟩ := (h.rules e).depth a b
    filter_upwards [eventually_ge_atTop d] with D hD
    exact fun z s t hs ht => (hd z s t hs ht).trans hD
  obtain ⟨D,hD,hv⟩ := ((eventually_ge_atTop 0).and (eventually_all.mpr hv)).exists
  exact ⟨D,hD,fun e => hv ⟨σ e,e,rfl⟩⟩

variable {ι : Type*} [Fintype ι] {a : ι → Profile K.G}

lemma captured_eval (ha : FitsTuple w a) (e : u.Eval)
    {D : ℝ} (hD : 0 ≤ D) (dep : DepthBound (σ e) (∑ i, a i) (∑ i, a i) D)
    {d : PosReal} (hd : Fintype.card ι * D < d.val) :
    s.Captured e.len d X (fun i => P (a i)) := by
  obtain ⟨_,_,_,_,_,_,_,hm⟩ := h.prism (.eval e) X
  have hs := (h.eval e).slotPrism h.toIsSlots hm
  rw [hm.captured]
  exact ⟨(hs.proper ha).finiteLoss, hs.stable (h.rules e) ha hD dep hd⟩

lemma captured (ha : FitsTuple w a)
    {D : ℝ} (hD : 0 ≤ D) (dep : ∀ e, DepthBound (σ e) (∑ i, a i) (∑ i, a i) D)
    {d : PosReal} (hd : Fintype.card ι * D < d.val) {len} (hl : u.Focus len) :
    s.Captured len d X (fun i => P (a i)) := by
  have hc e := h.captured_eval ha e hD (dep e) hd
  cases hl with
  | total => exact Arith.Specialization.captured_of_eval hc
  | eval e => exact hc e

lemma exists_capture (ha : FitsTuple w a) :
    ∃ d, ∀ {len}, u.Focus len → s.Captured len d X (fun i => P (a i)) := by
  obtain ⟨D,hD,dep⟩ := h.depth (∑ i, a i) (∑ i, a i)
  obtain ⟨d,hd⟩ := exists_gt ((Fintype.card ι : ℝ) * D)
  exact ⟨⟨d,(mul_nonneg (Nat.cast_nonneg _) hD).trans_lt hd⟩, h.captured ha hD dep hd⟩

lemma proper (ha : FitsTuple w a) {len} (hl : u.Focus len) :
    s.ProperLoss len X (fun i => P (a i)) := by
  obtain ⟨_,hc⟩ := h.exists_capture ha
  exact ⟨ha.indep h.toIsSlots, (hc hl).finite⟩

lemma eval_loss (ha : FitsTuple w a) (e : u.Eval) :
    s.evalLoss e X (fun i => P (a i)) = r * crossSum (σ e) a := by
  obtain ⟨_,_,_,_,_,_,_,hm⟩ := h.prism (.eval e) X
  exact (hm.loss _).trans (((h.eval e).slotPrism h.toIsSlots hm).loss (h.rules e) ha)

lemma loss (ha : FitsTuple w a) :
    s.loss X (fun i => P (a i)) = ∫ e, r * crossSum (σ e) a ∂u.law := by
  obtain ⟨_,hc⟩ := h.exists_capture ha
  simp_rw [← h.eval_loss ha]
  exact (s.loss_integral fun e => hc (.eval e)).symm

lemma cross_continuous (ha : FitsTuple w a) :
    Continuous (fun e => r * crossSum (σ e) a) := by
  obtain ⟨_,hc⟩ := h.exists_capture ha
  simp_rw [← h.eval_loss ha]
  exact s.loss_continuous fun e => hc (.eval e)

lemma cross_integrable (ha : FitsTuple w a) :
    Integrable (fun e => r * crossSum (σ e) a) u.law := by
  obtain ⟨_,hc⟩ := h.exists_capture ha
  simp_rw [← h.eval_loss ha]
  exact s.loss_integrable fun e => hc (.eval e)

end LossSlots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
