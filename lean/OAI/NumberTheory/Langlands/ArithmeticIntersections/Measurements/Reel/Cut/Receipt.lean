module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Price

/-!
# Countable digit observations with finite total price
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Cut

open Digit Exposure Page MeasureTheory
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D]
local notation "R" => AinfC p
variable {N : Type} [Nontrivial N] [VerticalSystem]
variable {c : LocalScene p N} {a : Apt N} {t : ℝ}
variable (P : Cut p D) (a : Apt N) (t : ℝ)

def request : Request p N D P.I Unit where
  a := a
  t := t
  v := 0
  r i := (P.r i).reading
  f i q := ENNReal.ofReal (P.d i q)

local notation "M" => request P a t

omit [Nontrivial N] [VerticalSystem] in
lemma request_valid : (M).Valid :=
  ⟨⟨(),rfl⟩,fun _ => (P.r _).valid_reading, fun i => ExtendedTest.ofReal_lsc.mpr (P.valid i)⟩

variable (c : LocalScene p N)

omit [Nontrivial N] [VerticalSystem] in
lemma request_recs : (M).recs c = c.D.record (0,t) id := by
  simp [Request.recs,request,Apt.atTime]

lemma request_exact [TestAPI] : (M).exactObs c = P.state c a t := by
  rw [Request.exactObs, request_recs]
  exact congrArg (_ ⊔ ·) (iSup_congr fun i => c.etest_ofReal a t (P.r i).valid_reading (P.valid i))

def subcut (T : Finset (M).Snip) : Cut p D where
  I := T
  r z := P.r z.val.val.1
  d z := z.val.val.2.depth
  valid z := z.val.val.2.isDepth

lemma request_rough (T : Finset (M).Snip) :
    (M).rough c T = (P.subcut a t T).state c a t := by
  rw [Request.rough, request_recs, Finset.sup_eq_iSup]
  change _ = _ ⊔ ⨆ z : T, (M).clip c z
  rw [iSup_subtype]


lemma exact_price_eq [TestAPI] :
    (P.state c a t).val.price = ⨆ T, ((M).rough c T).val.price := by
  rw [← request_exact, Request.exact_eq _ (P.request_valid a t), State.val_sup, State.val_iSup,
    Probe.mul_iSup, Probe.price_iSup]
  rfl

lemma paid [TestAPI] (T : Finset (M).Snip) :
    (P.subcut a t T).bill + ((M).rough c T).gap ((M).exactObs c) ≤ P.bill := by
  rw [request_rough, request_exact]
  apply increment
  apply ae_of_all
  intro q u
  classical
  refine ⟨u.image (fun z => z.val.val.1), (le_kernel _).mpr fun z hz => ?_⟩
  let i := z.val.val.1
  refine (P.le_kernel.mp le_rfl i (Finset.mem_image_of_mem _ hz)).trans ?_
  have g := (P.r i).valid_reading
  rcases le_sup_iff.mp (depth_ofReal_le.mp (z.val.property q)) with h|h
  · exact g.anti h
  · exact le_top.trans (g.ball_top h).ge


theorem request_managed [SaveAPI] [PPower p D] (o : Copy.Octave p)
    (h : P.On o) (hb : P.bill ≠ ⊤) : (M).Managed := by
  refine ⟨P.request_valid a t, fun ε he => ?_⟩
  by_contra! fail
  obtain ⟨d,-⟩ := fail ∅
  have le : P.bill ≤ ⨆ T, (P.subcut a t T).bill := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, ← P.exact_price o h d a t, exact_price_eq]
    refine iSup_le fun T => ?_
    rw [request_rough, ← EReal.coe_toENNReal (nonneg ((P.subcut a t T).held d a t)),
      EReal.coe_ennreal_le_coe_ennreal_iff]
    exact ((P.subcut a t T).upper d a t).trans (le_iSup (fun t' => (P.subcut a t t').bill) T)
  have bound : (⨆ T, (P.subcut a t T).bill) + ε ≤ P.bill := by
    rw [ENNReal.iSup_add]
    refine iSup_le fun T => ?_
    obtain ⟨d,hd⟩ := fail T
    exact (add_le_add le_rfl hd.le).trans (P.paid a t d T)
  exact (ENNReal.lt_add_right hb he).not_ge ((add_le_add le le_rfl).trans bound)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Cut
