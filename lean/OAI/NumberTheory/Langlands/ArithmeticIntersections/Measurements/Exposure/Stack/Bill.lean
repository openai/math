module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request.Fair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Cut.Receipt

/-!
# Extended depth lists and finiteness
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Reel Digit MeasureTheory
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D] {N I : Type}

/-- Extended thresholds; counted individually, not assuming finite total cost. -/
structure Stack (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] [Finite D] (I : Type) where
  r : I → Row p D
  f : I → Plane → ℝ≥0∞
  lsc i : LowerSemicontinuous (f i)

namespace Stack

variable (B : Stack p D I)

def request (a : Apt N) (t : ℝ) : Request p N D I Unit where
  a := a
  t := t
  v := 0
  r i := (B.r i).reading
  f := B.f

variable (a : Apt N) (t : ℝ)

lemma request_valid : (B.request a t).Valid :=
  ⟨⟨(),rfl⟩,fun _ => (B.r _).valid_reading,B.lsc⟩

variable [Countable I]

def cut : Cut p D where
  I := I × ℕ
  r x := B.r x.1
  d x := ExtendedTest.clip (B.f x.1) x.2
  valid x := ExtendedTest.depth_clip (B.lsc x.1) x.2

lemma onCut (o : Copy.Octave p) (h : ∀ i, ∀ q ∉ o.band, B.f i q = 0) :
    B.cut.On o := by
  intro i q hn
  change ExtendedTest.clip _ _ _ ≤ 0
  simp [ExtendedTest.clip,h _ q hn]

variable (c : LocalScene p N)


omit [Countable I] in
lemma request_recs :
    (B.request a t).recs c = c.D.record (0,t) id := by
  simp [Request.recs,request,Apt.atTime]

variable [Nontrivial N] [VerticalSystem]

lemma request_exact :
    (B.request a t).exactObs c = B.cut.state c a t := by
  rw [Request.exactObs,request_recs]
  apply congrArg (_ ⊔ ·)
  change (⨆ i, ⨆ n, B.cut.item c a t (i,n)) = _
  rw [iSup_prod']
  rfl

variable (o : Copy.Octave p) (h : B.cut.On o)
variable [SaveAPI] [PPower p D]
include h

theorem price :
    ((B.request a t).exactObs c).val.price = B.cut.bill := by
  rw [request_exact]
  exact B.cut.exact_price o h c a t

theorem bill_fin [Finite I]
    (hi : ∀ i, (∫⁻ q, B.f i q ∂Λ Plane) < ∞)
    (d : LocalScene p N) (ap : Apt N) : B.cut.bill < ∞ := by
  let := Fintype.ofFinite I
  have g := Request.gap_all d (B.request_valid ap 0) ∅ (fun _ => ∅) (by simp)
  rw [Request.rough, Finset.sup_empty, sup_bot_eq, request_recs] at g
  have k := (price_gap (d.held_iff.mpr le_rfl) _).trans (add_le_add le_rfl g)
  rw [B.price _ _ _ o h,Scene.price_record_id,EReal.toENNReal_zero,zero_add,
    EReal.toENNReal_coe] at k
  refine k.trans_lt (ENNReal.sum_lt_top.mpr fun i _ => ?_)
  rw [Request.deficit,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((lintegral_mono fun _ => tsub_le_self).trans_lt (hi i))

theorem request_managed (fin : B.cut.bill ≠ ⊤) :
    (B.request a t).Managed := by
  refine ⟨B.request_valid a t, fun ε he => ?_⟩
  obtain ⟨T,hT⟩ := (B.cut.request_managed a t o h fin).approx ε he
  let send (z : (B.cut.request a t).Snip) : (B.request a t).Snip :=
    ⟨(z.val.1.1,z.val.2), z.property.trans (fun q => by
      change ENNReal.ofReal (ExtendedTest.clip _ _ _) ≤ B.f _ _
      rw [ExtendedTest.ofReal_clip]
      exact min_le_left ..)⟩
  classical
  refine ⟨T.image send, fun d => ?_⟩
  rw [request_exact, ← Cut.request_exact, Request.rough, request_recs, Finset.sup_image]
  apply (State.gap_mono _ le_rfl).trans (hT d)
  rw [Request.rough,Cut.request_recs]
  exact le_rfl

end Stack
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
