module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Plan

/-!
# A shallow step
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

open Filter MeasureTheory Reading
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {N : Type}
variable {w : Window p N} {L : Type} [Finite L] [Nonempty L] {s : w.State L} {x : L → X}
variable {a : Apt N} {t : ℝ} {v : Plane}
local notation "R" => AinfC p
variable {I : Type} [Finite I]
variable (P : Plan p I X)

omit [Nonempty L] in
lemma gap_join {I : Type} [Fintype I] (s : w.State L) (z : I → w.State L) :
    w.gap s (⨆ i, z i) ≤ ∑ i, w.gap s (z i) := by
  suffices ∀ u : Finset I, w.gap s (u.sup z) ≤ ∑ i ∈ u, w.gap s (z i) by
    simpa [Finset.sup_eq_iSup] using this Finset.univ
  intro u; induction u using Finset.cons_induction with
  | empty =>
    rw [Finset.sup_empty,Finset.sum_empty]
    exact (show w.gap s ⊥ = 0 from State.Free.of_le bot_le).le
  | cons i u _ ih =>
    rw [Finset.sup_cons,Finset.sum_cons]
    exact (w.gap_sup_increment ..).trans
      (add_le_add le_rfl ((State.gapLim_mono le_sup_left le_rfl).trans ih))

namespace Plan

def letter (x : X) (i : I) : Set.range (P.y i) := ⟨P.y i x,x,rfl⟩

variable [Nontrivial N] [VerticalSystem]

def floor (s : w.State L) (a : Apt N) (t) (x : L → X) (q) :=
  P.base ((w.spectrum s).capacity a t x q)

def credit (s : w.State L) (a : Apt N) (t) (x : L → X) :=
  (w.spectrum s).profile a t x P.mark

lemma floor_credit (s : w.State L) (a t x q) :
    P.floor s a t x q ≤ P.credit s a t x q :=
  P.le_mark _

lemma floor_full (s : w.State L) (a t x q) :
    P.floor s a t x q = ⨅ i, (w.spectrum s).full a t x (P.y i) q := rfl

variable [TestAPI]

lemma measurable_floor (s : w.State L) (a t x) :
    Measurable (P.floor s a t x) := by
  simp only [show P.floor s a t x = _ from funext (P.floor_full s a t x), Spectrum.full]
  exact Measurable.iInf (fun i => Measurable.iInf fun k =>
    ((w.spectrum s).profile_lsc _ _ _ (valid_digit ..)).measurable)

lemma measurable_credit (s : w.State L) (a t x) :
    Measurable (P.credit s a t x) :=
  ((w.spectrum s).profile_lsc _ _ _ P.valid_mark).measurable

lemma floor_mono (hx : w.Held s (0,t) x) {s'} (hs : w.Free s' s) (a) {q} (hq : q ≠ 0) :
    P.floor s a t x q ≤ P.floor s' a t x q := by
  rw [floor_full,floor_full]; unfold Spectrum.full
  exact iInf_mono fun _ => iInf_mono fun _ => w.profile_mono hx hs a (valid_digit ..) hq

lemma credit_mono (hx : w.Held s (0,t) x) {s'} (hs : w.Free s' s) (a) {q} (hq : q ≠ 0) :
    P.credit s a t x q ≤ P.credit s' a t x q :=
  w.profile_mono hx hs a P.valid_mark hq

lemma site (hx : w.Held s (0,t) x)
    (h : w.Held s (a.atTime t v) (P.letter ∘ x)) (q) :
    target v q ≤ P.floor s a t x q := by
  rw [floor_full]
  refine le_iInf fun i => le_iInf fun k => ?_
  exact via_held hx _ h (fun y => (y i).val) k q

variable (o : Octave p) {g j : Plane → ℝ≥0∞}

/-- Available floors justify a joint charge for the column order. -/
lemma order_cost (hx : w.Held s (0,t) x)
    (mg : Measurable g)
    (hg : ∀ q ∈ o.band, g q ≤ P.floor s a t x q)
    (hj : ∀ q ∈ o.band, j q ≤ P.credit s a t x q) (h : g ≤ j)
    (hs : ∀ q, target v q - g q ≤ ENNReal.ofReal (Real.log p) ∨ j q = g q) :
    w.gap s (⨆ i, w.pull x (w.test a t (P.row i) (o.ask v))) ≤
      P.r * loss o v g + P.n * loss o v j := by
  have valid (i) : (P.row i).Valid := valid_amount ..
  refine (w.colength hx valid (fun _ => o.depth v)
    (fun _ => w.affordable_of_integrable hx (o.int v))).trans ?_
  rw [mul_loss _ (by simp),mul_loss _ (by simp),← lintegral_add_left (by fun_prop)]
  apply o.pay
  · intro q hq
    rw [Octave.ask,Set.indicator_of_mem hq]
    exact P.cost _ _ (hg q hq) (hj q hq) (h q) (hs q)
  · intro q hq
    simp [Octave.ask,hq,balls,(valid _).ball_top le_rfl]

variable [DigitLaws]

lemma remainder (hx : w.Held s (0,t) x)
    (h : ∀ i, w.Free s (w.pull x (w.test a t (P.row i) (o.ask v))))
    (hg : ∀ q ∈ o.band, g q ≤ P.floor s a t x q) :
    w.gap s (w.record (a.atTime t v) (P.letter ∘ x)) ≤
      (∑ᶠ i, ENNReal.ofReal (rate p (P.B i))) * loss o v g := by
  let _ := Fintype.ofFinite I
  let z i l := P.letter (x l) i
  rw [show P.letter ∘ x = fun l i => z i l from rfl, record_pi z,
    finsum_eq_sum_of_fintype,Finset.sum_mul]
  refine (gap_join ..).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (radix o hx (P.pos i) (P.boxed i) (residue_held o (h i))
    (z i) (fun _ _ hi => Subtype.ext hi)).trans ?_
  refine mul_le_mul' le_rfl (loss_anti o fun q hq => (hg q hq).trans ?_)
  rw [floor_full]; exact iInf_le _ i

lemma buy (hx : w.Held s (0,t) x)
    (mg : Measurable g)
    (hg : ∀ q ∈ o.band, g q ≤ P.floor s a t x q)
    (hj : ∀ q ∈ o.band, j q ≤ P.credit s a t x q) (h : g ≤ j)
    (hs : ∀ q, target v q - g q ≤ ENNReal.ofReal (Real.log p) ∨ j q = g q) :
    w.gap s (w.record (a.atTime t v) (P.letter ∘ x)) ≤
      P.fee * loss o v g + P.n * loss o v j := by
  let s' := s ⊔ ⨆ i, w.pull x (w.test a t (P.row i) (o.ask v))
  have ext : w.Free s' s := .of_le le_sup_left
  rw [fee,add_mul,add_right_comm]
  refine (w.gap_triangle s s' _).trans (add_le_add ?_ ?_)
  · exact (State.gapLim_sup ..).le.trans (P.order_cost o hx mg hg hj h hs)
  · refine P.remainder o (hx.mono ext) (fun i => ?_)
      (fun q hq => (hg q hq).trans (P.floor_mono hx ext a (o.ne hq)))
    exact State.Free.of_le (le_trans (le_iSup (fun i => w.pull x (w.test a t (P.row i) (o.ask v))) i) le_sup_right)

end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy
