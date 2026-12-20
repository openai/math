module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Slide
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.BoxPrice
import OAI.NumberTheory.BSD.RADCOM.C02.Slide.Middle
import OAI.NumberTheory.BSD.RADCOM.C02.Slide.Copy

noncomputable section

open OAI.NumberTheory.RankCircuits NumberField MeasureTheory
open OAI.NumberTheory.RankCircuits.Momentum
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.BSD.RADCOM.CT.Slide
open Fan Dusk Rostrum

variable (a : Slide) (K : Type) [Field K] [NumberField K]

def shortPay := a.loss + a.bias K - a.charge + a.tariff K (a.site 1) + a.tariff K a.f
def longPay := a.charge - a.bias K
def backPay := a.tariff K (a.site 1 - a.f)
def fwdPay := a.tariff K (runup a.u • core - a.site 1)

variable {a} in
lemma Valid.sum_pay (ha : a.Valid) :
    a.shortPay K + a.longPay K + a.backPay K + 2 * a.fwdPay K ≤
      2 * runup a.u * a.quota K + 2 * a.loss := by
  rw [shortPay, longPay, backPay, fwdPay, map_sub, map_sub, map_smul, tariff_core, smul_eq_mul]
  linear_combination ha.loss_nonneg

variable {a K} {D : Deck} {p : Nat.Primes} {σ : K →+* Cp p} {s : ℝ} {α : Type}
variable [Finite α] [Nonempty α] [IsGalois ℚ K]
variable {x y : α → 𝓞 K} {state : Clock → Ledger D.S p α}

namespace Valid
variable (ha : a.Valid)
include ha

lemma f_ahead : a.Ahead a.f := fun _ h => (ha.cone_chain h).1

lemma site_ahead : a.Ahead (a.site 1) :=
  fun _ h => (ha.cone_chain h).1.trans (ha.cone_chain h).2.1

lemma backward : a.Ahead (a.site 1 - a.f) := by
  intro q h; rw [inner_sub_left]; exact sub_nonneg.mpr (ha.cone_chain h).2.1

lemma forward : a.Ahead (runup a.u • core - a.site 1) := by
  intro q h; rw [inner_sub_left]; exact sub_nonneg.mpr (ha.cone_chain h).2.2

variable (dvd : p.val ^ a.m ∣ a.side) (hs : 0 < s)
  (hy : Fits a.wide y) (paid : Paid D σ a.m a.cone a.zone state y)
  [BoxCopyAPI]
include dvd hs hy paid

lemma from_zero {v : Base} (hv : a.Ahead v) :
    blur state + haze (post D p (s • v) y) ≤
      blur state + cash (s * a.tariff K v) := by
  rw [← smul_eq_mul, ← map_smul]
  exact (stock_paid paid _).copy ha dvd (hv.smul hs) (hy.mono (by omega)) _ (sub_zero _)

lemma to_core [DigitAPI] [BranchAPI] :
    blur state + haze (post D p ((s * runup a.u) • core) y) ≤
      blur state + haze (post D p (s • a.site 1) y) + cash (s * a.fwdPay K) := by
  let t := post D p (s • a.site 1) y
  let V := blur state + haze t
  have h (v) : a.Stock D σ V (s • a.site 1) y v :=
    ((stock_paid paid _).more _).transfer (Has.last (blur state) t)
  have ge : blur state ≤ V := le_add_of_nonneg_right (token_nn _)
  rw [fwdPay, ← smul_eq_mul s (a.tariff K _), ← map_smul]
  exact (add_le_add ge le_rfl).trans
    ((h _).copy ha dvd (ha.forward.smul hs) (hy.mono (by omega)) _
      (by rw [smul_sub, smul_smul]))

end Valid

variable [DigitAPI] [BranchAPI]

/-- Long transaction extraction: mixed stamp supplies window branch demand.
Subtract y's branch demand to recover N. -/
lemma recover (paid : Paid D σ a.m a.cone a.zone state y) :
    Has (blur state + haze (a.bundle D p s x y))
      (a.holder D σ s x + a.mix D p s x y) := by
  let V := blur state + haze (a.bundle D p s x y)
  let g := s • a.site 1
  let j := s • (a.site 1 + a.f)
  let d := arrow a.window (s • a.f)
  have : Token (a.bundle D p s x y) := by unfold bundle; infer_instance
  have hb : Has V
      (post D p g x + post D p (s • a.site a.κ) x + post D p g y + post D p j (x+y)) :=
    Has.last (blur state) _
  have hy := hb.left.right
  have hg : Has V (post D p g (x+y)) :=
    (hb.left.left.left.add hy).mono
      (stamp_le_add _ _ _ fun _ _ hx hy => by rw [Pi.add_apply, Pi.add_apply, hx, hy])
  have hstock : a.Stock D σ V g y (s • a.f) :=
    ((stock_paid paid _).more _).transfer hy

  have i := a.window_licit (s • a.f)
  have mv : ∀ᵐ q ∂Λ Base, d q ≤ ((0:ℝ)⁺ - ⟪g-j,q⟫)⁺ := by
    refine .of_forall fun q => ?_
    unfold d arrow
    by_cases h : q ∈ a.window
    · have e : g-j = -(s • a.f) := by unfold g j; rw [smul_add]; abel
      rw [Set.indicator_of_mem h, e, inner_neg_left, posPart_zero, zero_sub, neg_neg]
      exact le_posPart _
    · rw [Set.indicator_of_notMem h]
      exact posPart_nonneg _

  have hs : Has V (branch D.frm σ g (x+y) a.m d) := by
    have h := (branchLaw D.frm σ).move j g (x+y) a.m Licit.zero i mv
    rw [(branchLaw D.frm σ).zero] at h
    exact (hb.right.add hg).mono h
  have hx : Has V (branch D.frm σ g x a.m d) := by
    have h := (branchLaw D.frm σ).add g (x+y) (-y) a.m i
    rw [add_neg_cancel_right, (branchLaw D.frm σ).neg g y a.m i] at h
    exact (hs.add hstock.br).mono h
  rw [holder_eq]
  exact (hx.add hb.left.left.right).add hb.right

lemma Valid.long [BoxPriceAPI] (ha : a.Valid)
    (dvd : p.val ^ a.m ∣ a.side) (hs : 0 < s) (hx : Fits a.side x)
    (paid : Paid D σ a.m a.cone a.zone state y) :
    blur state + haze (a.leg D σ s 1 x) + haze (a.mix D p s x y) ≤
      blur state + haze (a.bundle D p s x y) + cash (s * a.longPay K) := by
  have ge : blur state ≤ blur state + haze (a.bundle D p s x y) :=
    le_add_of_nonneg_right (by unfold bundle; exact token_nn _)
  rw [add_assoc, ← map_add]
  refine (add_le_add ge le_rfl).trans ((recover paid).purchase ?_)
  rw [add_right_comm (a.holder ..)]
  exact add_le_add (ha.long_ledger D σ dvd hs hx) le_rfl

namespace Valid
variable (ha : a.Valid) (hs : 0 < s)
include ha hs

omit [DigitAPI] [BranchAPI] in
lemma ax_depth :
    ∀ᵐ q ∂Λ Base, arrow (a.outskirts p) (s • a.f) q ≤
      ((0:ℝ)⁺ - ⟪s • a.site 1 - s • a.site a.κ, q⟫)⁺ := by
  refine .of_forall fun q => ?_
  by_cases h : q ∈ a.outskirts p
  · rw [arrow, Set.indicator_of_mem h, real_inner_smul_left]
    apply le_trans (mul_le_mul_of_nonneg_left (ha.f_off h.2) hs.le)
    rw [← smul_sub, real_inner_smul_left, inner_sub_left, site_inner, site_inner,
      add_sub_add_left_eq_sub, one_mul, posPart_zero, zero_sub,
      ← mul_neg, neg_sub, posPart_def, posPart_def,
      mul_max_of_nonneg _ _ hs.le, mul_zero]
  · rw [arrow, Set.indicator_of_notMem h]
    exact posPart_nonneg _

lemma stock_holder {V : Haze D.S p α} (hx : Has V (a.holder D σ s x)) :
    a.Stock D σ V (s • a.site 1) x (s • a.f) := by
  rw [holder_eq] at hx
  have hg : Has V (post D p (s • a.site 1) x) :=
    hx.left.mono ((branchLaw D.frm σ).stamp _ x a.m (a.window_licit _))
  refine ⟨fun k => ?_, hx.left⟩
  have h := axes_move D.frm p (s • a.site a.κ) (s • a.site 1) x k Licit.zero
    (a.outskirts_licit p (s • a.f)) (ha.ax_depth hs)
  rw [axes_zero] at h
  exact (hx.right.add hg).mono h

variable [BoxCopyAPI]
variable (dvd : p.val ^ a.m ∣ a.side) (hx : Fits a.side x) (hy : Fits a.wide y)
  (paid : Paid D σ a.m a.cone a.zone state y)
include dvd hx hy paid

/-- With N and y-stamp, obtain bundle at tariff of f. -/
lemma obtain_mix :
    blur state + haze (a.bundle D p s x y) ≤
      blur state + haze (a.holder D σ s x) + haze (post D p (s • a.site 1) y) +
        cash (s * a.tariff K a.f) := by
  let g := s • a.site 1
  let V := blur state + haze (a.holder D σ s x) + haze (post D p g y)
  have st : a.Stock D σ V g (x+y) (s • a.f) := by
    have stx : a.Stock D σ V g x (s • a.f) :=
      ha.stock_holder hs ((Has.last _ _).more _)
    exact stx.add ((((stock_paid paid _).more _).more _).transfer (Has.last _ _))
  have buy : V + haze (a.mix D p s x y) ≤ V + cash (s * a.tariff K a.f) := by
    rw [← smul_eq_mul, ← map_smul]
    refine st.copy ha dvd (ha.f_ahead.smul hs) ?_ _ ?_
    · exact (hx.add hy).mono (by have := ha.cover; omega)
    · rw [smul_add, add_sub_cancel_left]
  apply le_trans _ buy
  unfold V
  rw [add_assoc _ (haze (post ..)), add_assoc, ← map_add, ← map_add]
  refine add_le_add le_rfl (haze_mono ?_)
  rw [← add_assoc, bundle, holder_eq]
  exact add_le_add (add_le_add
    (add_le_add ((branchLaw D.frm σ).stamp _ x a.m (a.window_licit _)) le_rfl)
    le_rfl) le_rfl

omit ha hs dvd hx hy paid [DigitAPI] [BranchAPI] [BoxCopyAPI] in
private lemma settle {A : Type*} [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]
    [Purse A] {X P N Y S : A} {n y m : ℝ}
    (mix : X ≤ P + N + Y + cash m)
    (copy : P + Y ≤ P + cash y)
    (buy : N ≤ S + cash n) :
    X ≤ P + S + cash (n + y + m) := by
  rw [add_right_comm P N] at mix
  apply le_trans (mix.trans (add_le_add (add_le_add copy buy) le_rfl))
  rw [map_add, map_add]
  exact le_of_eq (by ac_rfl)

lemma short [BoxPriceAPI] [Density] :
    blur state + haze (a.bundle D p s x y) ≤
      blur state + haze (a.leg D σ s a.κ x) + cash (s * a.shortPay K) := by
  have h := haze_mono (ha.short_ledger D σ dvd hs hx)
  rw [map_add, haze_cash] at h
  rw [shortPay, mul_add, mul_add s (_ - _)]
  exact settle (ha.obtain_mix hs dvd hx hy paid)
    (ha.from_zero dvd hs hy paid ha.site_ahead) h

end Valid

end OAI.NumberTheory.BSD.RADCOM.CT.Slide

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Dusk

public theorem slide_provider [Density] [DigitAPI] [BranchAPI] [BoxCopyAPI]
    [BoxPriceAPI] : SlideAPI where
  licit a _ _ _ _ _ := a.depth_licit ..
  price ha _ _ _ _ D _ σ dvd d _ _ hs ht := ha.leg_price D σ dvd d hs ht
  rates a ha K _ _ _ _ :=
    ⟨a.shortPay K, a.longPay K, a.backPay K, a.fwdPay K, {
      sum := ha.sum_pay K
      coupled _ dvd _ hs _ _ _ hx hy paid :=
        ⟨ha.short hs dvd hx hy paid, ha.long dvd hs hx paid⟩
      copies _ dvd _ hs _ _ hy paid :=
        ⟨ha.from_zero dvd hs hy paid ha.backward, ha.to_core dvd hs hy paid⟩
    }⟩

end OAI.NumberTheory.BSD.RADCOM.CT
