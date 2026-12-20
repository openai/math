module

public import OAI.NumberTheory.BSD.RADCOM.C02.Money
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs

import OAI.NumberTheory.HeckeWeil.T.Norm.Mixed

/-!
# Soft maxima (log-sum-exp) of money

`lse s p`: soft maximum at width `s` (nonnegative).
`bill_soft` commutes this with billing. Uses the width Lipschitz
constant log(arity), adequate since the arity is fixed.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Money

open Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)

variable {I A : Type*} [Fintype A] {U : Ultrafilter I} {s : ℝ}

public theorem bill_surj (U : Ultrafilter I) : Function.Surjective (bill U) := by
  rintro (_|x)
  · exact ⟨fun _ => ⊥, bill_eq_bot.mpr (Eventually.of_forall fun _ => rfl)⟩
  · obtain ⟨f, he⟩ := mk_surj U x
    exact ⟨_, (bill_coe U f).trans (congrArg _ he)⟩

/-- Soft maximum on money. -/
public def lse (s : ℝ) (p : A → WithBot (Money U)) : WithBot (Money U) :=
  bill U fun i => soft s fun a => (bill_surj U (p a)).choose i

private theorem mono0 (hs : 0 ≤ s) {p q : A → I → WithBot ℝ}
    (h : ∀ a, bill U (p a) ≤ bill U (q a)) :
    bill U (fun i => soft s fun a => p a i) ≤ bill U (fun i => soft s fun a => q a i) :=
  bill_le.mpr fun ε he => (eventually_all.mpr fun a => bill_le.mp (h a) ε he).mono fun _ hi => by
    rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
    exact OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono hs hi

public theorem lse_bill (hs : 0 ≤ s) (p : A → I → WithBot ℝ) :
    lse s (fun a => bill U (p a)) = bill U (fun i => soft s fun a => p a i) :=
  le_antisymm (mono0 hs fun _ => (bill_surj U _).choose_spec.le)
    (mono0 hs fun _ => (bill_surj U _).choose_spec.ge)

/-- Cf. `OAI.NumberTheory.HeckeWeil.T.Price.soft_raise`. -/
private theorem raise {t d : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d) (h : s ≤ t + d)
    (f : A → WithBot ℝ) :
    soft s f ≤ soft t f + ↑(d * Real.log (Fintype.card A)) := by
  have k := OAI.NumberTheory.HeckeWeil.T.soft_subadditive ht hd f (fun _ => 0)
  simp only [add_zero] at k
  refine (OAI.NumberTheory.HeckeWeil.T.soft_mono_width hs h f).trans (k.trans (add_le_add_right ?_ _))
  cases isEmpty_or_nonempty A
  · simp
  · simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const]

public theorem bill_soft {w : I → ℝ} (hw : ∀ᶠ i in U, 0 ≤ w i)
    (lim : Tendsto w U (𝓝 s)) (p : I → A → WithBot ℝ) :
    bill U (fun i => soft (w i) (p i)) = lse s (fun a => bill U (fun i => p i a)) := by
  have hs := ge_of_tendsto lim hw
  let err : I → ℝ := fun i => |w i - s| * Real.log (Fintype.card A)
  have e0 : bill U (fun i => (err i : WithBot ℝ)) = 0 := by
    rw [bill_coe, ← WithBot.coe_zero, WithBot.coe_eq_coe, mk_zero]
    simpa only [sub_self, abs_zero, zero_mul] using
      ((lim.sub_const s).abs.mul_const (Real.log (Fintype.card A)))
  have bound {p q : I → WithBot ℝ} (h : ∀ᶠ i in U, p i ≤ q i + err i) :
      bill U p ≤ bill U q := by
    simpa only [bill_add, e0, add_zero] using bill_mono h
  rw [lse_bill hs]
  exact le_antisymm
    (bound <| hw.mono fun _ hi => raise hi hs (abs_nonneg _) (by
      rw [← sub_le_iff_le_add']
      exact le_abs_self _) _)
    (bound <| hw.mono fun _ hi => raise hs hi (abs_nonneg _) (by
      rw [← sub_le_iff_le_add', abs_sub_comm]
      exact le_abs_self _) _)

omit [Fintype A] in
public theorem joint_bill (p : A → WithBot (Money U)) :
    ∃ q : A → I → WithBot ℝ, p = fun a => bill U (q a) :=
  ⟨fun a => (bill_surj U (p a)).choose, funext fun a => (bill_surj U (p a)).choose_spec.symm⟩

public theorem lse_mono (hs : 0 ≤ s) {p q : A → WithBot (Money U)}
    (h : ∀ a, p a ≤ q a) : lse s p ≤ lse s q := by
  obtain ⟨p,rfl⟩ := joint_bill p
  obtain ⟨q,rfl⟩ := joint_bill q
  rw [lse_bill hs, lse_bill hs]
  exact mono0 hs h

public theorem lse_add_const (hs : 0 ≤ s) (p : A → WithBot (Money U)) (x : WithBot (Money U)) :
    lse s (fun a => p a + x) = lse s p + x := by
  obtain ⟨p,rfl⟩ := joint_bill p
  obtain ⟨x,rfl⟩ := bill_surj U x
  simp only [← bill_add, lse_bill hs, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]

public theorem le_lse (hs : 0 ≤ s) (p : A → WithBot (Money U)) (a : A) : p a ≤ lse s p := by
  obtain ⟨p,rfl⟩ := joint_bill p
  rw [lse_bill hs]
  exact bill_mono (Eventually.of_forall fun i => OAI.NumberTheory.ExtendedRiemannHypothesis.le_soft hs (fun b => p b i) a)

public theorem lse_eq_bot (hs : 0 ≤ s) (p : A → WithBot (Money U)) :
    lse s p = ⊥ ↔ ∀ a, p a = ⊥ := by
  obtain ⟨p,rfl⟩ := joint_bill p
  simp only [lse_bill hs, bill_eq_bot, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_eq_bot, eventually_all]

public theorem lse_const [Nonempty A] (hs : 0 ≤ s) (x : WithBot (Money U)) :
    lse s (fun _ : A => x) = x + ↑(cast U (s * Real.log (Fintype.card A))) := by
  obtain ⟨x,rfl⟩ := bill_surj U x
  rw [lse_bill hs (fun _ => x)]
  simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, bill_add, bill_coe, mk_const]

public theorem lse_le (hs : 0 ≤ s) {p : A → WithBot (Money U)} {x : WithBot (Money U)}
    (h : ∀ a, p a ≤ x) :
    lse s p ≤ x + ↑(cast U (s * Real.log (Fintype.card A))) := by
  cases isEmpty_or_nonempty A
  · rw [(lse_eq_bot hs p).mpr (fun a => isEmptyElim a)]
    exact bot_le
  · rw [← lse_const hs]
    exact lse_mono hs h

end OAI.NumberTheory.BSD.RADCOM.Money
