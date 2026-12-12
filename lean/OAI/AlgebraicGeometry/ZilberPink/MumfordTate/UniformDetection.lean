module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Detector
public import OAI.AlgebraicGeometry.ZilberPink.Period.LimitedSize
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Detection

/-! # Detector stock -/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open Nonstandard

lemma elim_std :
    ∀ᵂ M, ∀ {n d : ★ℕ}, Standard n → Standard d → Standard ☆(A3.elimBound n d) := by
  eventually M =>
  intro n d hn hd
  have k := ‡standard_pow ((standard_ofNat 2).mul hd)
    ((standard_ofNat 4).mul (hn.add (standard_ofNat 2)))
  apply (congrArg Standard _).mp (‡standard_pow ((k.add hd).add standard_one) hn)
  transfer; rfl

lemma connected_std :
    ∀ᵂ M, ∀ {n d : ★ℕ}, Standard n → Standard d → Standard ☆(A3.connectedBound n d) := by
  eventually M =>
  intro n d hn hd
  have t := hn.pow 2
  apply (congrArg Standard _).mp (‡elim_std ((standard_ofNat 4).mul t)
    ((standard_ofNat 3).add (((standard_ofNat 2).mul t).mul hd)))
  transfer; rfl

lemma yard_std :
    ∀ᵂ M, ∀ {n d : ★ℕ}, Standard n → Standard d → Standard ☆(yardstick n d) := by
  eventually M =>
  intro n d hn hd
  have two := standard_ofNat 2
  have w := (((((standard_ofNat 5).mul hn).add two).mul (‡connected_std hn hd))).add standard_one
  have p := ‡standard_pow (hn.add two) w
  have r := ((((w.add standard_one).mul p).add standard_one).add standard_one)
  apply (congrArg Standard _).mp ((r.mul (p.add standard_one)).add standard_one)
  transfer; rfl

lemma limit_std :
    ∀ᵂ M, ∀ {n d : ★ℕ}, Standard n → Standard d → Standard ☆(sweepLimit n d) := by
  eventually M =>
  intro n d hn hd
  have two := standard_ofNat 2
  have w := ‡yard_std hn hd
  have s := (w.add (((standard_ofNat 7).mul (w.mul hd)).add standard_one)).add standard_one
  have t := two.mul (‡standard_pow (hn.add two) s)
  apply (congrArg Standard _).mp (((t.add standard_one).add s).add standard_one)
  transfer; rfl

public theorem sweep_std :
    ∀ᵂ M, ∀ (A : InternalSystem), ☆(A.X.Good) → ☆(A.X.HasTate) → LimitedSize A →
      ∃ e : ★ TensorExpr, ☆(HasDetector A.X e) ∧ Standard ☆(stock e) := by
  eventually M =>
  intro A g h l
  obtain ⟨e,s,b⟩ : ∃ e : ★ TensorExpr, ☆(HasDetector A.X e) ∧ ☆(stock e) ≤
      ☆(sweepLimit (Fintype.card A.X.n) A.X.bud) := by
    transfer [g,h]
    exact sweep g h
  refine ⟨e,s, Standard.of_le ?_ b⟩
  apply (congrArg Standard _).mp (‡limit_std (‡LimitedSize.rank l) (‡LimitedSize.bud l))
  transfer; rfl

public theorem sweep_exists {i : FI} (X : AffineSystem i)
    (g : X.Good) (t : X.HasTate) : ∃ e, HasDetector X e :=
  let ⟨_,s,_⟩ := sweep g t
  ⟨_,s⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
