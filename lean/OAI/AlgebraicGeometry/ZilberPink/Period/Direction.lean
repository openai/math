module

public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorConnection
import OAI.AlgebraicGeometry.ZilberPink.Period.Place
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Evaluation
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Field
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.StandardInt
import OAI.NumberTheory.Transcendence.Deep.RZ.Hensel
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# External differentiation along a base point

Relates a direction given by an external derivation
to an internal dual-number tip. Credits as throughout;
in particular using Deep.RZ.Hensel's dual-number Taylor formula.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates MvPolynomial
open scoped DualNumber

@[expose] def shadowTip {i : Type} (x d : i → ℂ) : i → ℂ[ε] :=
  fun a => (x a, d a)

theorem shadowTip_eval {i : Type} [Fintype i] (x d : i → ℂ) (p : MvPolynomial i ℂ) :
    aeval (shadowTip x d) p = (p.eval x, ∑ a, (pderiv a p).eval x * d a) :=
  Hensel.dual_taylor (RingHom.id _) p x d

lemma psize_degree : ∀ᵂ M, ∀ {m : ★ ℕ}, Standard m →
    ∀ {i : ★ FI} {p : ReturnEstimates.MP i}, ☆(PSize m p) → LimitedDegree p := by
  eventually M =>
  intro m hm i p hp
  apply hm.of_le
  transfer [hp]
  exact hp.degree

lemma psize_kill : ∀ᵂ M, ∀ {m : ★ ℕ}, Standard m →
    ∀ {i : ★ FI} {p : ReturnEstimates.MP i}, ☆(PSize m p) →
      Coeffs (IsAlgebraic ℚ) p := by
  eventually M =>
  intro m hm i p hp d
  have := ‡book
  apply ((‡ReturnEstimates.small_iff) (x := _)).mp
  refine smallCost_of_fits ?_ hm.limited hm.limited
  transfer [hp]
  exact hp.cost _

lemma psize_der : ∀ᵂ M, ∀ {m : ★ ℕ}, Standard m →
    ∀ {i : ★ FI}, Standard ☆(Fintype.card i) →
    ∀ (D : Derivation ℚ (★ ℂ) (★ ℂ)) {x d : ReturnEstimates.Space i},
      (∀ a, D (atIdx x a) = atIdx d a) →
    ∀ {p : ReturnEstimates.MP i}, ☆(PSize m p) →
      D (p.eval x) = ☆((aeval (shadowTip x d) p).snd) := by
  eventually M =>
  intro m hm i hi D x d h p hp
  refine (‡mv_deriv_eval hi D h (‡psize_degree hm hp)
    ((‡psize_kill hm hp).mono (fun _ => FieldDerivation.deriv_zero_of_isAlgebraic D))).trans ?_
  transfer
  rw [shadowTip_eval]
  rfl

@[expose] def Direction [M : World] [Arith M] (X : InternalSystem)
    (D : Derivation ℚ (★ ℂ) (★ ℂ)) (x d : X.Place) : Prop :=
  ∀ z w : ★ ℂ, ☆(∃ a, z = x a ∧ w = d a) → D z = w

lemma Direction.der : ∀ᵂ M, ∀ {X : InternalSystem} {m : ★ ℕ}, Standard m → ☆(X.X.Size m) →
    ∀ {D} {x d}, Direction X D x d →
      ∀ z w : ★ ℂ, ☆(∃ p, PSize m p ∧ z = eval x p ∧
        w = (aeval (shadowTip x d) p).snd) → D z = w := by
  eventually M =>
  intro X m hm hs D x d hd z w e
  obtain ⟨p, hp⟩ : ∃ p : ReturnEstimates.MP X.index, ☆(PSize m p ∧ z = eval x p ∧
      w = (aeval (shadowTip x d) p).snd) := by transfer [e]; exact e
  have h := ‡psize_der hm (p := p) (by
    apply hm.of_le
    transfer [hs]
    exact hs.index) D (x := ✧x) (d := ✧d) (fun a => hd _ _ (by transfer; exact ⟨a,rfl,rfl⟩))
  refine (congrArg D ?_).trans ((h ?_).trans ?_)
  all_goals transfer [hp]
  · exact hp.2.1
  · exact hp.1
  · exact hp.2.2.symm

lemma Direction.tip : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X →
    ∀ {D} {x d}, Direction X D x d → ☆(x ∈ X.X.base) →
    ☆(X.X.HasTip (shadowTip x d)) := by
  eventually M =>
  rintro X ⟨m,hm,hs⟩ D x d hd hx
  have k (w : ★ ℂ) (hw : ☆(∃ p, PSize m p ∧ (0 : ℂ) = eval x p ∧
      w = (aeval (shadowTip x d) p).snd)) : w = 0 :=
    (‡Direction.der hm hs hd 0 w (by transfer [hw]; exact hw)).symm.trans (_root_.map_zero D)
  transfer [hs, hx, k]
  obtain ⟨s, rfl⟩ := X.X.mem_base_iff.mp hx
  apply hs.tip
  intro p hp
  ext
  · rw [shadowTip_eval]
    exact hp.2 s
  · exact k _ ⟨p,hp.1,(hp.2 s).symm,rfl⟩

end OAI.AlgebraicGeometry.ZilberPink.Period
