module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Temperature
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.OppositeReturns
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.TestTransfer

/-!
# Polar impossibility
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid

lemma surf [M : World] [Arith M] {k r : ★ℝ} (hk : Huge k)
    (h : ∀ n : ℕ, r ≤ sExp (-((n:★ℝ)*k))) : Surf k r := by
  rintro y hy ⟨n,g⟩
  apply (mul_le_mul_of_nonneg_right (h (n+1)) hy).trans_lt
  rw [RealAPI.exp_neg, RealAPI.exp_nat_mul,
    inv_mul_lt_iff₀ (pow_pos hk.exp.pos _), mul_one]
  exact g.trans_lt (pow_lt_pow_right₀ hk.exp.one_lt (by omega))

lemma finds_sign : ∀ᵂ M, ∀ {Z : ★Hall} {b : PacketSteps Z bitIx}
    {k η r : ★ℝ} {y z : ★ℂ}, ☆(Echo z k η r b y) →
    ∀ a, ∃ l, ∀ p : CardAt (register b) l,
      cnorm (autApp (cardAut p) y - polarity z a) ≤ r := by
  eventually M =>
  intro Z b k η r y z h a
  cases a <;> simp only [polarity,Bool.false_eq_true, ↓reduceIte] <;> transfer [h]
  · refine ⟨false, fun p => ?_⟩
    simpa [dist_eq_norm] using h.1.dist_le p
  refine ⟨true, fun p => ?_⟩
  simpa [dist_eq_norm] using h.1.dist_le p

lemma perched_fixed : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem}, Scope X → ∀ {e : ★TensorExpr} [Finite (X.track e).E], Standard ☆(stock e) →
    ∀ {s : Head X}, ☆(X.X.Here s) →
    ∀ {Z : ★Hall} {f : ★(Pass Z X.X.H)}, ☆(PointContext X.X s f) →
    ∀ {v : IntegralColumns X e}, ☆(FixesTensor (X.X.V.fiber s).mt e v) →
    ∀ {I : Ix} {b : PacketSteps Z I} a p,
      (jumpMove X e (ride X f b a p)).val * (lone _ v).map oil = (lone _ v).map oil := by
  eventually M =>
  intro _ _ _ X sc e _ std s here Z f perch v keeps I b a p
  obtain ⟨m,C,bay,lift,-⟩ :=
    ‡singleton_bay (f:=f) (by transfer [perch]; exact perch.1)
      (by transfer [perch];exact perch.2.1)
      (by transfer [perch];exact perch.2.2) here
  have w := ‡whole sc std bay (v:=v) (by transfer [keeps,lift];rwa [lift])
  have g := sc.good
  unfold jumpMove lone oil
  lin_transfer [g,w]
  intro g w
  erw [toHop_move g]
  ext i j; exact congrFun (w _) i

def Twins [M : World] [Arith M] (X : InternalSystem) (s : Head X) (k : ★ℝ) (z : ★ℂ) :=
  ∃ e : ★TensorExpr, Standard ☆(stock e) ∧
    ∃ i j : (X.track e).E, i ≠ j ∧
      ∀ b, ∃ v : IntegralColumns X e, ☆(TransverseCoordinate X.X s e i j ⬡(polarity z b) v) ∧ Subpower k ☆(‖v‖)

lemma polar : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem}, Scope X → ∀ {s : Head X}, ☆(X.X.Here s) →
    ∀ {k η r : ★ℝ} {z : ★ℂ},
    Huge k → ReturnEstimates.Pays (i:=X.index) (.low k) ☆(X.X.place s) →
    Twins X s k z → Limited η → 0 < st η → Surf k r →
    sExp (-(sSqrt k)) ≤ cnorm z → cnorm z ≤ sExp (sSqrt k) →
    (∀ E : ★ (IntermediateField ℚ ℂ),
      ☆(FiniteDimensional ℚ E) → ☆(Complex.I ∈ E) →
      Subpower k ☆(Module.finrank ℚ E : ℝ) → ☆(ReturnEstimates.OppositeSupply E z k η r)) →
    False := by
  eventually M =>
  intro _ _ _ X sc s here k η r z hk pay twins lim pos surf lo hi opp
  obtain ⟨Z,f,perch,toll⟩ := ‡perch sc.good sc.limited hk pay
  have light : Subpower k ☆(Real.log (2 + ‖X.X.place s‖)) :=
    toll.of_le (by transfer; exact le_trans (le_max_right ..) (le_max_right ..))
  have sup := opp ☆Z.E (by transfer; infer_instance) (by transfer [perch];exact perch.2.1)
    (toll.of_le (by transfer;exact le_trans (le_max_right ..) (le_max_left ..)))
  obtain ⟨b,y,h⟩ : ∃ (b : PacketSteps Z bitIx) (y : ★ℂ), ☆(Echo z k η r b y) := by
    transfer [sup,perch];exact echo perch.1 sup
  have := ‡finite_index sc.limited
  obtain ⟨_,_,_,K,hy,call⟩ := ‡blades perch here hk pay lim pos h
  obtain ⟨e,std,i,j,ne,cork⟩ := twins
  choose v cv sm using cork
  have := ‡finite_track sc.limited sc.good std
  obtain ⟨R⟩ := ‡receiver sc std
  have home a p : landing X (ride X f b a p) = s := by
    transfer [perch,h]
    change f.lift (b.plays p) = s
    rw [h.2.2,perch.2.2]
  refine quarrel R call (y:=⟨y,hy⟩)
    (‡deepLow sc.good sc.limited std here hk light lo hi) ne
    (fun a => ‡ribbon R (cv a) (sm a)) ?_ home ?_ ?_
  · intro a p; apply light.of_le; transfer [home a p]
    rename_i e; rw [e]
  · intro a p t
    exact ‡perched_fixed sc std here perch
      (by have c := cv t; transfer [c]; exact c.keeps) a p
  intro a
  obtain ⟨l,u⟩ := ‡finds_sign h a
  exact ⟨l,fun p => surf.mono (u p)⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
