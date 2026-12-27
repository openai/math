module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Series
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Spend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Region.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.KernelDefs

/-! # Vertical series -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H

namespace BSD.FullSha.Terminal

variable {A : Arith} {V : A.C} {T : Tape A} {K : Level} {p : Nat.Primes}

variable [Shifts A]

/-- A series realizing charges along the pins. L upper delay,
η rounding mesh, ε band width; temperature D.z. -/
structure Vertical (Q : Pins K p → SimpleScore (Cut V)) (L η ε : ℝ) (D : Series T V) :
    Prop where
  flag : D.flag = spend (Region.pins A K p) Q L η D.z
  rules : D.Rules K p ε
  admits {M : A.C} [Neutral M] {u : Gate V M} (hu : ∀ v, u.Fixes (Q v)) : D.Admits u
  toll_top : D.toll ⊤ = D.z * ∑ v, v.mass * (Q v).trace
  size_wall {s a} {m : Profile} (hm : m.Regular K) (ha : D.z * min s L ≤ a - m.mu) :
    size (D.E s a ⊓ cylL (T.kernel a m) V) =
      (a - m.mu) * size (D.L s) + D.toll (D.L s)
  pin (s a) (v : Pins K p) {d : ℝ} (hd : 0 < d) :
    D.E s a ≤
      T.cut a ((D.z * d) • (Cell.place K v.val).pole) ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ (Q v).strict (-d)

variable {Q : Pins K p → SimpleScore (Cut V)} {L η ε : ℝ} {D : Series T V}

lemma Vertical.high (h : Vertical Q L η ε D) {s} (hs : L ≤ s) : D.L s = ⊤ := by
  rw [D.L_eq, h.flag, level_spend_high _ _ hs]

lemma Vertical.active (h : Vertical Q L η ε D) (hε : 0 ≤ ε)
    {s} (hs : D.Active ε s) : 0 ≤ s ∧ s < L + ε := by
  refine ⟨h.rules.active_nonneg hε hs, ?_⟩
  by_contra! h'
  exact hs ((h.high (by linarith)).trans (h.high (by linarith)).symm)

end BSD.FullSha.Terminal

end OAI.NumberTheory.BirchSwinnertonDyer
