module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.CyclesAt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.DetOrbit

/-!
# Cyclic compensation

Determinant orbit per donor. For a lag displacement in high letters
(`k` turns), when the letters are restored, the state corresponding
to the creator in the turned configuration is the inverse move
on the original state `z`. In particular, if we then *subtract*
a displacement, the new state is obtained by a positive move.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable (g K)

/-- Determinant orbit data on the good open. -/
structure Galaxy where
  roots : Donor K → g.Emb → Fin g.n → ℂˣ
  orbit : ∀ d : Donor K, d.p ∉ g.S₀ → DetOrbit g.d (roots d)

namespace DetOrbit

variable {g K} {roots : g.Emb → Fin g.n → ℂˣ}
    (o : DetOrbit g.d roots) (d : Donor K)

/-- State that gives the creator after increasing by `k` turns
(when this restores the letters). -/
def refund (k : g.d.High → ℤ) : o.V :=
  o.move (-g.lapsAt d k) o.z

private lemma move_zero_apply (x) : o.move 0 x = x := by rw [o.move_zero]; rfl

private lemma move_add_apply (k l x) : o.move (k + l) x = o.move k (o.move l x) := by
  rw [o.move_add]; rfl

lemma refund_sub (k m) :
    o.refund d (k - g.turnsAt d m) = o.move m (o.refund d k) := by
  rw [refund, refund, g.lapsAt_sub, neg_sub, sub_eq_add_neg, move_add_apply]

lemma move_refund (k) : o.move (g.lapsAt d k) (o.refund d k) = o.z := by
  rw [refund, ← move_add_apply, add_neg_cancel, move_zero_apply]

lemma refund_const (k : ℤ) :
    o.refund d (fun _ => k) = o.z := by
  have h : o.move (-g.lapsAt d (fun _ => k)) = 1 :=
    o.move_whole (fun σ => -(k / (g.cyclesAt d σ : ℤ)))
  rw [refund, h]
  rfl

end DetOrbit

namespace Galaxy

variable {g K} (G : Galaxy g K)

abbrev refund (d : Donor K) (hd : d.p ∉ g.S₀) := (G.orbit d hd).refund d

end Galaxy
end OAI.NumberTheory.Langlands.ArithmeticShtukas
