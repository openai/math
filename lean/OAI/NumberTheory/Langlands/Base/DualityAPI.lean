module

public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.Base.Good
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Mirror

/-!
# Duality of bases, also with changes of arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith Cardinal

/-- The other base meets the same infinite size bounds. -/
def SizePreserved (A B : Base) : Prop :=
  ∀ κ, ℵ₀ ≤ κ → A.R.SizeLE κ → B.R.SizeLE κ

/-- Properties of duality. -/
class DualBaseAPI : Prop where
  exists_dual (A : Base) : ∃ B : Base, A.SizePreserved B ∧ ∃ r, A.Dual B r
  full {A B : Base} {r} : A.Dual B r → A.R.Full → B.R.Full
  trimmed {A B : Base} {r} : A.Dual B r → A.R.Trimmed → B.R.Trimmed
  ambient {A B : Base} {r} : A.Dual B r → A.R.Ambient → B.R.Ambient
  regular {A B : Base} {r} : A.Dual B r → A.Regular → B.Regular
  ordinary {A B : Base} {r} : A.Dual B r → A.Ordinary → B.Ordinary
  separates {A B : Base} {r D} : A.Dual B r → A.R.Full →
    A.R.SeparatesAbove D → B.R.SeparatesAbove D
  ec {A B : Base} {r Λ} : A.Dual B r → A.R.EC Λ → B.R.SizeLE Λ → B.R.EC Λ

/-- Including conjugation of changes of arithmetic. -/
class DualityAPI : Prop extends DualBaseAPI where
  scale {A B : Base} {r} (h : A.Dual B r) (c) :
    (A.scale c).Dual (B.scale c) (r.scale c)
  strong {A B A' B' : Base} {r s} (h : A.Dual A' r) (k : B.Dual B' s)
      {m : Map A.R B.R} (hm : m.Strong) (hp : A.Preserves B m) :
    ∃ n : Map A'.R B'.R, n.Strong ∧ A'.Preserves B' n ∧
      Nonempty (Conjugation r s m.toTMap n.toTMap)
  relay {I : Type} {U : UFrame I} {A A' : I → Base} {B B' : Base}
      {r : ∀ i, Reversal (A i).R (A' i).R} {s}
      (h : ∀ i, (A i).Dual (A' i) (r i)) (k : B.Dual B' s)
      (p : Relay U A B) :
    ∃ q : Relay U A' B', Nonempty (p.p.Mirror q.p (fun i => (r i).symm) s)

namespace DualBaseAPI

variable [DualBaseAPI] {A B : Base} {r : Reversal A.R B.R}

theorem good {D} (h : A.Dual B r) (hs : A.SizePreserved B) (ha : A.Good D) :
    B.Good D := by
  obtain ⟨hr, ⟨Λ, e⟩, hd, ho⟩ := good_iff.mp ha
  exact Base.good (regular h hr) (ec h e (hs Λ e.large.strongLimit.aleph0_le e.size))
    (separates h e.full hd) (ordinary h ho)

theorem valid (h : A.Dual B r) (hs : A.SizePreserved B) (ha : A.Valid) :
    B.Valid := by
  obtain ⟨_, hD⟩ := ha.exists_good
  exact (good h hs hD).valid

theorem haveDual : HaveDual where
  dual {A D} h := by
    obtain ⟨B, hs, r, hr⟩ := DualBaseAPI.exists_dual A
    exact ⟨B, good hr hs h, r, hr⟩

end DualBaseAPI
end OAI.NumberTheory.Langlands.Base
