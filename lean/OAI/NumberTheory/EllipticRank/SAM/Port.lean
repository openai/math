module
public import OAI.NumberTheory.EllipticRank.SAM.Clock
public import OAI.NumberTheory.EllipticRank.SAM.Balance
public import OAI.NumberTheory.RankCircuits.SQ.RawPts

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX.Obj

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {I J : NSA.Obj.{0}}

/-- An internal permutation net. Vertices I, seed J. -/
abbrev Net (I J : NSA.Obj.{0}) := J ⟶ᵢ HPerm I

section
variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]

def variance (F : I → V.Flag) := ravg fun i => ravg fun i' => (F i).d (F i') ^ 2
def edge (p : Net I J) (F : I → V.Flag) :=
  ravg fun j => ravg fun i => (F i).d (F (p j i)) ^ 2

@[legal] theorem legal_variance : Legal (@variance G kx C) := by unfold variance; legal
@[legal] theorem legal_edge : Legal (@edge G kx C) := by unfold edge; legal

/-- Poincaré inequality on flags, up to negligible additive errors. -/
def Expands (d : G.R) (V : C.Obj) (p : Net I J) : Prop :=
  ∀ (F : I → V.Flag), Legal F → (∀ i, (F i).Within 0 1) →
    variance F ≤ₐ[d] 100 * edge p F
end

/-- Some short-seeded expanding permutation net exists.

Geo target: **failure** of this property. Thus in XTR one can
extract a non-expansion witness for a net of one's choice.
-/
def Port (c : Clock G) (V : C.Obj) : Prop :=
  ∃ (I J : NSA.Obj.{0}) (_ : Testable I) (_ : Testable J)
    (_ : Nonempty I) (_ : Nonempty J)
    (h s : ℕˢ), 2^50 ≤ h ∧ h ≤ c.q ∧ 2^40 * s ≤ h ∧
      hcard I = 2^h ∧ hcard J = 2^s ∧
      ∃ p : Net I J, Expands c.d V p

end OAI.NumberTheory.EllipticRank.SAM
