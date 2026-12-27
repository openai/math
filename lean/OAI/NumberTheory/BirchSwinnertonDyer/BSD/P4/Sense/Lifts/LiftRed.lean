module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseDye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseRed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseAccessor

/-! Reductions of lifted maps. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
open LegTwist
variable {S} {x : Wrd I}
variable {d : SBase p I} {f : Sat S.mat S.mat d}

theorem Lifts.base_slice {g} (h : S.Lifts 1 f g) :
    f.append S.base.hom = (S.onSlice 0 g).prepend S.base.hom := by
  have a : (S.onSlice 0 g).append S.base.inv = f.prepend S.base.inv := by
    rw [S.base_inv, ← Sat.Sq.ofNat_iff, Splice.out0, Sat.ofNat_nat]
    exact ((h 0 _ S.clears_base ()).flip.relax _).flip
  refine Sat.ext fun x y hxy => ?_
  have e : (S.onSlice 0 g).app x y hxy ≫ S.base.inv.app y =
      S.base.inv.app x ≫ f.app x y hxy :=
    congrArg (fun k => k.app x y hxy) a
  rw [Sat.append_app, Sat.prepend_app, ← cancel_mono (S.base.inv.app y),
    Category.assoc, Category.assoc, e]
  simp

theorem Lifts.base {g} (h : S.Lifts 1 f g) : S.baseTxn.Rel S.baseTxn f g := by
  refine ⟨Txn.Fee.eq _ _, fun x y hxy => ?_⟩
  rw [baseTxn_app, baseTxn_app]
  have hΓ := congrArg Sat.Γ h.base_slice
  rw [Sat.Γ_append, Sat.Γ_prepend] at hΓ
  exact congrArg (fun k => k.app x y hxy) hΓ


theorem Lifts.red {g} (h : S.Lifts x f g) {n} (hn : n ≤ S.n)
    {f' : Sat (S.withN n).mat (S.withN n).mat d} {g'}
    (h' : (S.withN n).Lifts x f' g')
    (e : (S.matRed hn).Rel (S.matRed hn) f f') :
    (S.red hn x).Rel (S.red hn x) g g' := by
  exact Lifts.red_impl h hn h' e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
