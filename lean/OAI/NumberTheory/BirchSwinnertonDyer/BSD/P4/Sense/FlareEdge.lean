module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Flare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BrumePin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Horizon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Passage.FlareEdgeImpl

/-!
# Transport of fixed period columns

As for coefficients, use `S.puff` of `Shines` reps.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat Common.Hodge _root_.CategoryTheory CategoryTheory

variable {I : Type} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p I)
variable {ps : List (Cut (STw p I))} {i j : I}
variable {A : Primary} {v : (A.obj.localRep p).DC}
variable {ci cj : ℝ} {D N : ℕ} {u r : A.obj.ι → Mist p}

/-- Puffs of period representatives depend only on the period vector,
as long as the precision covers the pin. -/
lemma puff_shines_eq (bg : Option (Wrd I))
    (hi : S.Flood ps i D)
    (hu : (A.obj.localRep p).Shines ci D v u)
    (hr : (A.obj.localRep p).Shines ci D v r) :
    S.puff (.ins (.plus A) i ci) bg (by simp) hi.moored (Brume.ofMist p ∘ u) =
    S.puff (.ins (.plus A) i ci) bg (by simp) hi.moored (Brume.ofMist p ∘ r) :=
  S.puff_congr _ _ _ _ (fun a => S.brume_mist_eq _ hi (hu.unique hr a))

variable {E : Cut Seam} {P : Pole}

/-- A Frobenius-fixed period transports after accounting for the pole fee.
For fixed precision at the destination it suffices to use sufficiently high
precision at the source (`Seam.eventually_horizon`).
-/
lemma puff_transport (bg : Option (Wrd I))
    (hne : i ≠ j) (hf : Forward E.val ci cj) (hp : Pays A E.val true P)
    (hk : S.Killed ps (LegTwist.edgeCut i j E))
    (hi : S.Flood ps i D) (mj : S.Moored ps j)
    (h : E.val.Horizon p D N)
    (hv : Cris.phi (Common.Hodge.base p) _ v = v)
    (hu : (A.obj.localRep p).Shines ci D v u)
    (hr : (A.obj.localRep p).Shines cj N v r) :
    let t := (WAtom.tran A i j ci cj E true P).op.onRight bg
    (t.eval S ps).prepend
      (S.puff _ bg (by simp) mj (Brume.ofMist p ∘ r)) =
    (Sat.ofNat (S.puff _ bg (by simp) hi.moored (Brume.ofMist p ∘ u))).relax (by
      dsimp only [t]
      rw [WOp.cost_onRight]
      apply map_nonneg
      simp
      exact map_nonneg _ hp.nonneg) := by
  exact (⟨A,i,j,ci,cj,E,P,hne,hf,hp⟩ : Passage I).fixed bg hk hi mj h hv hu hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
