module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LocalBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightModel

/-!
# Uniform bounds

Adding twists, sums, and marking extensions to the alphabet doesn't cost
either a larger semistability field or a worse positive-depth upper bound.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory Common Hodge

variable {p : Nat.Primes} {K : Base p} {U : ℝ}

namespace Coeff

variable {X Y : Coeff}

lemma LocalBound.iso (h : X.LocalBound K U) (e : X ≅ Y) : Y.LocalBound K U where
  st := h.st.iso ((CRep.resFunctor K.iota).mapIso ((atPrimeV p p).mapIso e))
  stops {ℓ} ne u hu g hg := by
    let f : (X.atPrime p ℓ).V ≅ (Y.atPrime p ℓ).V := (atPrimeV p ℓ).mapIso e
    let i := f.hom
    have t := (v_act_one_iff _).mpr (h.stops ne u hu g hg)
    refine (v_act_one_iff _).mp (LinearMap.ext fun y => ?_)
    obtain ⟨x,rfl⟩ := i.bijective.surjective y
    rw [← i.comm, t]
    rfl

lemma LocalBound.sum (h : X.LocalBound K U) (k : Y.LocalBound K U) :
    (X.sum Y).LocalBound K U where
  st := (h.st.prod k.st).iso ((CRep.resFunctor K.iota).mapIso
    ((X.localRep p).VSumIso (Y.localRep p)))
  stops ne u hu g hg := by
    erw [atPrime_sum, MatRep.sum_act, h.stops ne u hu g hg, k.stops ne u hu g hg]
    exact Matrix.fromBlocks_one

lemma LocalBound.shift (h : X.LocalBound K U) (n : ℕ) :
    (X.shift n).LocalBound K U := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih.tensor ((GoodAt.tate p).localBound K U)).iso (tensorTateIso _)

lemma Warm.localBound {π : Y ⟶ unit} (w : Warm π) {i : X ⟶ Y}
    (s : Matrix.Splitting i.matrix π.matrix)
    (nn : 0 ≤ U) (h : X.LocalBound K U) :
    Y.LocalBound K U where
  st := w.admits s (BDR.cris_le_st p) h.st
  stops ne u hu _ hg :=
    (v_act_one_iff _).mp (upper_extension s ne (lt_of_le_of_lt nn hu)
      (fun _ hg => (v_act_one_iff _).mpr (h.stops ne u hu _ hg))
      (fun _ _ => (v_act_one_iff _).mpr rfl) _ hg)

end Coeff

lemma Marking.localBound {A : Primary} (m : Marking A) (nn : 0 ≤ U)
    (h : A.obj.LocalBound K U) :
    m.E.obj.LocalBound K U :=
  m.warm.localBound m.splitting nn h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
