module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Form.FormAbelian

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Faithfulness via reduction
-/

namespace BSD.P2.Realization

open P3.Vol

private lemma faithfulDisc {P : Probe} [P.Saturated] (X : Lat P) :
    Function.Injective X.actDisc := by
  let Y := Form.of _ X.isForm
  let f (a : X.A) : Y ⟶ Y :=
    Form.homMk (X.actDisc a).coeHom (X.actArchA a).coeHom.hom
      (Lat.discAct_incl ..).symm
  intro a b h
  have e : f a = f b := Form.srcMap_injective (congrArg End.coeHom h)
  exact X.actArchA_injective (End.coeHom_injective (Ban.hom_ext (congrArg Form.tgtMap e)))

variable (R : Realization)

lemma reduce_zero_injective : Function.Injective (R.reduce 0) := by
  rw [R.reduce_zero]
  exact faithfulDisc _

lemma reduce_joint {I : Type*} (n : I → ℕ) (hn : ∀ k, ∃ i, k < n i)
    {x y : R.A} (h : ∀ i, R.reduce (n i) x = R.reduce (n i) y) : x = y :=
  R.reduce_zero_injective (R.red_joint n hn (fun i => by simpa using h i))

lemma reduce_jointly (p : Nat.Primes) {x y : R.A}
    (h : ∀ i : ℕ, R.reduce (p.val ^ i) x = R.reduce (p.val ^ i) y) : x = y :=
  R.reduce_joint _ (fun _ => pow_unbounded_of_one_lt _ p.prop.one_lt) h

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
