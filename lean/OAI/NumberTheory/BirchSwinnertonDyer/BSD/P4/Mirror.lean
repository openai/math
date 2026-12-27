module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.DisplayEta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

/-!
# Permutations mirror points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : Wrd I} {ps : List (Cut (STw p I))} {d : STw p I}
variable {r : WZone I} {k : WKey I}

namespace Sense

lemma DisplayX.mirror {f : Sat (S.X x) (S.X y) d} {N : Matrix y.ι x.ι ℤ}
    (h : S.DisplayX f (N.map (Int.castRingHom _)))
    (hd : d = 0) (e : x.ι ≃ y.ι) (hN : ∀ j i, N j i = if j = e i then 1 else 0)
    (u : Pt (S.X x)) :
    S.Mirror u (f.pt u) e := by
  subst d
  refine ⟨by simp,fun k hx hy i => ?_⟩
  rw [← Sat.pt_comp, h.eq S.bright_nil le_rfl hx hy]
  simp only [hN, EmbeddingLike.apply_eq_iff_eq, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, _root_.ite_true]
  exact Pt.eq_of_le (Sat.pt_relax ..) (by simp)

end Sense

namespace WOp

lemma Single.mirror {f : WOp x y} (hs : f.Single .glob) (hf : f.Ready S)
    (hd : f.cost = 0) {N : Matrix y.ι x.ι ℤ} (h : f.mat p 1 = N.castInt _)
    (e : x.ι ≃ y.ι) (hN : ∀ j i, N j i = if j = e i then 1 else 0)
    (u : Pt (S.X x)) :
    S.Mirror u ((f.evalX S).pt u) e := by
  refine Sense.DisplayX.mirror ?_ (by simp [hd]) e hN u
  have he : f.testMat p S.n 1 = N.map (Int.castRingHom _) := by
    rw [testMat,h]; ext; simp
  rw [← he]
  exact hs.displayX_glob hf 1

lemma mirror_coeff (N : Matrix y.ι x.ι ℤ) (hf : (atom (.coeff x y N)).Ready S)
    (e : x.ι ≃ y.ι) (hN : ∀ j i, N j i = if j = e i then 1 else 0)
    (u : Pt (S.X x)) :
    S.Mirror u (((atom (.coeff x y N)).evalX S).pt u) e :=
  Single.mirror (by simp) hf rfl rfl e hN u

end WOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
