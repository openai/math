module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WExtend

/-!
# Global matrices as atoms

One can collapse a globally available, fee-free operation with a single
integer matrix into a `coeff` gate; also take linear combinations.
We supply more general formulas with fees and adic matrices as well.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 SharedCat
open scoped Kronecker

variable {p : Nat.Primes} {I : Type} {α : Type*}
variable {x y : Wrd I}

namespace WAtom

variable {a : WAtom x y}

section
variable {R : Realization} [R.World] [Finite I] [LinearOrder I]
variable {S : Sense R p I}

/-- For a global atom it suffices to test a display on the full slot. -/
lemma ready_glob (ha : a.WF) (hk : a.key = .glob)
    {f : Sat (S.slot x []) (S.slot y []) (STw.ofTT p a.cost)}
    (h : S.Display f (a.testMat p S.n 1)) :
    a.Ready S := by
  refine ⟨ha.wfAt hk p, (fun ps => f.descend (S.restr_nil ps x) (S.restr_nil ps y)), ?_⟩
  exact
    { descend := fun _ _ => Sat.descend_descend ..
      display := fun _ => by rw [hk, WKey.label_glob]; exact h.descend (S.restr_nil _) }

lemma robust_glob_sum {s : Finset α} (z : α → ℤ) (ha : a.WF) (hk : a.key = .glob)
    (f : α → WOp x y)
    (hd : ∀ i, (f i).cost ≤ a.cost)
    (hf : ∀ i ∈ s, (f i).Single .glob ∧ (f i).Robust S)
    (he : a.testMat p S.n 1 = ∑ i ∈ s, z i • (f i).testMat p S.n 1) :
    a.Robust S := by
  refine Stable.robust (P := fun {x y} a =>
    a.WF ∧ a.key = .glob ∧ ∃ f : α → WOp x y,
      (∀ i, (f i).cost ≤ a.cost) ∧
      (∀ i ∈ s, (f i).Single .glob ∧ (f i).Robust S) ∧
      a.testMat p S.n 1 = ∑ i ∈ s, z i • (f i).testMat p S.n 1)
      ?_ ⟨ha,hk,f,hd,hf,he⟩
  constructor
  · rintro x y a ⟨ha,hk,f,hd,hf,he⟩
    refine ready_glob ha hk (f := ∑ i ∈ s, z i •
      ((f i).eval S []).relax ((STw.ofTT p).monotone' (hd i))) ?_
    rw [he]
    refine Sense.Display.sum _ ?_ (.of_twist (map_nonneg _ ha.twist_nonneg))
    exact fun i hi =>
      (((hf i hi).1.display_glob (hf i hi).2.ready _).relax _).zsmul _
  · rintro x y a ⟨ha,hk,f,hd,hf,he⟩ w
    refine ⟨ha,hk,fun i => (f i).left w,by simpa,
      fun i hi => ⟨(hf i hi).1.left _,(hf i hi).2.left _⟩,?_⟩
    simp -index only [testMat_left, WOp.testMat_left, he, ← Matrix.kronecker_smul]
    ext
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  · rintro x y a ⟨ha,hk,f,hd,hf,he⟩ w
    refine ⟨ha,hk,fun i => (f i).right w,by simpa,
      fun i hi => ⟨(hf i hi).1.right _,(hf i hi).2.right _⟩,?_⟩
    simp -index only [testMat_right, WOp.testMat_right, he, ← Matrix.smul_kronecker]
    ext
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

end

lemma availAt_glob_sum {s : Finset α} (z : α → ℤ) (ha : a.WF) (hk : a.key = .glob)
    (f : α → WOp x y)
    (hd : ∀ i, (f i).cost ≤ a.cost)
    (hf : ∀ i ∈ s, (f i).Single .glob ∧ (f i).AvailAt p)
    (he : a.mat p 1 = ∑ i ∈ s, z i • (f i).mat p 1) :
    (WOp.atom a).AvailAt p where
  wfAt := ha.wfAt hk p
  all S σ hσ := by
    rw [WOp.reaxis_atom, WOp.robust_atom]
    refine robust_glob_sum (s := s) z (ha.reaxis hσ) (by simp [hk])
      (fun i => (f i).reaxis σ) ?_ ?_ ?_
    · intro i
      let e := Function.Embedding.mk σ hσ
      change ((f i).reaxis e).cost ≤ (a.reaxis e).cost
      rw [WOp.cost_reaxis, cost_reaxis]
      exact (LegTwist.extendHom e).monotone' (hd i)
    · intro i hi
      exact ⟨(hf i hi).1.reaxis _,(hf i hi).2.all S hσ⟩
    · simp only [testMat_reaxis, WOp.testMat_reaxis]
      rw [testMat, he]
      exact (WOp.sum_zsmul_testMat p S.n 1 s z f).symm

end WAtom

namespace WOp

variable {f : WOp x y} {a : WAtom x y} {M M' : Matrix y.ι x.ι ℤ}

namespace AvailAt

lemma glob_atom (hf : f.AvailAt p) (hs : f.Single .glob)
    (ha : a.WF) (hk : a.key = .glob) (hd : f.cost ≤ a.cost)
    (he : f.mat p 1 = a.mat p 1) :
    (atom a).AvailAt p :=
  WAtom.availAt_glob_sum (s := {()}) (fun _ => 1) ha hk (fun _ => f)
    (fun _ => hd) (fun _ _ => ⟨hs,hf⟩) (by simp [he])

lemma coeff (hf : f.AvailAt p) (hs : f.Single .glob) (hd : f.cost ≤ 0)
    (he : f.mat p 1 = M.castInt _) :
    (atom (.coeff x y M)).AvailAt p :=
  hf.glob_atom hs (WAtom.wf_coeff ..) rfl hd he

lemma coeff_zero : (atom (.coeff x y 0)).AvailAt p :=
  WAtom.availAt_glob_sum (s := (∅ : Finset Empty)) 0 (WAtom.wf_coeff ..) rfl
    Empty.elim (fun i => i.elim) (fun i => i.elim) (by simp)

lemma coeff_one : (atom (.coeff x x 1)).AvailAt p :=
  availAt_id.coeff (by simp) le_rfl (by simp)

variable {z u : Wrd I} {N : Matrix z.ι y.ι ℤ} {K : Matrix z.ι u.ι ℤ}

lemma coeff_add (h : (atom (.coeff x y M)).AvailAt p)
    (h' : (atom (.coeff x y M')).AvailAt p) :
    (atom (.coeff x y (M+M'))).AvailAt p :=
  WAtom.availAt_glob_sum (s := {false,true}) (fun _ => 1) (WAtom.wf_coeff ..) rfl
    (fun i => atom (.coeff x y (if i then M' else M)))
    (fun _ => le_rfl) (fun i _ => ⟨by simp, by cases i <;> assumption⟩) (by simp)

lemma coeff_neg (h : (atom (.coeff x y M)).AvailAt p) :
    (atom (.coeff x y (-M))).AvailAt p :=
  WAtom.availAt_glob_sum (s := {()}) (fun _ => -1) (WAtom.wf_coeff ..) rfl
    (fun _ => atom (.coeff x y M)) (fun _ => le_rfl) (fun _ _ => ⟨by simp,h⟩) (by simp)

lemma coeff_comp (h : (atom (.coeff x y M)).AvailAt p)
    (h' : (atom (.coeff y z N)).AvailAt p) :
    (atom (.coeff x z (N*M))).AvailAt p :=
  (h.comp h').coeff (by simp) (by simp) (by simp)

lemma coeff_tensor (h : (atom (.coeff x y M)).AvailAt p)
    (h' : (atom (.coeff u z K)).AvailAt p) :
    (atom (.coeff (x*u) (y*z) (M ⊗ₖ K))).AvailAt p :=
  (h.tensor h').coeff (by simp) (by simp) (by simp -index [Matrix.castInt_kronecker])

end AvailAt

namespace Avail

variable {z u : Wrd I} {N : Matrix z.ι y.ι ℤ} {K : Matrix z.ι u.ι ℤ}

lemma coeff (hf : f.Avail) (hs : f.Single .glob) (hd : f.cost ≤ 0)
    (he : ∀ p, f.mat p 1 = M.castInt _) :
    (atom (.coeff x y M)).Avail :=
  fun p => (hf p).coeff hs hd (he p)

lemma coeff_zero : (atom (.coeff x y 0)).Avail :=
  fun _ => AvailAt.coeff_zero

lemma coeff_one : (atom (.coeff x x 1)).Avail :=
  fun _ => AvailAt.coeff_one

lemma coeff_add (h : (atom (.coeff x y M)).Avail)
    (h' : (atom (.coeff x y M')).Avail) :
    (atom (.coeff x y (M+M'))).Avail :=
  fun p => (h p).coeff_add (h' p)

lemma coeff_neg (h : (atom (.coeff x y M)).Avail) :
    (atom (.coeff x y (-M))).Avail :=
  fun p => (h p).coeff_neg

lemma coeff_comp (h : (atom (.coeff x y M)).Avail)
    (h' : (atom (.coeff y z N)).Avail) :
    (atom (.coeff x z (N*M))).Avail :=
  fun p => (h p).coeff_comp (h' p)

lemma coeff_tensor (h : (atom (.coeff x y M)).Avail)
    (h' : (atom (.coeff u z K)).Avail) :
    (atom (.coeff (x*u) (y*z) (M ⊗ₖ K))).Avail :=
  fun p => (h p).coeff_tensor (h' p)

end Avail
end WOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
