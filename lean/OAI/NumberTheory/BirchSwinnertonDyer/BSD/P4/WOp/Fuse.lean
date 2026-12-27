module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WExtend

/-!
# Collapsing an operation into one gate

When all keys of an available operation are single at a key `k`
(all global or `k` or its reverse), we can collapse it into
one available gate there, even with fee relaxation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat

variable {p : Nat.Primes} {I : Type} {x y : Wrd I} {f : WOp x y} {a : WAtom x y}

namespace WOp

section
variable {R : Realization} [R.World] [Finite I] [LinearOrder I]
variable {S : Sense R p I}

lemma Ready.collapse (hf : f.Ready S)
    (hs : f.Single a.key) (ha : a.WFAt p) (hd : f.cost ≤ a.cost)
    (he : ∀ g, f.testMat p S.n g = (atom a).testMat p S.n g) :
    a.Ready S := by
  refine ⟨ha,(fun ps => (f.eval S ps).relax ((STw.ofTT p).monotone' hd)),?_,?_⟩
  · intro ps qs h hl
    rw [Sat.descend_relax, (hs.heard hf hl).descend h]
  · intro r g hg
    refine Sense.Display.relax ?_ _
    by_cases hk : a.key = .glob
    · rw [hk] at hs
      have h := hs.display_glob (ps := r.scuts p) hf g
      rwa [he, testMat_atom] at h
    · refine hf.display_zone (hs.fits hg.fits) (hg.fits.wfAt ha.key hk) ?_
      intro g' h
      rw [he, testMat_atom]
      exact hg.eq g' h

lemma Robust.collapse (hf : f.Robust S)
    (hs : f.Single a.key) (ha : a.WFAt p) (hd : f.cost ≤ a.cost)
    (he : ∀ g, f.testMat p S.n g = (atom a).testMat p S.n g) :
    a.Robust S := by
  refine WAtom.Stable.robust (P := fun {x y} a =>
    a.WFAt p ∧ ∃ f : WOp x y, f.Robust S ∧ f.Single a.key ∧ f.cost ≤ a.cost ∧
      ∀ g, f.testMat p S.n g = (atom a).testMat p S.n g)
    ?_ ⟨ha,f,hf,hs,hd,he⟩
  constructor
  · rintro x y a ⟨ha,f,hf,hs,hd,he⟩
    exact hf.ready.collapse hs ha hd he
  · rintro x y a ⟨ha,f,hf,hs,hd,he⟩ w
    refine ⟨ha.left w,_,hf.left w,hs.left w,by simpa,fun g => ?_⟩
    rw [← left_atom, testMat_left, testMat_left, he]
  · rintro x y a ⟨ha,f,hf,hs,hd,he⟩ w
    refine ⟨ha.right w,_,hf.right w,hs.right w,by simpa,fun g => ?_⟩
    rw [← right_atom, testMat_right, testMat_right, he]

end

lemma AvailAt.collapse (hf : f.AvailAt p)
    (hs : f.Single a.key) (ha : a.WFAt p) (hd : f.cost ≤ a.cost)
    (he : ∀ g, f.mat p g = (atom a).mat p g) :
    (atom a).AvailAt p where
  wfAt := ha
  all S σ hσ := by
    rw [reaxis_atom, robust_atom]
    refine (hf.all S hσ).collapse (hs.reaxis _) (ha.reaxis hσ) ?_ ?_
    · let e := Function.Embedding.mk σ hσ
      change (f.reaxis e).cost ≤ (a.reaxis e).cost
      rw [cost_reaxis, WAtom.cost_reaxis]
      exact (LegTwist.extendHom e).monotone' hd
    · intro g
      rw [← reaxis_atom, testMat_reaxis, testMat_reaxis, testMat, he]
      rfl

lemma Avail.collapse (hf : f.Avail)
    (hs : f.Single a.key) (ha : ∀ p, a.WFAt p) (hd : f.cost ≤ a.cost)
    (he : ∀ p g, f.mat p g = (atom a).mat p g) :
    (atom a).Avail :=
  fun p => (hf p).collapse hs (ha p) hd (he p)

end WOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
