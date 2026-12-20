module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Couple

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv
open scoped Classical
open Leaf

variable {P Q I : Type} [Finite P] [Nonempty P] [Finite Q] [Nonempty Q]
variable [Fintype I] {T : I → Type} [∀ i, Finite (T i)]
open Finset

/-- TV bound across independent readings. -/
lemma mutual_tv {X : ∀ i, P → T i} {Y : ∀ i, Q → T i}
    (x : Mutual X) (y : Mutual Y) :
    (law fun p i => X i p).tv (law fun q i => Y i q) ≤
      ∑ i, (law (X i)).tv (law (Y i)) := by
  let z i := X i (Classical.arbitrary _)
  let mask (s : Finset I) (w : ∀ i, T i) i := if i ∈ s then w i else z i
  let a s p := mask s (fun i => X i p)
  let b s q := mask s (fun i => Y i q)
  suffices h : ∀ s, (law (a s)).tv (law (b s)) ≤
      ∑ i ∈ s, (law (X i)).tv (law (Y i)) by
    simpa [a,b,mask] using h univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have e : law (a ∅) = law (b ∅) :=
      Prob.ext fun f => by simp [law,a,b,mask]
    rw [e, Prob.tv_self,sum_empty]
  | insert i s hi ih =>

    let f (w : T i × (∀ j, T j)) := Function.update w.2 i w.1
    have eq {R : Type} [Finite R] [Nonempty R]
        (Z : ∀ j, R → T j) (h : Mutual Z) :
        (law fun r => mask (insert i s) (fun j => Z j r)) =
        ((law (Z i)).prod (law fun r => mask s (fun j => Z j r))).map f := by
      have hi' : Indep (Z i) (fun r => mask s (fun j => Z j r)) := by
        apply (h s).symm.of (fun _ _ e => congrFun e ⟨i,hi⟩)
        intro u v e; funext j
        by_cases hj : j ∈ s
        · simp [mask,hj]
          exact congrFun e ⟨j,hj⟩
        simp [mask,hj]
      unfold Indep at hi'
      rw [← hi']
      rw [law,law,Prob.map_map]
      apply congrArg
      funext r j
      by_cases k : j = i
      · subst j; simp [mask,f]
      simp [mask,f,k]
    unfold a b
    rw [eq X x, eq Y y, sum_insert hi]
    exact (Prob.tv_map ..).trans ((Prob.tv_prod ..).trans (add_le_add le_rfl ih))
