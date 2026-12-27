module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EtaTransport

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

namespace Mirror

variable {S} {x x' : Wrd I} {v : Pt (S.X x)} {v' : Pt (S.X x')}
variable {σ : x.ι ≃ x'.ι}

omit [R.World] [Finite I] [LinearOrder I] in
private theorem common (S : Sense R p I) (x x' : Wrd I) :
    ∃ k, (S.basis x).Clears k ∧ (S.basis x').Clears k := by
  obtain ⟨i,hi⟩ := (S.basis x).clear
  obtain ⟨j,hj⟩ := (S.basis x').clear
  exact ⟨i ⊔ j, hi.mono le_sup_left, hj.mono le_sup_right⟩

theorem grow (p : S.Mirror v v' σ) (e : I ↪ J) (h : S.B.Sub e B) :
    (S.withB B).Mirror ((S.grow e h x).pt v) ((S.grow e h x').pt v') σ := by
  obtain ⟨g,hg,hg'⟩ := common S x x'
  refine of_out ?_ _ (S.carry_basis B e hg) (S.carry_basis B e hg') (fun a => ?_)
  · rw [Txn.deg_pt, Txn.deg_pt, p.deg]
  · rw [S.grow_eta_pt _ _ _ _ _ hg, S.grow_eta_pt _ _ _ _ _ hg', p.out _ _ hg']
    rfl

theorem red (p : S.Mirror v v' σ) {n} (h : n ≤ S.n) :
    (S.withN n).Mirror ((S.red h x).pt v) ((S.red h x').pt v') σ := by
  obtain ⟨g,hg,hg'⟩ := common S x x'
  refine of_out ?_ _ (S.red_basis h hg) (S.red_basis h hg') (fun a => ?_)
  · rw [Txn.deg_pt, Txn.deg_pt, p.deg]
  · rw [S.red_eta_pt _ _ _ _ hg, S.red_eta_pt _ _ _ _ hg', p.out _ _ hg']

variable {y y' : Wrd J} {w : Pt ((S.withB B).X y)} {w' : Pt ((S.withB B).X y')}
variable {τ : y.ι ≃ y'.ι}

theorem stack (p : S.Mirror v v' σ) (q : (S.withB B).Mirror w w' τ)
    (e : I ↪ K) (f : J ↪ K) (h : S.B.Sub e C) (k : B.Sub f C)
    (hd : Disjoint S.B.s B.s) :
    (S.withB C).Mirror ((S.stack e f h k hd x y).pt v w)
      ((S.stack e f h k hd x' y').pt v' w') (σ.prodCongr τ) := by
  obtain ⟨i,hi,hi'⟩ := common S x x'
  obtain ⟨j,hj,hj'⟩ := common (S.withB B) y y'
  refine of_out ?_ _ (S.join_basis B C e f hi hj) (S.join_basis B C e f hi' hj') ?_
  · rw [Stack.deg_pt, Stack.deg_pt, p.deg,q.deg]
  · rintro ⟨a,b⟩
    rw [S.stack_eta_pt _ _ _ _ _ _ _ _ _ _ _ hi hj,
        p.out _ _ hi', q.out _ _ hj']
    exact (S.stack_eta_pt ..).symm

theorem eq_cast (h : x = x') (p : S.Mirror v v'
    (.cast (by rw [h]))) :
    (h ▸ v : Pt (S.X x')) = v' := by
  subst x'
  exact Mirror.eq p

end Mirror
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
