module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Skinny.Pocket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Fade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Activation


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD
open P4 P4.Wide P5 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace P5.PaidBand

variable {I : Type} {u : I → ℝ} {r : Rate} {R : Type*} [Ring R] [Price (Raw R)]
variable {X Y Z W : I → Band (Raw R)}

lemma same {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Z i ⟶ W i}
    (h : PaidBand r u f) (e : ∀ i, Band.Hom.Same (f i) (g i)) :
    PaidBand r u g := by
  obtain rfl : X = Z := funext fun i => (e i).src
  obtain rfl : Y = W := funext fun i => (e i).tgt
  exact h.congr fun i => (e i).eq

lemma strictEq (hx : QuickBand u X) {f : ∀ i, X i ⟶ Y i}
    (e : ∀ i, (f i).StrictEq) :
    PaidBand r u f := by
  obtain rfl : X = Y := funext fun i => (e i).obj
  exact (id hx).congr fun i => (e i).eq.symm

end P5.PaidBand

namespace P4.Ribbon
variable {I J : Type} {u : I → ℝ} {r : Rate} {C : Context}


/-- Paid band restriction. Mere notation to keep the various
`localMap`s and `res`s out of the way; no validity is included. -/
abbrev PaidRes (r : Rate) (C : Context) (u : I → ℝ) (v : I → Place ℚ)
    (X Y : I → Ribbon) :=
  PaidBand r u (fun i => (res C (X i) (Y i)).localMap (v i))

variable {X Y Z : I → Ribbon} {v : I → Place ℚ}

namespace PaidRes

lemma trans (hf : PaidRes r C u v X Y) (hg : PaidRes r C u v Y Z)
    (a : ∀ i, Link C (X i) (Y i)) (b : ∀ i, Link C (Y i) (Z i)) :
    PaidRes r C u v X Z :=
  (hf.comp hg).congr (fun i => (a i).band_comp (b i) _)

lemma of_ghost {s t : I → Set ℝ}
    (h : PaidRes r C u v (fun i => (X i).ghost (v i) (s i)) (fun i => (Y i).ghost (v i) (t i)))
    (a : ∀ i, Link C (X i) (Y i))
    (b : ∀ i, Link C ((X i).ghost (v i) (s i)) ((Y i).ghost (v i) (t i))) :
    PaidRes r C u v X Y :=
  h.same (fun i => (a i).ghost_same _ _ _ (b i))

end PaidRes

lemma ghost_sparse (X : I → Ribbon) (v : I → Place ℚ) {s : I → Set ℝ} (b : BoundedCard s) :
    Sparse (fun i => (X i).ghost (v i) (s i)) :=
  b.mono fun _ _ e => ((leaf_keep _ _).mp (mem_leaves _ |>.mp e)).2


namespace Skinny
variable (hx : Skinny C u X) (hy : Skinny C u Y)
variable (hv : ExpLin u (fun i => (v i).size))
include hx hy hv

lemma paid_dead (dead : ∀ i, ¬(Y i).star.mask.Nonempty) :
    PaidRes r C u v X Y := by
  refine (PaidBand.zero (hx.quickBand hv) (hy.quickBand hv)).congr fun i => ?_
  rw [show res C (X i) (Y i) = 0 from
    (isZero_of_dead (hy.valid i) (dead i)).eq_of_tgt ..]
  rfl

lemma paid_live
    (paid : ∀ {J : Type} (e : J → I), (∀ i, (Y (e i)).star.mask.Nonempty) →
      PaidRes r C (u ∘ e) (fun i => v (e i)) (fun i => X (e i)) (fun i => Y (e i))) :
    PaidRes r C u v X Y :=
  PaidBand.cases (hx.quickBand hv) (hy.quickBand hv) (fun i => (Y i).star.mask.Nonempty)
    (paid _ fun i => i.2)
    ((hx.comp _).paid_dead (hy.comp _) (hv.comp _) (fun i => i.2))


private lemma paid_static_aux (w : ∀ i, Switch (X i) (Y i))
    (live : ∀ i, (Y i).star.mask.Nonempty)
    {s : I → Set ℝ} (small : BoundedCard s)
    (rx : ∀ i, (X i).star.root ∈ s i) (ry : ∀ i, (Y i).star.root ∈ s i)
    (base : ∀ i, Set.EqOn (X i).base (Y i).base (s i)ᶜ)
    (tgt : ∀ i, Set.EqOn (X i).target (Y i).target (s i)ᶜ) :
    PaidRes .lin C u v X Y := by
  have pale i := (w i).unchanged (v i) (live i) (rx i) (ry i) (base i) (tgt i)
  have gx := hx.ghost v s
  have gy := hy.ghost v s
  refine PaidRes.of_ghost
    (gx.paid_sparse (ghost_sparse _ _ small) gy (ghost_sparse _ _ small) hv pale ?_)
    (fun i => (w i).link (hx.valid i) (hy.valid i))
    (fun i => (pale i).link (gx.valid i) (gy.valid i))
  exact small.mono (fun i _ h => not_not.mp fun e =>
    h (ghost_base_eq_off _ (base i) (tgt i) e))


lemma paid_static (w : ∀ i, Switch (X i) (Y i))
    (base : BoundedCard (fun i => {j | (X i).base j ≠ (Y i).base j}))
    (tgt : BoundedCard (fun i => {j | (X i).target j ≠ (Y i).target j})) :
    PaidRes .lin C u v X Y := by
  have small := (base.union tgt).union
    ((BoundedCard.ofSingle (fun i => (X i).star.root)).union
      (BoundedCard.ofSingle (fun i => (Y i).star.root)))
  exact hx.paid_live hy hv fun e live =>
    (hx.comp e).paid_static_aux (hy.comp e) (hv.comp e) (fun _ => w _) live
      (small.pull e) (fun _ => .inr (.inl rfl)) (fun _ => .inr (.inr rfl))
      (fun _ _ h => not_ne_iff.mp fun z => h (.inl (.inl z)))
      (fun _ _ h => not_ne_iff.mp fun z => h (.inl (.inr z)))

lemma paid_static_on (w : ∀ i, Switch (X i) (Y i))
    {s : I → Set ℝ} (small : BoundedCard s)
    (base : ∀ i j, j ∉ s i → (X i).base j = (Y i).base j)
    (tgt : ∀ i j, j ∉ s i → (X i).target j = (Y i).target j) :
    PaidRes .lin C u v X Y :=
  hx.paid_static hy hv w (small.mono fun i j h => not_not.mp fun e => h (base i j e))
    (small.mono fun i j h => not_not.mp fun e => h (tgt i j e))

end Skinny
end P4.Ribbon
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
