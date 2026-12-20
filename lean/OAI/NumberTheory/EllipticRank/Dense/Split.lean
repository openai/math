module
public import OAI.NumberTheory.EllipticRank.Dense.Fringe

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense

lemma rank_left (f : Y ⟶ₕ Z) (g : X ⟶ₕ Y) :
    (f.comp g).rank ≤ f.rank := by
  unfold Hom.rank Hom.range
  rw [Hom.image_comp]
  exact Sub.dim_mono (f.image_mono le_top)

lemma rank_right (f : Y ⟶ₕ Z) (g : X ⟶ₕ Y) :
    (f.comp g).rank ≤ g.rank := by
  unfold Hom.rank Hom.range
  rw [Hom.image_comp]
  exact f.dim_image_le _

lemma rank_entry (f : X.pow J ⟶ₕ Y.pow I) (i j) :
    (f.entry i j).rank ≤ f.rank :=
  (rank_right _ _).trans (rank_left ..)

lemma recover_two {W : C.Obj} (A : X ⟶ₕ Y) (B : Z ⟶ₕ W)
    (pre : Bool → (X ⟶ₕ Z)) (post : Bool → (W ⟶ₕ Y))
    (recover : ∀ a b, (post a).comp (B.comp (pre b)) = if a = b then A else 0) :
    A.rank + A.rank ≤ B.rank := by
  let read := (post false).pair (post true)
  have h : A.range.prod A.range ≤ (read.comp B).range := by
    rw [Sub.le_iff]
    intro y hy
    obtain ⟨x,hx⟩ := Hom.mem_range.mp (Sub.mem_prod.mp hy).1
    obtain ⟨t,ht⟩ := Hom.mem_range.mp (Sub.mem_prod.mp hy).2

    have eqn a b (x : X.El ⊤) :
        post a (B (pre b x)) = (if a = b then A else (0 : X ⟶ₕ Y)) x := by
      rw [← recover]; simp
    exact Hom.mem_range.mpr
      ⟨pre false x + pre true t, by ext <;> simp [read,eqn,hx,ht]⟩
  refine le_trans ?_ (rank_right read B)
  unfold Hom.rank
  rw [← Sub.dim_prod]
  exact Sub.dim_mono h

/-- Composite through 2-by-2 array. -/
def twin (f : Bool → Bool → (X ⟶ₕ Y))
    (inlet : Bool → (X ⟶ₕ X)) (outlet : Bool → (Y ⟶ₕ Y)) : X ⟶ₕ Y :=
  let g r := (outlet r).comp
    ((f r false).comp (inlet false) + (f r true).comp (inlet true))
  g false + g true

open Hom (single eval)

/-- Block recovery gives rank bound. -/
lemma double_bit {H K : NSA.Obj.{0}} [G.Small H] [G.Small K]
    (A : X.pow J ⟶ₕ Y.pow I) (B : X.pow K ⟶ₕ Y.pow H)
    (r : Bool → I → H) (c : Bool → J → K)
    (inlet : Bool → Bool → (X ⟶ₕ X)) (outlet : Bool → Bool → (Y ⟶ₕ Y))
    (recovery : ∀ a b i j,
      twin (fun s t => B.entry (r s i) (c t j)) (inlet b) (outlet a) =
      if a = b then A.entry i j else 0)
    (lr : ∀ b, Legal (r b)) (lc : ∀ b, Legal (c b)) :
    A.rank + A.rank ≤ B.rank := by

  let pre b : X.pow J ⟶ₕ X.pow K :=
    Hom.copi fun j =>
      (single (fun _ => X) (c false j)).comp (inlet b false) +
      (single (fun _ => X) (c true j)).comp (inlet b true)
  let post a : Y.pow H ⟶ₕ Y.pow I :=
    Hom.pi fun i =>
      (outlet a false).comp (eval (fun _ => Y) (r false i)) +
      (outlet a true).comp (eval (fun _ => Y) (r true i))
  refine recover_two A B pre post ?_
  intro a b
  refine Hom.entry_ext (fun i j => ?_)
  have rc₀ := lr false
  have rc₁ := lr true
  have cc₀ := lc false
  have cc₁ := lc true
  ext x
  rw [show (if a = b then A else 0).entry i j = (if a = b then A.entry i j else 0) by split <;> simp]
  rw [← recovery]
  simp (disch := licit) [Hom.entry_apply,twin,pre,post]
  exact add_add_add_comm ..

end Dense
end OAI.NumberTheory.RankCircuits.HX
