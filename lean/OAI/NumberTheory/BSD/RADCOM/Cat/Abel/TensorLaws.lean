module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.TensorArr

/-!
# Verifying the tensor laws
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel.Book
open Ob Arr

variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}
variable [C.Tensor] [C.Rectangle]

namespace Ops

variable {w : Book j} (p : w.Ops)

lemma acts_mul (h : w.Acts I J f a) (k : w.Acts I' J' g c) :
    w.Acts (I*I') (J*J') (p.mul f g) (a*c) := by
  unfold Acts
  rw [Tile.mul_X, Ob.id_mul]
  exact p.checks h.check k.check

lemma mul_id (I J) : p.mul (w.idx I).id (w.idx J).id = (w.idx (I*J)).id := by
  have h := w.acts_id (I*J)
  rw [Tile.mul_X, Ob.id_mul] at h
  exact (p.acts_mul (w.acts_id I) (w.acts_id J)).unique h

lemma swap_swap (I J) :
    p.braid (w.idx I) (w.idx J) ⊚ p.braid (w.idx J) (w.idx I) = (w.idx (J*I)).id := by
  have h := (p.swap I J).comp (p.swap J I)
  rw [Ob.swap_swap] at h
  exact h.unique (w.acts_id _)

lemma braid_mul (I J K) :
    p.braid (w.idx (I*J)) (w.idx K) =
    p.mul (p.braid (w.idx I) (w.idx K)) (w.idx J).id ⊚
      p.mul (w.idx I).id (p.braid (w.idx J) (w.idx K)) := by
  have h := p.swap (I*J) K
  rw [Tile.mul_X, swap_mul_left] at h
  apply h.unique
  rw [show I*J*K = I*(J*K) from mul_assoc .., ← mul_assoc K]
  apply Acts.comp (p.acts_mul (p.swap I K) (w.acts_id J))
  rw [mul_assoc]
  exact p.acts_mul (w.acts_id I) (p.swap J K)

variable [D.Reg] [j.Embeds]

omit [C.Tensor] [C.Rectangle] in
private lemma test (w : Book j) (f : D.Arr) :
    ∃ I J T a b, w.Check I J f T a b ∧ a.map T.hi = I.hi :=
  ⟨_,_,has_test (w.page _) (w.page _) (w.on_idx f)⟩

lemma one_mul_arr (f : D.Arr) : p.mul (w.idx 1).id f = f := by
  obtain ⟨_,_,_,_,_,h,cov⟩ := test w f
  have t := p.checks (w.acts_id 1).check h
  simp only [Tile.one_X, id_one, one_mul] at t
  exact t.unique h cov

lemma mul_one_arr (f : D.Arr) : p.mul f (w.idx 1).id = f := by
  obtain ⟨_,_,_,_,_,h,cov⟩ := test w f
  have t := p.checks h (w.acts_id 1).check
  simp only [Tile.one_X, id_one, mul_one] at t
  exact t.unique h cov

lemma assoc (f g r : D.Arr) : p.mul (p.mul f g) r = p.mul f (p.mul g r) := by
  obtain ⟨_,_,_,_,_,h,cv⟩ := test w f
  obtain ⟨_,_,_,_,_,k,cw⟩ := test w g
  obtain ⟨_,_,_,_,_,l,cx⟩ := test w r
  have t := p.checks (p.checks h k) l
  have v := p.checks k l
  simp only [mul_assoc] at t
  exact t.unique (p.checks h v)
    (h.left.mul_cover v.left cv (k.left.mul_cover l.left cw cx))

lemma add (par : f.Par g) (r : D.Arr) :
    p.mul (f+g) r = p.mul f r + p.mul g r := by
  obtain ⟨I,J,_,_,_,h0,_⟩ := test w f
  obtain ⟨_,_,_,_,_,l,cx⟩ := test w r
  obtain ⟨_,_,_,_,h,k,cv⟩ := joint_add (w.page I) (w.page J) h0.on
    (g := g) ⟨par.src.symm.trans h0.on.src, par.tgt.symm.trans h0.on.tgt⟩
  have t := p.checks (h.add k) l
  rw [add_mul_arr (h.right.on.par k.right.on)] at t
  exact t.unique ((p.checks h l).add (p.checks k l)) (h.left.mul_cover l.left cv cx)

omit [C.Tensor] [C.Rectangle] in
private lemma chain (w : Book j) (m : f.tgt = g.src) :
    ∃ I J K T a b c, w.Check I J f T a b ∧ w.Check J K g T b c ∧ a.map T.hi = I.hi := by
  have h := w.on_idx f
  rw [m] at h
  exact ⟨_,_,_,joint_comp (w.page _) (w.page _) (w.page _) h (w.on_idx g)⟩

lemma comp (m : f.tgt = g.src) (m' : f'.tgt = g'.src) :
    p.mul (g ⊚ f) (g' ⊚ f') = p.mul g g' ⊚ p.mul f f' := by
  obtain ⟨_,_,_,_,_,_,_,h,k,cv⟩ := chain w m
  obtain ⟨_,_,_,_,_,_,_,h',k',cv'⟩ := chain w m'
  exact (p.checks (k.comp h) (k'.comp h')).unique
    ((p.checks k k').comp (p.checks h h')) (h.left.mul_cover h'.left cv cv')

lemma natural (f g : D.Arr) :
    p.braid f.tgt g.tgt ⊚ p.mul f g = p.mul g f ⊚ p.braid f.src g.src := by
  obtain ⟨I,J,T,a,b,h,cv⟩ := test w f
  obtain ⟨K,L,S,c,d,k,cw⟩ := test w g
  rw [h.on.src, h.on.tgt, k.on.src, k.on.tgt]
  have lhs := ((p.swap J L).test (h.right.mul k.right)).comp (p.checks h k)
  have r := (p.swap I K).test (h.left.mul k.left)
  rw [swap_nat_on h.left.on k.left.on] at r
  rw [swap_nat_on h.right.on k.right.on] at lhs
  apply lhs.unique _ (h.left.mul_cover k.left cv cw)
  exact ((p.checks k h).pre (j.dom_all _) (Carries.swap T S).toLeg).comp r

lemma mul_on (f g : D.Arr) :
    p.mul f g :ₒ w.idx (w.idx.symm f.src * w.idx.symm g.src) ⟶
      w.idx (w.idx.symm f.tgt * w.idx.symm g.tgt) := by
  obtain ⟨_,_,_,h,_⟩ := has_test (w.page _) (w.page _) (w.on_idx f)
  obtain ⟨_,_,_,k,_⟩ := has_test (w.page _) (w.page _) (w.on_idx g)
  exact (p.checks h k).on

end Ops

/-- Compatibility of a tensor structure with the chosen book. -/
structure Compatible (w : Book j) [D.Tensor] : Prop where
  one : w.idx 1 = 1
  prod (I J : Tile C) : w.idx (I*J) = w.idx I * w.idx J
  checks {I J I' J' : Tile C} {f g : D.Arr} {T S : Tile C} {a b c d : C.Arr} :
    w.Check I J f T a b → w.Check I' J' g S c d →
      w.Check (I*I') (J*J') (f*g) (T*S) (a*c) (b*d)
  swap (I J : Tile C) : w.Acts (I*J) (J*I) ((w.idx I).swap (w.idx J)) (I.X.swap J.X)

lemma compatible_tensor (w : Book j) [C.FlatRects] [j.Embeds] [D.Reg] :
    ∃ (_ : D.Tensor), w.Compatible := by
  obtain ⟨p⟩ := w.has_ops
  let m (X Y : D.Ob) := w.idx (w.idx.symm X * w.idx.symm Y)
  let : Monoid D.Ob := {
    one := w.idx 1
    mul := m
    one_mul X := by change m (w.idx 1) X = X; simp [m]
    mul_one X := by change m X (w.idx 1) = X; simp [m]
    mul_assoc X Y Z := by change m (m X Y) Z = m X (m Y Z); simp [m, mul_assoc] }
  have prod (I J) : w.idx (I*J) = w.idx I * w.idx J := by
    change _ = m _ _
    simp [m]
  let : Monoid D.Arr := {
    one := (w.idx 1).id
    mul := p.mul
    one_mul := p.one_mul_arr
    mul_one := p.mul_one_arr
    mul_assoc := p.assoc }
  let t : D.Tensor := {
    braid := p.braid
    src_mul f g := (p.mul_on f g).src
    tgt_mul f g := (p.mul_on f g).tgt
    id_one := rfl
    id_mul X Y := by
      obtain ⟨I,rfl⟩ := w.idx.surjective X
      obtain ⟨J,rfl⟩ := w.idx.surjective Y
      rw [← prod]
      exact (p.mul_id I J).symm
    comp_mul_comp := p.comp
    add_mul := p.add
    braid_nat := p.natural
    braid_on X Y := by
      obtain ⟨I,rfl⟩ := w.idx.surjective X
      obtain ⟨J,rfl⟩ := w.idx.surjective Y
      rw [← prod, ← prod]
      exact (p.swap I J).on
    braid_braid X Y := by
      obtain ⟨I,rfl⟩ := w.idx.surjective X
      obtain ⟨J,rfl⟩ := w.idx.surjective Y
      rw [← prod]
      exact p.swap_swap I J
    braid_mul X Y Z := by
      obtain ⟨I,rfl⟩ := w.idx.surjective X
      obtain ⟨J,rfl⟩ := w.idx.surjective Y
      obtain ⟨K,rfl⟩ := w.idx.surjective Z
      rw [← prod]
      exact p.braid_mul I J K }
  exact ⟨t, rfl, prod, p.checks, p.swap⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel.Book
