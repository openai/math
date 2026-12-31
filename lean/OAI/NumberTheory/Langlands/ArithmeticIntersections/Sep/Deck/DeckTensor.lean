module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Deck.DeckArrow

/-!
# External tensor coherence
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Deck

open Stage
open scoped Classical

variable {F : Type} [Field F]
variable {B : Type} {X Y Z X' Y' Z' : Stage B} {K : ℕ+}

namespace Arrow

variable (a : Arrow F X X') (b : Arrow F Y Y')

/-- External tensor. -/
def tensor : Arrow F (X.tensor Y) (X'.tensor Y') where
  m K := Matrix.of fun i j => a.m K i.l j.l * b.m K i.r j.r
  off K i j h := by
    rw [Matrix.of_apply]
    by_contra n
    exact h (congrArg₂ (· ∪ ·) (a.support (left_ne_zero_of_mul n))
      (b.support (right_ne_zero_of_mul n)))
  shift K e i j := congrArg₂ (· * ·) (a.shift K e i.l j.l) (b.shift K e i.r j.r)
  bd := a.bd.entrywise_mul b.bd (fun K i j => by
    change a.m K i.val.l j.val.l * b.m K i.val.r j.val.r = 0 ∨ _
    refine or_iff_not_imp_left.mpr (fun n => ?_)
    exact ⟨_,_,_,_, congrArg₂ (· * ·)
      (a.ev_norm (a.support (left_ne_zero_of_mul n))).symm
      (b.ev_norm (b.support (right_ne_zero_of_mul n))).symm⟩)

lemma m_tensor (K i j) :
    (a.tensor b).m K i j = a.m K i.l j.l * b.m K i.r j.r := rfl

lemma finsum_product {ι κ : Type} (f : ι → F) (g : κ → F)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (∑ᶠ i, f i) * (∑ᶠ j, g j) = ∑ᶠ ij : ι × κ, f ij.1 * g ij.2 := by
  rw [finsum_eq_sum _ hf, finsum_eq_sum _ hg,
    finsum_eq_sum_of_support_subset _ (s := hf.toFinset ×ˢ hg.toFinset), Finset.sum_product]
  · rw [Finset.sum_mul]; simp [Finset.mul_sum]
  · intro ij h
    exact Finset.mem_product.mpr ⟨hf.mem_toFinset.mpr (left_ne_zero_of_mul h),
      hg.mem_toFinset.mpr (right_ne_zero_of_mul h)⟩

lemma finite_for (j : X.idx K) (f : X'.idx K → F) :
    (Function.support (fun k => f k * a.m K k j)).Finite :=
  Set.Finite.subset (a.finite_col j) (fun _ h => right_ne_zero_of_mul h)

lemma tensor_seq {X'' Y'' : Stage B} (a' : Arrow F X' X'') (b' : Arrow F Y' Y'') :
    (a.seq a').tensor (b.seq b') = (a.tensor b).seq (a'.tensor b') :=
  ext (fun K i j => by
    rw [m_tensor,m_seq,m_seq,m_seq,finsum_product _ _ (a.finite_for ..) (b.finite_for ..),
      narrow _ (fun k : (X'.tensor Y').idx K => (k.l,k.r))]
    · exact finsum_congr (fun k => mul_mul_mul_comm _ _ _ _)
    · intro k l h; exact Pair.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
    · rintro ⟨l,r⟩ h
      have hl := a.support (right_ne_zero_of_mul (left_ne_zero_of_mul h))
      have hr := b.support (right_ne_zero_of_mul (right_ne_zero_of_mul h))
      exact ⟨⟨l,r,by rw [hl,hr]; exact j.disj⟩,rfl⟩)

lemma tensor_add (c : Arrow F Y Y') :
    a.tensor (b+c) = a.tensor b + a.tensor c :=
  ext (fun K i j => by simp only [m_tensor,m_add,mul_add])

lemma add_tensor (c : Arrow F X X') :
    (a+c).tensor b = a.tensor b + c.tensor b :=
  ext (fun K i j => by simp only [m_tensor,m_add,add_mul])

variable {a b} in
lemma Sends.tensor {i : (X.tensor Y).idx K} {j : (X'.tensor Y').idx K}
    (ha : a.Sends i.l j.l) (hb : b.Sends i.r j.r) : (a.tensor b).Sends i j := by
  intro k
  rw [m_tensor,ha _,hb _]
  by_cases h : k = j
  · subst k; simp
  · rw [ite_eq_right h]
    split
    · rename_i hl
      rw [ite_eq_right (fun hr => h (Pair.ext hl hr)),mul_zero]
    · exact zero_mul _

lemma tensor_id (X Y : Stage B) : (id (F := F) X).tensor (id Y) = id _ :=
  ext (fun _ i j => ((sends_id _).tensor (sends_id _)).compare (sends_id j) i)

end Arrow

/-- Board-preserving equivariant permutations. -/
structure Perm (X Y : Stage B) where
  e : ∀ K, X.idx K ≃ Y.idx K
  board (K : ℕ+) (i : X.idx K) : Y.board (e K i) = X.board i
  act (K : ℕ+) (f : Shift B) (i : X.idx K) : e K (X.act f i) = Y.act f (e K i)

namespace Perm
variable (p : Perm X Y)

@[instance_reducible]
def symm : Perm Y X where
  e K := (p.e K).symm
  board K i := by rw [← p.board, Equiv.apply_symm_apply]
  act K f i := (p.e K).injective (by rw [Equiv.apply_symm_apply,p.act,Equiv.apply_symm_apply])

def hom (F : Type) [Field F] : Arrow F X Y := Arrow.push _ p.board p.act

lemma sends (i : X.idx K) : (p.hom F).Sends i (p.e K i) := fun _ => rfl

lemma cancel : (p.hom F).seq (p.symm.hom F) = Arrow.id _ :=
  Arrow.ext (fun K i j => by
    have h := (p.sends (F := F) j).seq (p.symm.sends _)
    rw [show p.symm.e K (p.e K j) = j from Equiv.symm_apply_apply ..] at h
    exact h.compare (Arrow.sends_id _) i)

lemma natural (q : Perm X' Y') (a : Arrow F X X') (b : Arrow F Y Y')
    (h : ∀ K i j, a.m K i j = b.m K (q.e K i) (p.e K j)) :
    a.seq (q.hom F) = (p.hom F).seq b :=
  Arrow.ext (fun K i j => by
    obtain ⟨i,rfl⟩ := (q.e K).surjective i
    rw [(p.sends j).eval, ← h, Arrow.m_seq, finsum_eq_single _ i]
    · rw [q.sends i _, ite_eq_left rfl, one_mul]
    · intro k n
      rw [q.sends k _, ite_eq_right ((q.e K).injective.ne n.symm), zero_mul])

/-- `p` acting on left indices only. -/
def onLeft (i : (X.tensor Z).idx K) : (Y.tensor Z).idx K :=
  ⟨p.e K i.l,i.r,by rw [p.board]; exact i.disj⟩

def onRight (i : (Z.tensor X).idx K) : (Z.tensor Y).idx K :=
  ⟨i.l,p.e K i.r,by rw [p.board]; exact i.disj⟩

lemma left (i : (X.tensor Z).idx K) :
    ((p.hom F).tensor (Arrow.id Z)).Sends i (p.onLeft i) :=
  Arrow.Sends.tensor (p.sends i.l) (Arrow.sends_id i.r)

lemma right (i : (Z.tensor X).idx K) :
    ((Arrow.id Z).tensor (p.hom F)).Sends i (p.onRight i) :=
  Arrow.Sends.tensor (Arrow.sends_id i.l) (p.sends i.r)

variable (X Y Z)

def braid : Perm (X.tensor Y) (Y.tensor X) where
  e _ := {
    toFun i := ⟨i.r,i.l,i.disj.symm⟩
    invFun i := ⟨i.r,i.l,i.disj.symm⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  board _ _ := Finset.union_comm _ _
  act _ _ _ := rfl

def lunit : Perm (unit.tensor X) X where
  e _ := {
    toFun i := i.r
    invFun i := ⟨(),i,by change Disjoint ∅ _; simp⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  board _ _ := (Finset.empty_union _).symm
  act _ _ _ := rfl

def runit : Perm (X.tensor unit) X where
  e _ := {
    toFun i := i.l
    invFun i := ⟨i,(),by change Disjoint _ ∅; simp⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  board _ _ := (Finset.union_empty _).symm
  act _ _ _ := rfl

def assoc : Perm ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z)) where
  e _ := {
    toFun i :=
      ⟨i.l.l, ⟨i.l.r,i.r,(Finset.disjoint_union_left.mp i.disj).2⟩,
        Finset.disjoint_union_right.mpr ⟨i.l.disj,(Finset.disjoint_union_left.mp i.disj).1⟩⟩
    invFun i :=
      ⟨⟨i.l,i.r.l,(Finset.disjoint_union_right.mp i.disj).1⟩, i.r.r,
        Finset.disjoint_union_left.mpr ⟨(Finset.disjoint_union_right.mp i.disj).2,i.r.disj⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  board _ _ := (Finset.union_assoc ..).symm
  act _ _ _ := rfl

variable (F)

lemma pentagon (W : Stage B) :
    (((assoc W X Y).hom F).tensor (Arrow.id Z)).seq
      (((assoc W (X.tensor Y) Z).hom F).seq ((Arrow.id W).tensor ((assoc X Y Z).hom F))) =
    ((assoc (W.tensor X) Y Z).hom F).seq ((assoc W X (Y.tensor Z)).hom F) :=
  Arrow.ext (fun _ i j =>
    (((assoc W X Y).left j).seq
      (((assoc W (X.tensor Y) Z).sends _).seq ((assoc X Y Z).right _))).compare
      (((assoc (W.tensor X) Y Z).sends j).seq ((assoc W X (Y.tensor Z)).sends _)) i)

lemma hexagon :
    ((assoc X Y Z).hom F).seq
      (((braid X (Y.tensor Z)).hom F).seq ((assoc Y Z X).hom F)) =
    (((braid X Y).hom F).tensor (Arrow.id Z)).seq
      (((assoc Y X Z).hom F).seq ((Arrow.id Y).tensor ((braid X Z).hom F))) :=
  Arrow.ext (fun _ i j =>
    (((assoc X Y Z).sends j).seq
      (((braid X (Y.tensor Z)).sends _).seq ((assoc Y Z X).sends _))).compare
      (((braid X Y).left j).seq (((assoc Y X Z).sends _).seq ((braid X Z).right _))) i)

lemma triangle :
    ((assoc X unit Y).hom F).seq ((Arrow.id X).tensor ((lunit Y).hom F)) =
    ((runit X).hom F).tensor (Arrow.id Y) :=
  Arrow.ext (fun _ i j =>
    (((assoc X unit Y).sends j).seq ((lunit Y).right _)).compare ((runit X).left j) i)

variable {F X Y Z} (a : Arrow F X X') (b : Arrow F Y Y') (c : Arrow F Z Z')

lemma assoc_nat :
    ((a.tensor b).tensor c).seq ((assoc _ _ _).hom F) =
    ((assoc _ _ _).hom F).seq (a.tensor (b.tensor c)) :=
  natural _ _ _ _ (fun K i j => mul_assoc (a.m K i.l.l j.l.l)
    (b.m K i.l.r j.l.r) (c.m K i.r j.r))

lemma braid_nat :
    (a.tensor b).seq ((braid _ _).hom F) = ((braid _ _).hom F).seq (b.tensor a) :=
  natural _ _ _ _ (fun K i j => mul_comm (a.m K i.l j.l) (b.m K i.r j.r))

lemma lunit_nat :
    ((Arrow.id unit).tensor a).seq ((lunit _).hom F) = ((lunit _).hom F).seq a :=
  natural _ _ _ _ (fun K i j => by
    rw [Arrow.m_tensor, Arrow.sends_id _ _, ite_eq_left (by rfl), one_mul]
    rfl)

lemma runit_nat :
    (a.tensor (Arrow.id unit)).seq ((runit _).hom F) = ((runit _).hom F).seq a :=
  natural _ _ _ _ (fun K i j => by
    rw [Arrow.m_tensor, Arrow.sends_id _ _, ite_eq_left (by rfl), mul_one]
    rfl)

end Perm
end Deck
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
