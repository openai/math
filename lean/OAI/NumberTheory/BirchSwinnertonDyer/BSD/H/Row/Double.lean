module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Move

/-!
# Double tag manipulation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Filter Topology Mat
open scoped Classical ENNReal

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

namespace Reindex

/-- Pack a double address as tag ⊗ address. -/
def tag (A : Shape J) : Reindex (A+A) ((1+1)*A) := fun _ =>
  { toFun
    | .inl a => (.inl (),a)
    | .inr a => (.inr (),a)
    invFun
    | (.inl _, a) => .inl a
    | (.inr _, a) => .inr a
    left_inv := by rintro (_|_) <;> rfl
    right_inv := by rintro ⟨_|_,_⟩ <;> rfl }

def distrib (A B C : Shape J) : Reindex ((A+B)*C) (A*C+B*C) :=
  fun _ => Equiv.sumProdDistrib ..

theorem distrib_nat {E F : Shape J} (x : Mat A B K) (y : Mat C D K) (z : Mat E F K) :
    (distrib A C E).mat K ◆ (bidi x y) ⍟ z =
      bidi (x ⍟ z) (y ⍟ z) ◆ (distrib B D F).mat K := by
  ext j a b
  rw [mm_apply,mm_apply,mat_mm_apply,mm_mat_apply,kron_apply]
  rcases a with ⟨a,e⟩|⟨c,e⟩ <;> rcases b with ⟨b|d,f⟩
  · rfl
  · exact zero_mul _
  · exact zero_mul _
  · rfl

end Reindex


namespace Mat

/-- Two-by-two change on the tag. -/
def tagBlock (A : Shape J) (r s t u : J → K) : Mat (A+A) (A+A) K :=
  block (r • 1) (s • 1) (t • 1) (u • 1)

theorem tag_nat (A : Shape J) (r s t u : J → K) :
    (Reindex.tag A).mat K ◆ tagBlock A r s t u =
      tagBlock (1 : Shape J) r s t u ⍟ (1 : Mat A A K) ◆ (Reindex.tag A).mat K := by
  have h (v : J → K) (j a b) :
      (v • (1 : Mat A A K)) j a b =
      (v • (1 : Mat 1 1 K)) j () () * (1 : Mat A A K) j a b := by
    simp
  ext j a b
  rw [mm_apply,mm_apply,Reindex.mat_mm_apply,Reindex.mm_mat_apply,kron_apply]
  rcases a with ⟨_|_,a⟩ <;> rcases b with b|b
  · exact h r j a b
  · exact h s j a b
  · exact h t j a b
  · exact h u j a b

end Mat

namespace Deck

variable (G : Deck Base A)

/-- Two copies, tag at p. -/
@[instance_reducible] def double (p : Base) : Deck Base (A+A) :=
  ((leg p (1+1)).prod G).subset (fun j => Reindex.tag A j) (fun _ => Equiv.injective _)

theorem double_inlay (p : Base) :
    (G.double p).Inlay ((leg p (1+1)).prod G) (fun j => Reindex.tag A j) :=
  inlay_subset _ _ _


theorem double_stack (p : Base) : G.Stack G (G.double p) p where
  inl _ _ _ _ := ⟨fun e => e.2,fun e => ⟨fun _ => rfl,e⟩⟩
  inr _ _ _ _ := ⟨fun e => e.2,fun e => ⟨fun _ => rfl,e⟩⟩
  tagged _ _ _ e := by cases e.1 rfl

theorem inlay_distrib (H : Deck Base B) (p) :
    ((G.double p).prod H).Inlay ((G.prod H).double p)
      (fun j => Reindex.distrib A A B j) := by
  intro j q x y
  rcases x with ⟨_|_,_⟩ <;> rcases y with ⟨_|_,_⟩ <;>
    exact ⟨fun e => ⟨⟨e.1,e.2.1⟩,e.2.2⟩,fun e => ⟨e.1.1,e.1.2,e.2⟩⟩

end Deck

namespace Hub

variable {G : Deck Base A}

theorem Near.double {s} (h : m.Near s G) {p} (hp : p ∈ s) :
    m.Near s (G.double p) :=
  (near_leg (A:=1+1) hp).prod h

theorem plain_double (h : m.Plain G) (p) : m.Plain (G.double p) :=
  ((m.plain_leg p _).prod h).of_reindex (Reindex.tag A).symm (G.double_inlay p).symm


theorem free_double (h : m.Plain G) {r s t u} {p q}
    (ht : m.Free (.leg p _) (.leg q _) (tagBlock 1 r s t u)) :
    m.Free (G.double p) (G.double q) (tagBlock A r s t u) := by
  have hi (x) : m.Free ((Deck.leg x _).prod G) (G.double x) ((Reindex.tag A).mat K) :=
    (plain_double h x).inlay (G.double_inlay x)
  have g := (hi p).tr.mm ((ht.kron h).mm (hi q))
  rw [← tag_nat,Reindex.tr_mat,Reindex.sx_assoc] at g
  exact g

/-- Right-tag shear. -/
theorem free_shear (h : m.Plain G) (p) :
    m.Free (G.double p) (G.double p) (block 1 0 1 1) := by
  rw [show block 1 0 1 1 = tagBlock A (K:=K) 1 0 1 1 by simp [tagBlock]]
  refine free_double h ?_
  simp only [tagBlock,one_smul,zero_smul]
  apply Market.free_leg
  refine .of_forall fun j a b => ?_
  rw [block_apply,one_apply]
  rcases a with _|_ <;> rcases b with _|_ <;>
    simp [Matrix.one_apply] <;> split <;> simp

end Hub
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
