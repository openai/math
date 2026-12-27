module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Double

/-!
# Comparing probes, stably under tensor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Flat Filter Mat Real
open scoped Topology ENNReal Classical

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

/-- Right half of a contraction, with normalization. -/
structure Tester (m : Hub J K) (A : Shape J) where
  normer : J → ℝ
  col : Shape J
  deck : Deck Base col
  mat : Mat A col K

namespace Tester

@[instance_reducible]
def ten (r : Tester m A) (s : Tester m B) : Tester m (A*B) where
  normer := r.normer + s.normer
  col := r.col * s.col
  deck := r.deck.prod s.deck
  mat := r.mat ⍟ s.mat

def bill (r : Tester m A) (d n) (F : Deck Base B) (x : Mat B A K) :=
  m.w d (n + r.normer) F r.deck (x ◆ r.mat)

def EqualVia (r : Tester m A) (s : Tester m B) (f : Mat B A K) : Prop :=
  ∀ d n {C} (F : Deck Base C) x, r.bill d n F x = s.bill d n F (x ◆ f.tr)

def Climb (r s : Tester m A) : Prop :=
  ∀ {d}, 0 < d → ∀ n {B} (F : Deck Base B) x, s.bill d n F x ≤ r.bill d n F x

variable {r r' : Tester m A} {s s' : Tester m B}

private theorem equal (u : Reindex A B) (v : Reindex r.col s.col)
    (h : r.deck.Inlay s.deck (fun j => v j)) (k : u.mat K ◆ r.mat = s.mat ◆ v.mat K)
    (e : r.normer = s.normer) : r.EqualVia s (u.mat K) := by
  intro d n C F x
  rw [bill,bill,e,Reindex.tr_mat, ← m.w_reix_right F v h, mm_assoc x,
      ← u.sx_assoc r.mat,k]
  simp

theorem swap (r : Tester m A) (s : Tester m B) :
    (r.ten s).EqualVia (s.ten r) ((Reindex.swap A B).mat K) :=
  equal _ _ (r.deck.inlay_swap s.deck) (Reindex.swap_nat r.mat s.mat) (add_comm ..)

theorem assoc (r : Tester m A) (s : Tester m B) (t : Tester m C) :
    ((r.ten s).ten t).EqualVia (r.ten (s.ten t)) ((Reindex.assoc A B C).mat K) :=
  equal _ _ (r.deck.inlay_assoc s.deck t.deck) (Reindex.assoc_nat r.mat s.mat t.mat)
    (add_assoc ..)

private theorem bill_bend (r : Tester m A) (s : Tester m B)
    (d n) (F : Deck Base C) (x) :
    (r.ten s).bill d n F x =
      s.bill d (n+r.normer) (F.prod r.deck) (x ◆ r.mat ⍟ (1 : Mat B B K)).bend := by
  simp only [bill,ten,add_assoc]
  rw [← bend_mm,m.w_bend,mm_assoc,kron_mm,mm_one,one_mm]

theorem Climb.refl (r : Tester m A) : r.Climb r := by intro _ _ _ _ _ _; exact le_rfl

theorem Climb.ten (hr : r.Climb r') (hs : s.Climb s') :
    (r.ten s).Climb (r'.ten s') := by
  intro d hd n C F x
  apply le_trans (b:=(r'.ten s).bill d n F x)
  · rw [bill_bend,bill_bend]
    exact hs hd ..
  · rw [swap r',swap r,bill_bend,bill_bend]
    exact hr hd ..

@[instance_reducible]
def double (r : Tester m A) (p : Base) : Tester m (A+A) where
  normer := tariff 2 ‖p‖ + r.normer
  col := r.col + r.col
  deck := r.deck.double p
  mat := bidi r.mat r.mat

theorem distrib (r : Tester m A) (s : Tester m B) (p : Base) :
    ((r.double p).ten s).EqualVia ((r.ten s).double p) ((Reindex.distrib A A B).mat K) :=
  equal _ _ (r.deck.inlay_distrib s.deck p) (Reindex.distrib_nat r.mat r.mat s.mat)
    (add_assoc ..)

private def tag (m : Hub J K) (p : Base) : Tester m (1+1) where
  normer := tariff 2 ‖p‖
  col := 1+1
  deck := Deck.leg p _
  mat := 1

private theorem via_tag (r : Tester m A) (p : Base) :
    (r.double p).EqualVia ((tag m p).ten r) ((Reindex.tag A).mat K) := by
  refine equal _ _ (r.deck.double_inlay p) ?_ rfl
  simp only [tag,double,ten]
  ext j a b
  rw [mm_apply,mm_apply,Reindex.mat_mm_apply,Reindex.mm_mat_apply,kron_apply,one_apply,Matrix.one_apply]
  rcases a with ⟨_|_,a⟩ <;> rcases b with b|b
  · rw [_root_.ite_eq_left (by rfl),one_mul]; rfl
  · rw [_root_.ite_eq_right (by intro k; cases k),zero_mul]; rfl
  · rw [_root_.ite_eq_right (by intro k; cases k),zero_mul]; rfl
  · rw [_root_.ite_eq_left (by rfl),one_mul]; rfl

theorem Climb.double (hr : r.Climb r') {p q : Base} (h : ‖q‖ = ‖p‖ + ‖q-p‖) :
    (r.double p).Climb (r'.double q) := by
  have ht : (tag m p).Climb (tag m q) := by
    intro d hd n C F x
    have e : ((1+1 : Shape J)).card = 2 := by ext; change Fintype.card (Unit ⊕ Unit) = 2; decide
    simp only [bill,tag,h,tariff_add]
    have := m.w_move (n:=n+tariff 2 ‖p‖) F (.leg p _) hd (q-p) x (1 : Mat (1+1) (1+1) K)
    rw [Deck.atPos_leg,add_sub_cancel,e,add_assoc] at this
    exact this
  intro d hd n C F x
  rw [via_tag, via_tag]
  exact ht.ten hr hd ..

end Tester
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
