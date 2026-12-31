module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Linarith

/-!
# Strictification of lattice valuations

A lattice with a non-strict rank can be quotiented by the relation of rank
distance zero to obtain a ranked lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands

/-- An increasing valuation on a lattice. -/
structure RankFn (L : Type*) [Lattice L] where
  ofFn ::
  toFun : L → ℝ
  monotone' : Monotone toFun
  modular' (x y : L) : toFun (x ⊔ y) + toFun (x ⊓ y) = toFun x + toFun y

namespace RankFn

open NumberTheory.Langlands

variable {L : Type*} [Lattice L]

instance : FunLike (RankFn L) L ℝ where
  coe := toFun
  coe_injective := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl

@[ext] theorem ext {V W : RankFn L} (h : ∀ x, V x = W x) : V = W :=
  DFunLike.ext _ _ h

variable (V : RankFn L) {x y z : L}

theorem monotone : Monotone V := V.monotone'

theorem modular (x y : L) :
    V (x ⊔ y) + V (x ⊓ y) = V x + V y := V.modular' x y

/-- The preorder associated with a rank function. -/
def Rel (x y : L) : Prop := V (x ⊓ y) = V x

theorem rel_iff_sup : V.Rel x y ↔ V (x ⊔ y) = V y := by
  unfold Rel
  constructor <;> intro <;> linarith [V.modular x y]

theorem rel_of_le (h : x ≤ y) : V.Rel x y := congrArg _ (inf_eq_left.mpr h)

theorem rel_refl (x : L) : V.Rel x x := V.rel_of_le le_rfl

namespace Rel

variable {V}

theorem le (h : V.Rel x y) : V x ≤ V y :=
  (show V (x ⊓ y) = V x from h).ge.trans (V.monotone inf_le_right)

theorem down (h : V.Rel y z) (hxy : x ≤ y) : V.Rel x z := by
  rw [rel_iff_sup] at *
  exact le_antisymm ((V.monotone (sup_le_sup hxy le_rfl)).trans h.le)
    (V.monotone le_sup_right)

theorem up (h : V.Rel x y) (hyz : y ≤ z) : V.Rel x z :=
  le_antisymm (V.monotone inf_le_left) ((show V (x ⊓ y) = V x from h).ge.trans
    (V.monotone (inf_le_inf le_rfl hyz)))

theorem trans (hxy : V.Rel x y) (hyz : V.Rel y z) : V.Rel x z := by
  have h : V (x ⊓ y ⊓ z) = V x :=
    Eq.trans (hyz.down inf_le_right) hxy
  exact le_antisymm (V.monotone inf_le_left)
    (h.ge.trans (V.monotone (inf_le_inf inf_le_left le_rfl)))

theorem inf (h : V.Rel z x) (h' : V.Rel z y) : V.Rel z (x ⊓ y) := by
  rw [Rel, ← inf_assoc]
  exact Eq.trans (h'.down inf_le_left) h

theorem sup (h : V.Rel x z) (h' : V.Rel y z) : V.Rel (x ⊔ y) z := by
  rw [rel_iff_sup, sup_assoc]
  exact (V.rel_iff_sup.mp (h.up le_sup_right)).trans (V.rel_iff_sup.mp h')

end Rel

/-- Zero rank distance. -/
def setoid : Setoid L where
  r x y := V.Rel x y ∧ V.Rel y x
  iseqv := ⟨fun x => ⟨V.rel_refl x, V.rel_refl x⟩, fun h => h.symm,
    fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩

/-- Lattice with strictified rank. -/
def Quot := Quotient V.setoid

/-- Class in the quotient. -/
def mk (x : L) : V.Quot := Quotient.mk _ x

theorem mk_surjective : Function.Surjective V.mk := Quotient.mk_surjective

instance : PartialOrder V.Quot where
  le := Quotient.lift₂ V.Rel (by
    intro a b c d ha hb
    rcases ha with ⟨h₁, h₂⟩
    rcases hb with ⟨h₃, h₄⟩
    exact propext ⟨fun h => h₂.trans (h.trans h₃), fun h => h₁.trans (h.trans h₄)⟩)
  le_refl a := by obtain ⟨a, rfl⟩ := V.mk_surjective a; exact V.rel_refl a
  le_trans a b c := by
    obtain ⟨a, rfl⟩ := V.mk_surjective a
    obtain ⟨b, rfl⟩ := V.mk_surjective b
    obtain ⟨c, rfl⟩ := V.mk_surjective c
    exact Rel.trans
  le_antisymm a b := by
    obtain ⟨a, rfl⟩ := V.mk_surjective a
    obtain ⟨b, rfl⟩ := V.mk_surjective b
    exact fun h h' => Quotient.sound ⟨h, h'⟩

theorem mk_le_mk : V.mk x ≤ V.mk y ↔ V (x ⊓ y) = V x := Iff.rfl

theorem monotone_mk : Monotone V.mk := fun _ _ h => V.rel_of_le h

theorem mk_eq_mk : V.mk x = V.mk y ↔ V (x ⊓ y) = V (x ⊔ y) := by
  rw [le_antisymm_iff, mk_le_mk, mk_le_mk, inf_comm y]
  constructor
  · rintro ⟨h, h'⟩
    linarith [V.modular x y]
  · intro h
    exact ⟨le_antisymm (V.monotone inf_le_left) ((V.monotone le_sup_left).trans h.ge),
      le_antisymm (V.monotone inf_le_right) ((V.monotone le_sup_right).trans h.ge)⟩

instance : Lattice V.Quot where
  sup := Quotient.map₂ (· ⊔ ·) (by
    intro _ _ h _ _ h'
    rcases h with ⟨a,b⟩
    rcases h' with ⟨c,d⟩
    exact ⟨(a.up le_sup_left).sup (c.up le_sup_right),
      (b.up le_sup_left).sup (d.up le_sup_right)⟩)
  inf := Quotient.map₂ (· ⊓ ·) (by
    intro _ _ h _ _ h'
    rcases h with ⟨a,b⟩
    rcases h' with ⟨c,d⟩
    exact ⟨(a.down inf_le_left).inf (c.down inf_le_right),
      (b.down inf_le_left).inf (d.down inf_le_right)⟩)
  le_sup_left := by
    intro a b
    obtain ⟨a, rfl⟩ := V.mk_surjective a
    obtain ⟨b, rfl⟩ := V.mk_surjective b
    exact V.rel_of_le le_sup_left
  le_sup_right := by
    intro a b
    obtain ⟨a, rfl⟩ := V.mk_surjective a
    obtain ⟨b, rfl⟩ := V.mk_surjective b
    exact V.rel_of_le le_sup_right
  inf_le_left := by
    intro a b
    obtain ⟨a, rfl⟩ := V.mk_surjective a
    obtain ⟨b, rfl⟩ := V.mk_surjective b
    exact V.rel_of_le inf_le_left
  inf_le_right := by
    intro a b
    obtain ⟨a, rfl⟩ := V.mk_surjective a
    obtain ⟨b, rfl⟩ := V.mk_surjective b
    exact V.rel_of_le inf_le_right
  sup_le := by
    intro a b c
    obtain ⟨a, rfl⟩ := V.mk_surjective a
    obtain ⟨b, rfl⟩ := V.mk_surjective b
    obtain ⟨c, rfl⟩ := V.mk_surjective c
    exact Rel.sup
  le_inf := by
    intro a b c
    obtain ⟨a, rfl⟩ := V.mk_surjective a
    obtain ⟨b, rfl⟩ := V.mk_surjective b
    obtain ⟨c, rfl⟩ := V.mk_surjective c
    exact Rel.inf

instance : Ranked V.Quot where
  rk := Quotient.lift V (by
    rintro _ _ ⟨h,h'⟩
    exact le_antisymm h.le h'.le)
  rk_strictMono := by
    intro a b
    obtain ⟨a, rfl⟩ := V.mk_surjective a
    obtain ⟨b, rfl⟩ := V.mk_surjective b
    rw [lt_iff_le_not_ge, mk_le_mk, mk_le_mk, inf_comm b]
    rintro ⟨h,h'⟩
    exact show V a < V b from h ▸ (V.monotone inf_le_right).lt_of_ne h'
  rk_sup_add_rk_inf := by
    intro a b
    obtain ⟨a, rfl⟩ := V.mk_surjective a
    obtain ⟨b, rfl⟩ := V.mk_surjective b
    exact V.modular ..

@[simp] theorem mk_sup (x y : L) : V.mk (x ⊔ y) = V.mk x ⊔ V.mk y := rfl

@[simp] theorem mk_inf (x y : L) : V.mk (x ⊓ y) = V.mk x ⊓ V.mk y := rfl

@[simp] theorem rk_mk (x : L) : rk (V.mk x) = V x := rfl

instance [OrderTop L] : OrderTop V.Quot where
  top := V.mk ⊤
  le_top x := by obtain ⟨x, rfl⟩ := V.mk_surjective x; exact V.monotone_mk le_top

instance [OrderBot L] : OrderBot V.Quot where
  bot := V.mk ⊥
  bot_le x := by obtain ⟨x, rfl⟩ := V.mk_surjective x; exact V.monotone_mk bot_le

instance [BoundedOrder L] : BoundedOrder V.Quot := {}

@[simp] theorem mk_top [OrderTop L] : V.mk ⊤ = ⊤ := rfl

@[simp] theorem mk_bot [OrderBot L] : V.mk ⊥ = ⊥ := rfl

end RankFn

end OAI.Combinatorics.Langlands
