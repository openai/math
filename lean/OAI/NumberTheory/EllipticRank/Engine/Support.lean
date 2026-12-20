module
public import OAI.NumberTheory.EllipticRank.Engine.Localize

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

variable {s : AlphabetH} {a b : Target s}
variable {I : NSA.Obj}

open Classical

@[internal] def Key.mk (k : Tag s) (t : ℝˢ) (i : Store s) : Key s := ★(⟨k,t,i⟩)

namespace Expr

@[internal] def support (x : Expr a) : HFinset (keys s) := ★(x.support)

@[internal] def sum (t : HFinset I) (x : I ⟶ᵢ exprs a) : Expr a :=
  ★(∑ i ∈ t, x i)

@[simp] theorem mem_support {j : Key s} {x : Expr a} :
    j ∈ x.support ↔ x.row j.tag j.time j.store ≠ 0 := by
  standardize; exact DFinsupp.mem_support_toFun x j

theorem mk_mem_support {k : Tag s} {t : ℝˢ} {i} {x : Expr a} :
    Key.mk k t i ∈ x.support ↔ x.row k t i ≠ 0 := by
  standardize; simp

@[simp] theorem support_zero : (0 : Expr a).support = ⊥ := by standardize; simp

variable (x y : Expr a)

theorem support_neg : (-x).support = x.support := by standardize; simp

theorem support_add : (x+y).support ≤ x.support ⊔ y.support := by
  standardize; exact DFinsupp.support_add

theorem support_map (w : WireMap a b) : (w.map x).support ≤ x.support := by
  intro j h; apply mem_support.mpr
  rw [mem_support,row_map] at h
  intro e; rw [e,WireMap.mapCoef_zero] at h; exact h rfl

theorem support_cut (U : Region s) :
    (cut U ⋆ₑ x).support ≤ x.support := by
  intro j h
  rw [mem_support,row_cut] at h
  split at h
  · exact mem_support.mpr h
  · exact (h rfl).elim

variable (f : Socket s) (d : ℝˢ)

theorem mem_post {i : Key s} :
    i ∈ (post f d ⋆ₑ x).support ↔ ∃ j : Key s, j ∈ x.support ∧ j.rename f d = i := by
  standardize
  simp only [Alphabet.post, DFinsupp.mem_support_toFun]
  constructor
  · intro h
    have : i.store ∈ Set.range f := by
      by_contra p
      exact h (Alphabet.Expr.post_off f d x i p)
    obtain ⟨j,rfl⟩ := Alphabet.Key.mem_range f d i this
    rw [Alphabet.Expr.post_apply] at h
    exact ⟨_,h,rfl⟩
  · rintro ⟨j,h,rfl⟩; rw [Alphabet.Expr.post_apply]; exact h

theorem mem_peek {i : Key s} :
    i ∈ (peek f ⋆ₑ x).support ↔ i.rename f 0 ∈ x.support := by
  standardize
  simp only [DFinsupp.mem_support_toFun,Alphabet.peek,Alphabet.Expr.peek_apply]

theorem card_post :
    HFinset.card (post f d ⋆ₑ x).support ≤ HFinset.card x.support := by
  have e : ∀ i, _ := fun i => mem_post x f d (i := i)
  standardize with e
  apply le_trans _ (Finset.card_image_le (f := Alphabet.Key.rename f d))
  exact Finset.card_le_card fun i m => Finset.mem_image.mpr ((e i).mp m)

theorem card_peek :
    HFinset.card (peek f ⋆ₑ x).support ≤ HFinset.card x.support := by
  have e : ∀ i, _ := fun i => mem_peek x f (i := i)
  standardize with e
  exact Finset.card_le_card_of_injOn (Alphabet.Key.rename f 0)
    (fun {i} => (e i).mp) (Alphabet.Key.rename_inj _ _).injOn

section
variable (S : HFinset I) (z : I ⟶ᵢ exprs a)

theorem support_sum :
    (sum S z).support ≤ splice S (opack fun i => support (z i)) := by
  standardize; intro k
  contrapose!
  simp only [DFinsupp.mem_support_toFun, Finset.mem_biUnion, DFinsupp.finsetSum_apply,
    not_exists, not_and, Decidable.not_not]
  intro h
  exact Finset.sum_eq_zero h
end

end Expr

@[internal] def Coef.sum {k : Tag s} (S : HFinset I) (z : I ⟶ᵢ coefs k a) : Coef k a :=
  ★(∑ i ∈ S, z i)

namespace Expr
variable (S : HFinset I) (z : I ⟶ᵢ exprs a)

theorem row_sum (k : Tag s) (t : ℝˢ) (i : Store s) :
    (sum S z).row k t i = Coef.sum S (opack fun j => row (z j) k t i) := by
  standardize; exact DFinsupp.finsetSum_apply ..

theorem map_sum (w : WireMap a b) :
    w.map (sum S z) = sum S (opack fun i => w.map (z i)) := by
  standardize; exact _root_.map_sum ..

theorem act_sum (u : Op s) :
    u ⋆ₑ sum S z = sum S (opack fun i => u ⋆ₑ z i) := by
  standardize; exact _root_.map_sum ..

theorem on_sum {U : Region s} (h : ∀ i ∈ S, On (z i) U) :
    (sum S z).On U := by
  intro k t i m
  standardize with h m
  rw [DFinsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun _ hi => h _ hi _ _ _ m
