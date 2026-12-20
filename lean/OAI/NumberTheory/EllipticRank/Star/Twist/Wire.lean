module

public import OAI.NumberTheory.EllipticRank.Star.Twist.Stage
public import OAI.NumberTheory.EllipticRank.Star.Twist.Route

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Twist
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor
open Equiv

local notation "PureK" => OAI.NumberTheory.RankCircuits.Modular.Pure
local notation "Sm" => OAI.NumberTheory.RankCircuits.Modular.Small

variable {S X A : Type} {C : Cut S} {s t : S}

def bridge (hs : s ∉ C.right) (ht : t ∉ C.left) (X : Type) :
    Fork C (Layout.wire s t X) :=
  (Fork.atomLeft hs _).prod (Fork.atomRight ht _)

open scoped Classical

/-- Contract rotated packet against left/right functionals. -/
private theorem contract [Fintype X] (hs : s ∉ C.right) (ht : t ∉ C.left)
    {n : ℕ} (σ : Perm (Fin n)) (l r : Fin n → X → ℚ) (scl : Fin n → ℚ) :
    (∑ x : Fin n → X × X, ∏ i, (scl i * (l i (x i).1 * r i (x i).2)) *
        wire X ℚ ((bridge hs ht X).rotate σ x i)) =
      ∏ i, scl i * (∑ d, l i d * r (σ i) d) := by
  have e (i) : scl i * (∑ d, l i d * r (σ i) d) =
      ∑ d : X × X, (scl i * (l i d.1 * r (σ i) d.2)) * wire X ℚ d := by
    simp [Fintype.sum_prod_type, wire, Finset.mul_sum]
  simp_rw [e]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv ((bridge hs ht X).rotate σ) _ _ fun x => ?_
  simp only [Finset.prod_mul_distrib]
  rw [← Equiv.prod_comp σ (fun i => r i (x i).2)]
  rfl

private def costSign (a : A) (l : A → Bool) : ℚ := if l a then 1 else -1

private def changeMask (a : A) : Perm (A → Bool) :=
  Equiv.piCongrRight fun i => if i = a then Equiv.swap true false else Equiv.refl _

/-- Subset-sum mask; matched lane uses flipped bit for its current symbol. -/
private def overlayMat [Fintype A] (m : A → ℚ) (l : A → Bool) : ℚ :=
  ∑ i, if l i then m i else 0

private theorem flipped [Fintype A] (m : A → ℚ) (l : A → Bool) (a : A) :
    costSign a l * (overlayMat m l - overlayMat m (changeMask a l)) = m a := by
  rw [overlayMat, overlayMat, ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · cases e : l a <;> simp [e, costSign, changeMask]
  · intro i _ h
    simp [changeMask, h]
  simp

variable [Fintype X] [Fintype A] (L R : A → X → ℚ)

/-- Matrices pairing to requested outer product up to sign. -/
private theorem matrices (hl : ∀ a x, Whole (L a x)) (hr : ∀ a x, Whole (R a x)) :
    ∃ (lm rm : (A → Bool) → X → X ⊕ X → ℚ) (b c : ℕ),
      (∀ l x d, Sm b (lm l x d)) ∧ (∀ r y d, Sm c (rm r y d)) ∧
      ∀ l a x y, costSign a l * ∑ d, lm l x d * rm (changeMask a l) y d =
        L a x * R a y := by
  let W x y a := L a x * R a y
  have ow x y l : Whole (overlayMat (W x y) l) := by
    apply Whole.sum
    intro a _
    split
    · exact (hl a x).mul (hr a y)
    · exact Whole.zero
  let δ (x y : X) : ℚ := if x = y then 1 else 0
  have od x y : Whole (δ x y) := by
    unfold δ; split
    · exact Whole.one
    · exact Whole.zero
  let lm l x := Sum.elim (fun y => overlayMat (W x y) l) (δ x)
  let rm r y := Sum.elim (δ y) (fun x => -overlayMat (W x y) r)
  obtain ⟨b,hb⟩ := OAI.NumberTheory.RankCircuits.Modular.Small.exists_forall
    (f := fun p : (A → Bool) × X × (X ⊕ X) => lm p.1 p.2.1 p.2.2) (by
      rintro ⟨l,x,d|d⟩
      · exact ow x d l
      · exact od x d)
  obtain ⟨c,hc⟩ := OAI.NumberTheory.RankCircuits.Modular.Small.exists_forall
    (f := fun p : (A → Bool) × X × (X ⊕ X) => rm p.1 p.2.1 p.2.2) (by
      rintro ⟨r,y,d|d⟩
      · exact od y d
      · simpa [rm] using Whole.zero.sub (ow d y r))
  refine ⟨lm,rm,b,c,fun _ _ _ => hb (_,_,_), fun _ _ _ => hc (_,_,_), ?_⟩
  intro l a x y
  simpa [Fintype.sum_sum_type, lm, rm, δ, ← sub_eq_add_neg, W] using flipped (W x y) l a

theorem wireStage [Fintype S] (hs : s ∉ C.right) (ht : t ∉ C.left)
    (hl : ∀ a x, Whole (L a x)) (hr : ∀ a x, Whole (R a x)) :
    Nonempty (Stage (bridge hs ht (X ⊕ X)) (wire _ ℚ)
      (Layout.wire s t X) (fun a => tmul (L a) (R a))) := by
  obtain ⟨lm,rm,b,c,hb,hc,hm⟩ := matrices L R hl hr
  refine ⟨{
    Mask := A → Bool
    jump := changeMask
    height := b+c
    mat := fun l r p => lm l p.1.1 p.2.1 * rm r p.1.2 p.2.2
    pure := ?_
    sign := costSign
    sign_small := ?_
    run := ?_
  }⟩
  · intro l r
    apply OAI.NumberTheory.RankCircuits.Modular.Pure.mul
    · refine pure_at (s := s) ?_ (fun _ => hb _ _ _)
      intro p q h
      dsimp only
      rw [h.1.1 rfl, h.2.1 rfl]
    · refine pure_at (s := t) ?_ (fun _ => hc _ _ _)
      intro p q h
      dsimp only
      rw [h.1.2 rfl, h.2.2 rfl]
  · intro a l
    unfold costSign
    split
    · exact OAI.NumberTheory.RankCircuits.Modular.Small.one
    · exact ⟨by norm_num, -1, by norm_num⟩
  · intro n u l r σ hσ h y
    refine (contract hs ht σ (fun i => lm (l i) (y i).1) (fun i => rm (r i) (y i).2)
      (fun i => costSign (u i) (l i))).trans ?_
    simp only [h, hm, tmul_apply, Finset.prod_mul_distrib]
    rw [← Equiv.prod_comp σ (fun i => R (u i) (y i).2)]
    simp only [hσ]

end Twist
end OAI.NumberTheory.EllipticRank.Star
