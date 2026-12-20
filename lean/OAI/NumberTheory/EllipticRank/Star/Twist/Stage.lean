module

public import OAI.NumberTheory.EllipticRank.Star.Twist.Cut

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Twist
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor
open Equiv

local notation "PureK" => OAI.NumberTheory.RankCircuits.Modular.Pure
local notation "Sm" => OAI.NumberTheory.RankCircuits.Modular.Small

variable {S X Y Z A : Type} {C : Cut S} {L : Layout S X} {M : Layout S Y}

/-- A fixed extraction rule from twisted tensor powers. Left/right masks go
together via `jump` at each symbol. If lanes are permuted preserving symbols
and matching masks, applying a product of kernels depending on masks
(and scalar correction depending also on symbols) to the twist produces
the symbol-controlled outputs. -/
structure Stage [Fintype X] (F : Fork C L) (t : X → ℚ)
    (M : Layout S Y) (v : A → Y → ℚ) where
  Mask : Type
  [fin : Fintype Mask]
  [ne : Nonempty Mask]
  jump : A → Perm Mask
  height : ℕ
  mat : Mask → Mask → Y × X → ℚ
  pure (l r) : PureK height (M.prod L) (mat l r)
  sign : A → Mask → ℚ
  sign_small (a l) : Sm 0 (sign a l)
  run (n : ℕ) (u : Fin n → A) (l r : Fin n → Mask) (σ : Perm (Fin n))
    (sym : ∀ i, u (σ i) = u i) (match_ : ∀ i, r (σ i) = jump (u i) (l i)) (y : Fin n → Y) :
    (∑ x : Fin n → X, ∏ i,
      (sign (u i) (l i) * mat (l i) (r i) (y i,x i)) *
        t (F.rotate σ x i)) =
      ∏ i, v (u i) (y i)

attribute [instance] Stage.fin Stage.ne

variable [Fintype S]

theorem pure_prod {n k : ℕ} {f : Fin n → X → ℚ}
    (h : ∀ i, PureK k L (f i)) :
    PureK (k*n) L (fun x => ∏ i, f i x) := by
  choose g hg hk he using fun i => OAI.NumberTheory.RankCircuits.Modular.Pure.iff.mp (h i)
  refine OAI.NumberTheory.RankCircuits.Modular.Pure.iff.mpr ⟨fun s x => ∏ i, g i s x, ?_, ?_, ?_⟩
  · exact fun s _ _ hx => Finset.prod_congr rfl fun i _ => hg i s _ _ hx
  · intro s x
    simpa using OAI.NumberTheory.RankCircuits.Modular.Small.prod (s := Finset.univ)
      (f := fun i => g i s x) (fun i _ => hk i s x)
  · intro x
    simp_rw [he]
    rw [Finset.prod_comm]

namespace Stage

variable [Fintype X] {F : Fork C L} {t : X → ℚ} {v : A → Y → ℚ}
variable (P : Stage F t M v)

def pow (q : ℕ) :
    Stage (F.pow q) (tpow t q) (M.pow q)
      (fun u : Fin q → A => fun y => ∏ j, v (u j) (y j)) where
  Mask := Fin q → P.Mask
  jump u := Equiv.piCongrRight fun j => P.jump (u j)
  height := P.height * q
  mat l r w := ∏ j, P.mat (l j) (r j) (w.1 j,w.2 j)
  pure l r := pure_prod fun j =>
    (P.pure (l j) (r j)).pull (M := (M.pow q).prod (L.pow q))
       (a := fun w => (w.1 j,w.2 j)) (fun _ _ _ h => ⟨h.1 j,h.2 j⟩)
  sign u l := ∏ j, P.sign (u j) (l j)
  sign_small u l := by
    simpa using OAI.NumberTheory.RankCircuits.Modular.Small.prod (s := Finset.univ)
      (f := fun j => P.sign (u j) (l j)) (fun _ _ => P.sign_small _ _)
  run n u l r σ h g y := by
    conv_rhs => rw [Finset.prod_comm]
    have he (j : Fin q) := P.run n (fun i => u i j) (fun i => l i j) (fun i => r i j)
      σ (fun i => congrFun (h i) j) (fun i => congrFun (g i) j) (fun i => y i j)
    simp_rw [← he]
    rw [Fintype.prod_sum]
    let e : (Fin n → Fin q → X) ≃ (Fin q → Fin n → X) :=
      ⟨fun x j i => x i j, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩
    refine Fintype.sum_equiv e _ _ fun x => ?_
    simp only [tpow_apply, ← Finset.prod_mul_distrib]
    rw [Finset.prod_comm]; rfl

open scoped Classical

/-- Spectator fixed pages carried along as first component. -/
def carry [Fintype Z] {N : Layout S Z} (G : Fork C N) (w : Z → ℚ) (h : G.Fixed w) :
    Stage (G.prod F) (tmul w t) (N.prod M)
      (fun a => tmul w (v a)) where
  Mask := P.Mask
  jump := P.jump
  height := P.height
  mat l r p := P.mat l r (p.1.2,p.2.2) * if p.1.1 = p.2.1 then 1 else 0
  pure l r :=
    ((P.pure l r).pull (M := (N.prod M).prod (N.prod L))
       (a := fun p => (p.1.2,p.2.2)) (fun _ _ _ h => ⟨h.1.2,h.2.2⟩)).mul
      (OAI.NumberTheory.RankCircuits.Modular.Pure.eq (L := (N.prod M).prod (N.prod L))
        (M := N) (a := fun p => p.1.1) (a' := fun p => p.2.1)
        (fun _ _ _ h => h.1.1) (fun _ _ _ h => h.2.1))
  sign := P.sign
  sign_small := P.sign_small
  run n u l r σ hu hr y := by
    conv_rhs => simp only [tmul_apply, Finset.prod_mul_distrib]
    change _ = tpow w n (Prod.fst ∘ y) * ∏ i, v (u i) ((Prod.snd ∘ y) i)
    rw [← P.run n u l r σ hu hr, ← h σ, Finset.mul_sum]
    symm
    refine Fintype.sum_of_injective
      (fun x : Fin n → X => fun i => ((y i).1,x i)) ?_ _ _ ?_ ?_
    · exact fun _ _ e => funext fun i => congrArg Prod.snd (congrFun e i)
    · intro p hp
      obtain ⟨i,hi⟩ : ∃ i, (y i).1 ≠ (p i).1 := by
        by_contra! he
        exact hp ⟨Prod.snd ∘ p, funext fun i => Prod.ext (he i) rfl⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    · intro x
      rw [tpow_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [tmul_apply, ↓reduceIte, mul_one]
      exact mul_left_comm _ _ _

end Stage
end Twist
end OAI.NumberTheory.EllipticRank.Star
