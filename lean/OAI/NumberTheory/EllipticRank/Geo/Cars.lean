module

public import OAI.NumberTheory.EllipticRank.Geo.Wiring

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

/-- Partial permutation matrix acting in HX. -/
def liftS (S : Ferries p) := a.chip ★(S.op)
def backS (S : Ferries p) := a.chip ★(S.rev.op)

@[legal] theorem legal_liftS : Legal a.liftS := by unfold liftS; legal
@[legal] theorem legal_backS : Legal a.backS := by unfold backS; legal

variable (S : Ferries p) {P Q : Window p}

theorem lift_range (h : ★(∀ i, S.dst i → Q i)) : (a.liftS S).range ≤ a.view Q := by
  rw [←Hom.image_top,←a.view_top (P:=★(fun _ => True)) (by standardize; simp)]
  apply a.chip_sends
  standardize with h
  exact ⟨S.scalar,fun j _ e _ => h j (S.op_ne'.mp e).1⟩

theorem back_range (h : ★(∀ i, S.src i → P i)) : (a.backS S).range ≤ a.view P := by
  have eq : a.backS S = a.liftS ★(S.rev) := by
    unfold backS liftS; congr 1; standardize; rfl
  rw [eq]
  apply a.lift_range
  standardize with h; exact h

theorem back_lift (h : ★(S.src = P)) :
    (a.backS S).comp (a.liftS S) = a.proj P := by
  symm
  apply a.chip_mul
  standardize with h
  subst P
  exact ⟨S.rev.scalar,S.scalar,S.undo.symm⟩

theorem lift_back (h : ★(S.dst = Q)) :
    (a.liftS S).comp (a.backS S) = a.proj Q := by
  symm
  apply a.chip_mul
  standardize with h
  subst Q
  exact ⟨S.scalar,S.rev.scalar,S.redo.symm⟩

theorem separates (T : Ferries p) (h : ★(∀ i, S.dst i → T.dst i → False)) :
    (a.backS S).comp (a.liftS T) = 0 := by
  rw [← a.chip_zero (u:=★(0)) (by standardize; rfl)]
  symm
  apply a.chip_mul
  standardize with h
  refine ⟨S.rev.scalar,T.scalar,?_⟩
  symm
  funext z x
  change _ = (0:ℤ)
  by_contra e
  obtain ⟨i,g,k⟩ := Stock.edge_mul e
  exact h i (S.rev.op_ne.mp g).1 (T.op_ne'.mp k).1

/-- Mask length invariant under switch. -/
theorem trade (h : ★(∃ S : Switch p, S.src = P ∧ S.dst = Q)) :
    (a.view P).dim = (a.view Q).dim := by
  obtain ⟨T,h,g⟩ : ∃ T : Ferries p, ★(T.src = P) ∧ ★(T.dst = Q) := by
    standardize with h; exact h
  apply le_antisymm
  · rw [view,← a.back_lift T h, ← Hom.image_top, Hom.image_comp,Hom.image_top]
    exact (Hom.dim_image_le ..).trans (Sub.dim_mono (a.lift_range T
      (by standardize with g; rw [g]; simp)))
  · rw [view,← a.lift_back T g, ← Hom.image_top, Hom.image_comp,Hom.image_top]
    exact (Hom.dim_image_le ..).trans (Sub.dim_mono (a.back_range T
      (by standardize with h; rw [h]; simp)))

end Console
end OAI.NumberTheory.EllipticRank.Geo
