module
public import OAI.NumberTheory.EllipticRank.SAM.Ink
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Mask Flag IPred

namespace Mask
variable {A : NSA.Obj.{0}} (x : A ⟶ᵢ fixed ℕ)

/-- At height k, mask of cells with value ≥k. -/
@[internal] def wall (k : ℕˢ) : IPred A := ★(fun a => k ≤ x a)

@[simp] theorem mem_wall (a : A) (k) : a ∈ wall x k ↔ k ≤ x a := by standardize; rfl
end Mask

theorem pair_tick (F X : V.Flag) (U : V.Sub) (a : ℝˢ) (m : G.Mod a)
    (h : ∀ t, a < t → t ≤ a+1 → X.cut t = U) :
    F.pair (X ⊓ V.const (a+1)) - F.pair (X ⊓ V.const a) = F.moment U := by
  have p := Piece.integral_pulse a (a+1) m (m.add G.mod_one) (F.moment U)
  rw [Scale.res_add m G.mod_one] at p
  simp at p
  rw [←p,pair_comm F,pair_comm F,pair,pair]
  layer t
  rw [cut_inf,cut_inf,cut_const,cut_const,sub_sub_sub_cancel_right]
  split_ifs with s e
    <;> simp
    <;> grind

variable {A : NSA.Obj.{0}} {s : Screen A V} {X : V.Flag}
namespace Screen.Paint
variable (F : V.Flag) (x : A ⟶ᵢ fixed ℕ) (n : ℕˢ) [G.Small (HFin n)]

private theorem unit_wall (h : s.Paint (fun a => x a) X) (l : ∀ a, x a ≤ n) :
    F.pair X = Scale.sum (fun i : HFin n => F.moment (s.atSet (wall x (hval i+1)))) := by
  have m : G.Mod n := by simpa using G.small_mod (HFin n)
  have a := s.paint_const 0 G.mod_zero
  have b := s.paint_const n m
  let f (i : ℕˢ) := F.pair (X ⊓ V.const ((min i n : ℕˢ) : ℝˢ) (by
    xrtrop +cash [show min i n ≤ n from min_le_right ..]))
  have lf : Legal f := by unfold f; legal
  rw [show F.pair X = f n - f 0 by
    unfold f
    simp only [min_self,min_eq_left (show 0 ≤ n by standardize; omega),hnatCast_zero]
    rw [inf_of_le_left (h.mono b (fun a => hnatCast_le.mpr (l a))),
      inf_of_le_right (a.mono h (fun a => by xrtrop +cash)),const_zero,pair_zero,sub_zero],
    ←lf.sum_step n]
  focus_sum; intro i
  have r : hval i ≤ n := by standardize; omega
  have p : G.Mod (hval i) := by xrtrop +cash
  unfold f
  simp only [min_eq_left r,min_eq_left (show hval i+1 ≤ n by standardize; omega),
    hnatCast_add,hnatCast_one]
  refine pair_tick _ _ _ _ p fun t lo hi => h.slice ?_
  simp; intro a
  standardize with lo hi
  constructor
  · intro h; exact hi.trans (by exact_mod_cast h)
  exact fun h => Nat.cast_lt.mp (lo.trans_le h)

variable {u : ℝˢ}

/-- Pairing as discrete integral over walls. -/
theorem rise (h : s.Paint (fun a => u * x a) X) (l : ∀ a, x a ≤ n)
    (p : 0 ≤ u) (m : G.Mod u) :
    F.pair X =
    G.res u * Scale.sum (fun i : HFin n => F.moment (s.atSet (wall x (hval i+1)))) := by
  have k := s.paint_ink n x l 1 (by simpa using G.small_mod (HFin n)) G.mod_one
  simp only [one_mul] at k
  rw [←unit_wall F x n k l,h.eq (k.scale p m) (by simp),pair_comm F,scale_pair,pair_comm F,
    max_eq_left (show 0 ≤ G.res u by rtrop)]

/-- Dual formula on negative side. -/
theorem fall (h : s.Paint (fun a => -u * x a) X) (l : ∀ a, x a ≤ n)
    (p : 0 ≤ u) (m : G.Mod u) :
    F.pair X = G.res u * Scale.sum (fun i : HFin n =>
      F.moment (s.atSet (¬ₚwall x (hval i+1))) - F.tr) := by
  have mn : G.Mod n := by simpa using G.small_mod (HFin n)
  let y : A ⟶ᵢ fixed ℕ := ★(fun a => n - x a)
  have k := rise F y n ((h.shift (u*n) (m.mul mn)).congr (by
    intro a; standardize with l; rw [Nat.cast_sub (l a)]; ring))
    (by standardize; simp) p m
  rw [pair_comm F,shift_pair,pair_comm _ F, Scale.res_mul m mn] at k
  let f : HFin n ⟶ᵢ HFin n := ★(Fin.rev)

  rw [Scale.sum_sub (by legal) (by legal),Scale.sum_const,hcard_hFin,mul_sub,
    ←mul_assoc]

  rw [eq_sub_iff_add_eq,k]
  congr 1
  have hf : Function.Involutive (fun i => f i) := by intro; standardize; simp
  apply Scale.sum_bij (fun i => f i) (by legal) hf.bijective (by legal)
  intro i
  congr 2
  apply ipred_ext
  simp; intro a
  standardize
  simp only [Fin.val_rev]
  omega

end Screen.Paint
end OAI.NumberTheory.EllipticRank.SAM
