module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Tick

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Stage
open Classical
variable {X Y : V.Flag} {s : Stage X Y}

@[xderive] theorem Eval.moment {A : V.Flag} {f : Fn} {a : V.Sub} {p : Pred}
    (h : s.Eval A f) (m : s.Mark a p) :
    s.Val (A.moment a) (fun x y => if p x y then f x y else 0) := by
  obtain ⟨u,e⟩ := h
  have l := Frame.Marks.legal m
  refine ⟨fun i => if s.run p i then u.res i else 0,by legal,?_,?_⟩
  · rw [u.moment m]
    congr 1; funext i; split <;> simp [*]
  · intro i; dsimp only [run] at *; rw [← e]
    split
    · exact ⟨u.mod i,rfl⟩
    · exact ⟨G.mod_zero,Scale.res_zero.symm⟩

end Stage
namespace Flag

def wiggle (X : V.Flag) (A) := (X ⊔ 0).moment A - (X ⊓ 0).moment A

@[legal] theorem legal_wiggle : Legal (@wiggle G κ C) := by unfold wiggle; legal

variable (X Z : V.Flag)

theorem wiggle_range (a b : ℝˢ) :
    X.wiggle (Z.cut a) - X.wiggle (Z.cut b) ≤ X.d₁ 0 := by
  unfold wiggle
  stage X Z
  intros
  split_ifs <;> trop

theorem wiggle_cell {a t d : ℝˢ} (m : G.Mod a) (l : G.Mod t) (e : G.Mod d)
    (p : a ≤ t) (n : 0 ≤ d) :
    |G.res' d e * X.moment (Z.cut t) -
      (X.pair (Z.clamp a (t+d) m (l.add e)) - X.pair (Z.clamp a t m l))| ≤
      G.res' d e * X.wiggle (Z.cut t) - G.res' d e * X.wiggle (Z.cut (t+d)) := by
  unfold wiggle
  stage X Z
  intro x z _ _
  rw [← mul_sub,mul_comm x]
  split_ifs
  · rw [← sub_mul,abs_mul]; trop
  · rw [← sub_mul,abs_mul, show max x 0 - min x 0 = |x| by trop]
    simp only [sub_self,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right (by trop) (abs_nonneg _)
  · trop
  · trop

end Flag

namespace Bins
variable (g : Bins G) (X Z : V.Flag)

theorem moments :
    |g.ht * ravg (fun p => Scale.sum (fun i => X.moment (g.part p Z i).lo)) -
      (X.pair (g.trim Z) - G.res g.a * X.tr)| ≤ g.err * X.d₁ 0 := by
  have m (t : ℝˢ) : G.Mod (max g.a (min t g.b)) := by trop [g.ma,g.mb]
  let F t := X.pair (Z.clamp g.a _ g.ma (m t))
  have q (t : ℝˢ) (l : g.a ≤ t) (h : t ≤ g.b) (mt : G.Mod t) :
      F t = X.pair (Z.clamp g.a t g.ma mt) := by
    unfold F
    simp only [min_eq_left h,max_eq_right l]
  have qa : F g.a = G.res g.a * X.tr := by
    unfold F
    rw [show Z.clamp g.a _ g.ma (m g.a) = V.const g.a g.ma by
      stage Z Z; intros; trop, Flag.pair_const]
  have qb : F g.b = X.pair (g.trim Z) := by
    unfold F
    rw [show Z.clamp g.a _ g.ma (m g.b) = Z.clamp g.a g.b g.ma g.mb by
      stage Z Z; intros; trop [g.ab]]
  rw [←qa,←qb]
  apply (g.quadrature F (fun t => g.err * X.wiggle (Z.cut t))
    (fun p i => X.moment (g.part p Z i).lo) ?_ ?_).trans
  · rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (X.wiggle_range ..) g.err_nn
  · intro p i hi t e l u
    have n : 0 ≤ g.error := by unfold error; trop [g.nn,g.k_ge]
    rw [q t l (by trop) (by trop [g.ma,g.mb]),
      q (t + g.error) (by trop) u (by trop [g.ma,g.mb]),
      show (g.part p Z i).lo = Z.cut t by
        change g.post p Z (hval i + 1) = _
        rw [post_succ,ite_eq_left hi, e]]
    exact X.wiggle_cell _ _ _ _ l n
  · intro p i h
    change X.moment (g.post p Z (hval i + 1)) = _
    rw [post_succ,ite_eq_right h,Flag.moment_bot]

end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
