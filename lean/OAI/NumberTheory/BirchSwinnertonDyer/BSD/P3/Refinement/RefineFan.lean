module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SenseTxn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Broadcast

/-!
# Extending the broadcast

The operations from the wire, on any axis, extend through the addition
of arbitrary measurable durations. They continue to commute across axes
and be respected by the external product.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
  (M : Refinement R z c p)
  {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
  {x y : ℝ} {d d' : Pole}
  (f : R.OSat x d) (g : R.OSat y d') (n : ℕ)
  {B : AxBlock (Axis z) I} {C : AxBlock (Axis z) J} {D : AxBlock (Axis z) K}
  {i : I} {j : J}

private theorem lifts (hi : (B.k i).val = x) :
    ∃ a : Sat ((M.fplus n).mat B) ((M.fplus n).mat B) (.unary i (ordinary _ d)),
      (M.agreeTxn n B).Rel (M.agreeTxn n B) (R.fan f (c.val^n) B.ord i) a := by
  exact Track.can_extend f n M B i hi

/-- Unary operation on a refined frame. Use with B.k i naming x. -/
def fan (B : AxBlock (Axis z) I) (i : I) :
    Sat ((M.fplus n).mat B) ((M.fplus n).mat B) (.unary i (ordinary _ d)) :=
  if h : (B.k i).val = x then (M.lifts f n h).choose else 0

theorem fan_agree (hi : (B.k i).val = x) :
    (M.agreeTxn n B).Rel (M.agreeTxn n B)
      (R.fan f (c.val^n) B.ord i) (M.fan f n B i) := by
  rw [fan, _root_.dite_eq_left hi]
  exact (M.lifts f n hi).choose_spec

theorem fan_laws (hi : (B.k i).val = x) :
    Sat.Transfer.Laws (τ := fun d => Twist.unary i (ordinary _ d))
      (fun {_} f => M.fan (x := x) f n B i) := by
  exact M.ext_laws hi (fun f => M.fan_agree f n hi)

theorem fan_grow (a : I ↪ J) (h : B.Sub a C) (hi : (B.k i).val = x) :
    ((M.fplus n).grow a h).Rel ((M.fplus n).grow a h)
      (M.fan f n B i) (M.fan f n C (a i)) := by
  exact M.ext_grow a h hi (M.fan_agree f n hi)
     (M.fan_agree f n ((congrArg Subtype.val (h.eq i)).trans hi))

theorem fan_commute {j : I} (hi : (B.k i).val = x) (hj : (B.k j).val = y) (ne : i ≠ j) :
    (M.fan f n B i).Commutes (M.fan g n B j) := by
  exact M.ext_commute hi hj ne (M.fan_agree f n hi) (M.fan_agree g n hj)

theorem fan_red {m n : ℕ} (h : m ≤ n) (hi : (B.k i).val = x) :
    (M.redTxn h B).Rel (M.redTxn h B) (M.fan f n B i) (M.fan f m B i) := by
  exact M.ext_red h hi (M.fan_agree f n hi) (M.fan_agree f m hi)

variable (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D) (hd : Disjoint B.s C.s)

theorem fan_stack_right (hi : (B.k i).val = x)
    {t} (s : Concentrated ((M.fplus n).mat C) t) :
    (((M.fplus n).stack a b h k hd).right s).Rel
      (((M.fplus n).stack a b h k hd).right s)
      (M.fan f n B i) (M.fan f n D (a i)) := by
  exact M.ext_right a b h k hd hi (M.fan_agree f n hi)
     (M.fan_agree f n ((congrArg Subtype.val (h.eq i)).trans hi)) s

theorem fan_stack_left (hj : (C.k j).val = x)
    {t} (s : Concentrated ((M.fplus n).mat B) t) :
    (((M.fplus n).stack a b h k hd).left s).Rel
      (((M.fplus n).stack a b h k hd).left s)
      (M.fan f n C j) (M.fan f n D (b j)) := by
  exact M.ext_left a b h k hd hj (M.fan_agree f n hj)
     (M.fan_agree f n ((congrArg Subtype.val (k.eq j)).trans hj)) s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
