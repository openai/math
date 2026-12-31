module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Act
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Stack
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Secant.SecantWires

/-!
# The two performances have common costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

namespace Performance

open Secant

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}
  [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F} (π : Performance P w)

private theorem bound (f : P.arr X Y) : Bound (π.cost f) (G.rank X) := by
  rw [← π.mass]
  exact bound_curve B.W _

private theorem factor (f : P.arr X Y) (g : P.arr Y Z) :
    Factor (G.rank Y) (π.cost (f ≫ₐ g)) (π.cost f) (π.cost g) := by
  change Factor _ (curve B.W (π.play (f ≫ₐ g))) _ _
  rw [← π.mass, π.seq]
  exact factor_curve B.W _ _

private theorem fires {s : P.arr (tUnit K) (tUnit K)} {f : P.arr X Y}
    (k : Desk.Stack f (P.act X s)) {a h δ ε : ℝ}
    (hh : 0 < h) (he : δ * G.rank X ≤ ε)
    (hs : π.Calibrated s a (a+h) δ) :
    Fires (π.cost f) a h ε (G.rank k.R) (P.residueRank k.x) (P.residueRank k.y) := by
  have fx := π.factor k.A k.x
  have fy := π.factor k.A k.y
  rw [k.first] at fx
  rw [k.second] at fy
  refine ⟨_, _, _, _, fun d _ hd => ?_, ?_, fx, fy, π.seed _, π.seed _⟩
  · exact (π.cost_zero ..).mpr ((hs.delay X).mono hd)
  · exact (sub_le_sub_right (mul_le_mul_of_nonneg_left k.upper hh.le) _).trans (hs.large he)

theorem common [G.Sound] [H.Sound]
    {B' : Cloud} {F' : TFun K B'.N} {w' : Weather G H B' F'}
    (π' : Performance P w') (ch : P.Charted) (cal : w.Vouched w')
    (f : P.arr X Y) (d : ℝ) : π.cost f d = π'.cost f d := by
  rcases le_total d 0 with hd|hd
  · rw [cost_nonpos _ _ hd, cost_nonpos _ _ hd]
  refine Ignite.eq ?_ (π.bound f) (π'.bound f) hd
  intro a h ε ha hh he
  obtain ⟨_, hδ, ht⟩ := tune G X he
  obtain ⟨s, l, r⟩ := π.calibrated_pair π' ch cal ha (lt_add_of_pos_right _ hh) hδ
  obtain ⟨k⟩ := Desk.stack ch f (P.act X s)
  exact ⟨_, _, _, k.lower, π.fires k hh ht l, π'.fires k hh ht r⟩

end Performance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
