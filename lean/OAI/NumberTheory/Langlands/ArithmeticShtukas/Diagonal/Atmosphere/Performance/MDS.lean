module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Performance.Cost

/-!
# Remaining profile condition for strength
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

namespace Performance

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}
  [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F} (π : Performance P w)

def Image {d : ℝ} (p : Sb (B.W.eval d (F X))) : Prop :=
  ∃ (Z : K) (f : P.arr Z X), (π.eval d f).range = p

structure MDS : Prop where
  sub (X Y : K) (d : ℕ → ℝ) (s : ∀ i, Sb (B.W.eval (d i) (F X)))
      (n : ℕ) (h : ∀ i, π.Image (s i)) :
    ∃ f : P.arr X Y, ∀ i < n, ∀ t,
      (len B.C).profile ((π.eval (d i) f).push (s i)).obj t =
        min ((len B.C).profile (s i).obj t) (B.W.rank (F Y))
  quot (X Y : K) (d : ℕ → ℝ) (s : ∀ i, Sb (B.W.eval (d i) (F Y)))
      (n : ℕ) (h : ∀ i, π.Image (s i)) :
    ∃ f : P.arr X Y, ∀ i < n, ∀ t,
      (len B.C).profile (π.eval (d i) f ≫ₐ (s i).proj).range.obj t =
        min ((len B.C).profile (s i).quot t) (B.W.rank (F X))

end Performance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
