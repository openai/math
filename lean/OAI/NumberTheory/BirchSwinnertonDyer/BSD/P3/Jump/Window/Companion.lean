module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-! # Windows compatible with reduction

For jump law purposes there is very little compatibility required.
We only need reduction to the mod-`p` window, compatible with tubes,
elementary operators, and the depth filtration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Jump.Window
open SharedCat

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

structure Companion (W : Window p C) (n : ℕ) where
  lo : Window p C
  d_eq : lo.D = W.D
  killed : (p : End W.V)^n = 0
  red : W.V ⟶ lo.V
  tail_red (x) : (W.tail x).push red = lo.tail x
  tail_exact (x) :
    (W.tail x).push (p : End W.V).coeHom = W.tail x ⊓ kernelSubobject red
  repl_red (u c I) :
    (W.ops.repl u c I).coeHom ≫ red = red ≫ (lo.ops.repl u c I).coeHom
  tube_red {ι : Type} [Finite ι] {a : ι → Marker.Ori} (ha : Independent a) (S) :
    (W.tube a S).push red ≤ lo.tube a S

variable {W : Window p C} {n : ℕ}


/-- Identity companion when already killed by p. -/
def companionId (hp : (p : End W.V) = 0) (hn : (p : End W.V)^n = 0) :
    W.Companion n where
  lo := W
  d_eq := rfl
  killed := hn
  red := 𝟙 _
  tail_red _ := by simp
  tail_exact _ := by
    rw [hp]
    rw [show kernelSubobject (𝟙 W.V) = ⊥ by apply FM.ext_iff.mpr; simp]
    simp
  repl_red _ _ _ := by simp
  tube_red _ _ := by simp

/-- Including for coefficient `p^0`. -/
def companionZero (h : (p : End W.V)^0 = 0) : W.Companion 0 :=
  companionId (by rw [← mul_one (p : End W.V), show (1 : End W.V) = 0 by simpa using h, mul_zero]) h

end BSD.P3.Jump.Window

end OAI.NumberTheory.BirchSwinnertonDyer
