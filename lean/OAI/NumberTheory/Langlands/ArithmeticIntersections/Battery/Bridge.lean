module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import OAI.NumberTheory.Langlands.TensorMeasured

/-!
# Local proof interfaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery

/-- Construct wire system on a tensor-measured category. -/
def Read : Prop :=
  ∀ (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] [TensorMeasured C],
  ∃ S : WireSys C, S.Independent ∧ (∀ X, S.mass X = len C X) ∧
    ∀ {X Y} (f : Mor X Y), rk (S.map f ⊤) = (len C).rk f

/-- Realization of independent systems (weak consequence suffices). -/
def Realize : Prop :=
  ∀ (C : Ac.{0}) [Tensor C] (S : WireSys C), S.Independent →
  ∃ (D : Ac.{0}) (_ : Tensor D) (_ : Abel D) (_ : Measured D) (_ : TensorMeasured D)
    (F : TFun C D), (∀ X, len D (F X) = S.mass X) ∧
      ∀ {X Y} (f : Mor X Y), (len D).rk (F.map f) = rk (S.map f ⊤)

/-- Designated rank. -/
structure Mark (C : Ac.{0}) where
  x : C
  y : C
  f : Mor x y
  r : ℝ

variable {C : Ac.{0}} [Tensor C]

def Central (S : WireSys C) {Y} (q : S.pred Y) : Prop :=
  ∀ {X} (p : S.pred X), rk (S.ten.rect p q) = rk p * rk q

structure Straight (S : WireSys C) (m : Mark C) : Prop where
  ran : rk (S.map m.f ⊤) = m.r
  ran_central : Central S (S.map m.f ⊤)
  ker_central : Central S (S.pre m.f ⊥)

def trials (mass : C → ℝ) (marks : Set (Mark C)) : Set (WireSys C) :=
  {S | (∀ X, S.mass X = mass X) ∧ ∀ m ∈ marks, Straight S m}

/-- Upgrade trials to independence, making one designated arrow invertible. -/
def Upgrade : Prop :=
  ∀ (C : Ac.{0}) [Tensor C] (mass : C → ℝ) (marks : Set (Mark C))
    {X Z} (u : Mor X Z), mass X = mass Z →
    (∀ ε : ℝ, 0 < ε → ∃ S ∈ trials mass marks, mass X - ε < rk (S.map u ⊤)) →
    ∃ S ∈ trials mass marks, S.Independent ∧ rk (S.map u ⊤) = mass X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery
