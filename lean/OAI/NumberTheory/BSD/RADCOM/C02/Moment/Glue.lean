module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Goal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Moment

open PP OAI.NumberTheory.HeckeWeil.G Layout
open scoped ENNReal

variable {ι : Type 1} {τ : Type} {X Y : Tile ι τ}

/-- An unnormalized pairing at one scale. -/
abbrev Scale (X Y : Tile ι τ) := ∀ ⦃A L⦄, X A L → Y A L → ℝ≥0∞

namespace Scale

def rev (r : Scale X Y) : Scale Y X := fun _ _ y x => r x y

def rank (r : Scale X Y) : Rank X := fun {_ _} x => r x (Y _ _).o

/-- Orthogonal row supports. -/
def Orth {A L} (x : X A L) (y : Y A L) : Prop :=
  ∃ B C, ∃ e : Mat B A, ∃ f : Mat C A,
    e.tr ⋄ f = 0 ∧ (∃ x₀, x = X.push e x₀) ∧ (∃ y₀, y = Y.push f y₀)

structure Laws [Nonempty ι] (r : Scale X Y) (J : ℝ) : Prop where
  mono {A L} {x x' : X A L} {y y' : Y A L} (hx : x ≤ x') (hy : y ≤ y') : r x y ≤ r x' y'
  lift_left {A L} (x : X A L) (y : Y A L) (s) :
    r (X.lift x s) y = ENNReal.ofReal (Real.exp (s / J)) * r x y
  lift_right {A L} (x : X A L) (y : Y A L) (s) :
    r x (Y.lift y s) = ENNReal.ofReal (Real.exp (s / J)) * r x y
  rel {A L M} (f : Hom L M) (x : X A L) (y : Y A L) : r (X.rel f x) (Y.rel f y) = r x y
  adj {A B L} (h : Bal A B) (f : Mat A B) (x : X A L) (y : Y B L) :
    r (X.push f x) y = r x (Y.push f.tr y)
  block {A L} (x x' : X A L) (y y' : Y A L) (h : Orth x y') :
    r x y + r x' y' ≤ r (x ⊔ x') (y ⊔ y')
  diag {A L} (x x' : X A L) (y y' : Y A L) (h : Orth x y') (h' : Orth x' y) :
    r (x ⊔ x') (y ⊔ y') = r x y + r x' y'

end Scale

/-- Prices, normalized with respect to opposite origins. -/
structure Glue (X Y : Tile ι τ) where
  desk (A L) : Desk (X A L) (Y A L)

variable [Nonempty ι]

namespace Glue

variable (D : Glue X Y)

def rev : Glue Y X := ⟨fun A L => (D.desk A L).rev⟩

/-- Generator environment. -/
def env : Env X where
  Q x := (D.desk _ _).Q x (Y _ _).o
  Gen := (D.desk _ _).Gen

def scale (J : ℝ) : Scale X Y :=
  fun {A L} x y => ENNReal.ofReal (mass A) * (D.desk A L).Q x y J

structure Laws : Prop where
  scale {J} (hJ : 0 < J) : (D.scale J).Laws J
  origin {J} (hJ : 0 < J) (A L) :
    (D.desk A L).Q (X A L).o (Y A L).o J = 1
  anti {A L J J'} (hJ : 0 < J) (hJJ' : J ≤ J') {x y t} :
    (D.desk A L).Q x y J ≤ ENNReal.ofReal (Real.exp (t / J)) →
    (D.desk A L).Q x y J' ≤ ENNReal.ofReal (Real.exp (t / J'))
  half {A L J} (hJ : 0 < J) (x y) :
    (D.desk A L).Q x y J ≤ max ((D.desk A L).Q x (Y A L).o (J / 2))
      ((D.desk A L).Q (X A L).o y (J / 2))
  ten {A B L M J} (hJ : 0 < J) {x y a b}
      (h : (D.desk A L).Q x y J ≠ ⊤) (h' : (D.desk B M).Q a b J ≠ ⊤) :
    (D.desk _ _).Q (X.ten x a) (Y.ten y b) J = (D.desk A L).Q x y J * (D.desk B M).Q a b J

/-! ## Results -/

structure Full : Prop where
  rev : D.rev.Laws
  desk (A L) : (D.desk A L).Laws
  env : D.env.Laws
  Q_iso {A B L J} (hJ : 0 < J) (e : Iso A B) (x y) :
    (D.desk B L).Q (X.push e.hom x) (Y.push e.inv.tr y) J = (D.desk A L).Q x y J
  Q_gate {A B : Rows ι} {L J} (hJ : 0 < J) (g : A.Gate B) (x y) :
    (D.desk B L).Q (X.push (.gate g) x) (Y.push (.gate g) y) J = (D.desk A L).Q x y J
  Q_stack {A L J} (hJ : 0 < J) (I : Slots) (x : I → X A L) (y : I → Y A L) :
    Fintype.card I * (D.desk _ _).Q (X.stack I x) (Y.stack I y) J =
      ∑ j, (D.desk A L).Q (x j) (y j) J
  align_rel {A L M} (f : Hom L M) {x y} (p : (D.desk A L).Align x y) :
    (D.desk A M).Align (X.rel f x) (Y.rel f y)
  align_gate {A B : Rows ι} {L} (g : A.Gate B) {x y} (p : (D.desk A L).Align x y) :
    (D.desk B L).Align (X.push (.gate g) x) (Y.push (.gate g) y)
  align_ten {A B L M} {x y a b} (p : (D.desk A L).Align x y) (p' : (D.desk B M).Align a b) :
    (D.desk _ _).Align (X.ten x a) (Y.ten y b)
  align_stack {A L} (I : Slots) (x : I → X A L) (y : I → Y A L)
      (p : ∀ j, (D.desk A L).Align (x j) (y j)) :
    (D.desk _ _).Align (X.stack I x) (Y.stack I y)
  realize : ∃ (W : Web (realm ι τ)) (_ : Lat W) (_ : AllTight W) (_ : Mark.Loose W),
      ∃ pt : Realizer X W,
        Works D.env pt ∧ TrivialCenter W ∧
        (∀ A L, (D.desk A L).Match (@pt A L)) ∧
        CubeLimit (F := realm ι τ)
          (X := fun a => X a.1 a.2) (Y := fun a => Y a.1 a.2)
          (fun a => D.desk a.1 a.2) (fun _ => X.ten) (W := W) (fun _ x => pt x)

end Glue

end OAI.NumberTheory.BSD.RADCOM.Moment

namespace OAI.NumberTheory.BSD.RADCOM.Moment.Glue

open PP

/-- Paired desk/PP realization theorem. -/
class API : Prop where
  rev {ι : Type 1} [Nonempty ι] {τ : Type} {X Y : Tile ι τ} {r : Scale X Y} {J}
      (h : r.Laws J) : r.rev.Laws J
  isRank {ι : Type 1} [Nonempty ι] {τ : Type} {X Y : Tile ι τ} {r : Scale X Y} {J}
      (h : r.Laws J) : IsRank X J r.rank
  full {ι : Type 1} [Nonempty ι] {τ : Type} {X Y : Tile ι τ} {D : Glue X Y}
      (h : D.Laws) : D.Full

end OAI.NumberTheory.BSD.RADCOM.Moment.Glue
