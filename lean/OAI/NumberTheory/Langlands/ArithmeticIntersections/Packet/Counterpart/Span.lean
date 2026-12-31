module

public import OAI.NumberTheory.Langlands.ArrayBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.IsScale.Asym
public import OAI.NumberTheory.Langlands.PPHom
public import OAI.NumberTheory.Langlands.RankPP.Ranked

/-!
# Comparing quotient predicates via asymptotic spans
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open Filter
open scoped Ac Topology

variable {U V H : RankPP Mat} {a b : Mat}

def rep {S : RankPP Mat} (a : Mat) (x : S.pred Mat.one) : S.pred a :=
  S.block (Mat.byCoord a) fun _ => x

/-- A scale m tending to zero. -/
structure Mill where
  α : Type
  l : Filter α
  neBot : l.NeBot
  m : α → ℝ
  pos : IsScale l m
  small : Tendsto m l (𝓝 0)

attribute [instance] Mill.neBot

/-- o(m) rank distance. -/
def Mill.Close (M : Mill) {P : Type} [Dist P] (x y : M.α → P) : Prop :=
  M.pos.Le (fun i => dist (x i) (y i)) (fun _ => 0)

/-- One side of the comparison. -/
structure Sleeve (U H : RankPP Mat) (M : Mill) where
  /-- quotient in source -/
  base : U.pred Mat.one
  /-- embed into hub -/
  enter : U.Hom H
  /-- quotient in passive amplification factor -/
  aux : M.α → H.pred Mat.one
  /-- length factor after scaling out m -/
  rate : ℝ
variable {M : Mill}

namespace Sleeve

variable (L : Sleeve U H M)

/-- Extending a source predicate by the passive quotient. -/
def amp (x : U.pred a) (i : M.α) : H.pred a :=
  L.enter x ⊔ rep a (L.aux i)

/-- Total denominator. -/
def hem (i : M.α) : H.pred Mat.one := L.enter L.base ⊔ L.aux i

variable (D : M.α → H.pred Mat.one)

/-- Pullback to D from the quotient. -/
def grab (x : U.pred a) (i : M.α) : H.pred a :=
  rep a (D i) ⊓ L.amp x i

structure Fit : Prop where
  /-- Passivity identity. -/
  pass : ∀ᶠ i in M.l, ∀ {a : Mat} (x : U.pred a),
    H.len (L.amp x i) - H.len (rep a (L.aux i)) = L.rate * M.m i * U.len x
  /-- Full image to o(m). -/
  dense : M.Close (fun i => D i ⊔ L.hem i) (fun _ => ⊤)

end Sleeve

variable (L : Sleeve U H M) (R : Sleeve V H M) (D : M.α → H.pred Mat.one)

/-- Source quotient predicates whose amplified pullbacks to D
agree up to o(m). -/
structure Tracks (x : U.pred a) (y : V.pred a) : Prop where
  left : rep a L.base ≤ x
  right : rep a R.base ≤ y
  close : M.Close (L.grab D x) (R.grab D y)

/-- Core conditions on comparison. -/
structure Rig : Prop where
  left : L.Fit D
  right : R.Fit D
  /-- Kernels agree to o(m). -/
  base : Tracks L R D L.base R.base

/-- The key consequence: the correspondence respects linear calculations
(in quotient convention) and scales lengths. -/
structure Related : Prop extends Rig L R D where
  bot {a : Mat} : Tracks L R D (rep a L.base) (rep a R.base)
  top {a : Mat} : Tracks L R D (⊤ : U.pred a) ⊤
  inf {a : Mat} {x x' : U.pred a} {y y'} :
    Tracks L R D x y → Tracks L R D x' y' → Tracks L R D (x ⊓ x') (y ⊓ y')
  sup {a : Mat} {x x' : U.pred a} {y y'} :
    Tracks L R D x y → Tracks L R D x' y' → Tracks L R D (x ⊔ x') (y ⊔ y')
  map {a b : Mat} (f : Mor a b) {x y} :
    Tracks L R D x y → Tracks L R D (U.map f x ⊔ rep b L.base) (V.map f y ⊔ rep b R.base)
  length {a : Mat} {x : U.pred a} {y} : Tracks L R D x y →
    L.rate * (U.len x - U.len (rep a L.base)) = R.rate * (V.len y - V.len (rep a R.base))

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
