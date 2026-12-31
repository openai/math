module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Rotor

/-!
# Slot geometry in V, before stage specialization

Abstracting the raw vertical slots (horizontal slots by residue).
This isolates the geometric backend, where we obtain plates from
AJ jets, from the rank-heart specialization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

open Stage

variable {K : Ac.{0}} [Tensor K] (P : WireSys K)

/-- Vertical workspace films. -/
structure Plate where
  r : Track K
  film (b : ℝ) {X} : P.pred X → P.pred (X ⊗ₒ r.L)
  den (b : ℝ) : P.pred r.L

namespace Plate
variable {P} {Q : WireSys K} (D : Plate P)
    (res : P.Spec Q) (inc : Q.Emb P)

def projected (b) {X} (p : P.pred X) : Q.pred (X ⊗ₒ D.r.T b) :=
  Q.map (X ◁ₐ D.r.read b) (res.sp (D.film b p))

def flag (b a : ℝ) (X) : Q.pred (X ⊗ₒ D.r.T b) :=
  Q.map (X ◁ₐ D.r.read b) (res.sp (D.film a (⊤ : P.pred X)))

/-- Basic plate conditions across an interval. -/
structure Facts (A : ℝ) : Prop where
  within {b} (hb : b ∈ Set.Icc 0 A) {X} (p : P.pred X) :
    D.film b p ≤ D.film b ⊤
  mono {a b} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ A) {X} (p : P.pred X) :
    D.film a p ≤ D.film b p
  top {b} (hb : b ∈ Set.Icc 0 A) (X) :
    D.film b (⊤ : P.pred X) = P.ten.lcyl X (D.den b)
  size {b} (hb : b ∈ Set.Icc 0 A) : rk (D.den b) = P.mass (D.r.T b)
  read {b} (hb : b ∈ Set.Icc 0 A) : Q.map (D.r.read b) (res.sp (D.den b)) = ⊤
  cyl {b} (hb : b ∈ Set.Icc 0 A) (Y) {X} (p : P.pred X) :
    Q.map (tAssoc Y X (D.r.T b)).hom (D.projected res b (P.ten.lcyl Y p)) =
      Q.ten.lcyl Y (D.projected res b p)
  clear {b} (hb : b ∈ Set.Icc 0 A) {X} (p : Q.pred X) :
    D.projected res b (inc p) = Q.ten.cyl (D.r.T b) p

def trial (a b : ℝ) {X} (j : PPTrial P.pred Unit X) : ℝ :=
  @rk (Q.pred _) _ _ (j.read (S := Q.toRawPP.pull (tRight (D.r.T b)))
    (D.projected res b) (fun _ => D.flag res b a _))

/-- Gap cost in passive plates. -/
def gap (a b : ℝ) {X} (p : P.pred X) : ℝ :=
  rk (D.film b p) - rk (D.film b p ⊓ (P.ten.cyl D.r.L p ⊔ D.film a ⊤))

end Plate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
