module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermWindowAPI
public import OAI.CategoryTheory.Langlands.SwapRight

/-! Bundle cylinders at return germs. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

variable {R : Arith}

namespace PrimePlaces

open CategoryTheory.Langlands

variable (P : PrimePlaces R) (A B : R.Bundle) (b : ℝ) (p : Nat.Primes)

/-- Left cylinder at `p`. -/
def leftDepth (X : Sb (P.reduceDepth p b A.obj)) :
    Sb (P.reduceDepth p b (A.tensor B).obj) :=
  (tSwapRight _ _ _).hom.push ((tRight B.obj).sub X)

/-- Right cylinder at `p`. -/
def rightDepth (Y : Sb (P.reduceDepth p b B.obj)) :
    Sb (P.reduceDepth p b (A.tensor B).obj) :=
  (tAssoc _ _ _).inv.push ((tLeft A.obj).sub Y)

end PrimePlaces

namespace ReturnGerm

variable {P : PrimePlaces R} (γ : ReturnGerm P) (A B : R.Bundle) (b : ℝ)

/-- Left cylinder. -/
def left : γ.Cut A b → γ.Cut (A.tensor B) b :=
  γ.mapCut fun i => P.leftDepth A B b i.2.1

/-- Right cylinder. -/
def right : γ.Cut B b → γ.Cut (A.tensor B) b :=
  γ.mapCut fun i => P.rightDepth A B b i.2.1

/-- Cylinder laws (uniform for left and right). -/
structure IsCylinder (s : ℝ) (F : ∀ b, γ.Cut A b → γ.Cut B b) : Prop where
  bot (b : ℝ) : F b ⊥ = ⊥
  top (b : ℝ) : F b ⊤ = ⊤
  sup {b : ℝ} (X Y : _) : F b (X ⊔ Y) = F b X ⊔ F b Y
  inf {b : ℝ} (X Y : _) : F b (X ⊓ Y) = F b X ⊓ F b Y
  rank {b : ℝ} (X : _) : rk (F b X) = rk X * s
  project {b c : ℝ} (h : c ≤ b) (X : _) : γ.project B b c (F b X) = F c (γ.project A b c X)

namespace IsCylinder

variable {γ A B} {s : ℝ} {F : ∀ b, γ.Cut A b → γ.Cut B b} (h : γ.IsCylinder A B s F)
include h

lemma mono (b) : Monotone (F b) := by
  intro X Y hxy
  rw [← sup_eq_right, ← h.sup, sup_eq_right.mpr hxy]

variable {b} {c : ℝ}

lemma gap_map (X Y) : gap (F b X) (F b Y) = gap X Y * s := by
  rw [gap, gap, ← h.inf, h.rank, h.rank, sub_mul]

lemma dist_map (X Y) : dist (F b X) (F b Y) = dist X Y * s := by
  change rdist _ _ = rdist _ _ * _
  rw [rdist, rdist, h.gap_map, h.gap_map, add_mul]

variable [GermWindowAPI]

lemma bundle_rank : B.rank = A.rank * s := by
  have := h.rank (b := 1) ⊤
  rw [h.top, γ.rk_top B _, γ.rk_top A _, max_eq_left zero_le_one, one_mul, one_mul] at this
  exact this

lemma inflate_map (hc : c ≤ b) (X) : γ.inflate B b c (F c X) = F b (γ.inflate A b c X) := by
  symm
  apply eq_of_le_of_rk_ge
  · rw [← (γ.project_gc B b c).galois, h.project hc, γ.project_inflate A hc]
  · rw [γ.rk_inflate B hc, h.rank, h.rank, γ.rk_inflate A hc, add_mul, h.bundle_rank, mul_assoc]

lemma map_mark (b c : ℝ) : F b (γ.mark A b c) = γ.mark B b c := by
  rw [mark, ← h.inflate_map (min_le_left ..), h.bot, mark]

end IsCylinder

end ReturnGerm

/-- Interface to pointwise bundle cylinders. -/
class GermCylinderAPI : Prop extends GermWindowAPI where
  cyl_left {R : Arith} {P : PrimePlaces R} (γ : ReturnGerm P) (A B : R.Bundle) :
    γ.IsCylinder A (A.tensor B) B.rank (γ.left A B)
  cyl_right {R : Arith} {P : PrimePlaces R} (γ : ReturnGerm P) (A B : R.Bundle) :
    γ.IsCylinder B (A.tensor B) A.rank (γ.right A B)
  left_cutOf {R : Arith} {P : PrimePlaces R} (γ : ReturnGerm P) (A B : R.Bundle)
    (b : ℝ) (U : ∀ i, Sb (P.depthFam b A.obj i)) :
    γ.left A B b (γ.cutOf U) = γ.cutOf fun i => P.leftDepth A B b i.2.1 (U i)
  right_cutOf {R : Arith} {P : PrimePlaces R} (γ : ReturnGerm P) (A B : R.Bundle)
    (b : ℝ) (V : ∀ i, Sb (P.depthFam b B.obj i)) :
    γ.right A B b (γ.cutOf V) = γ.cutOf fun i => P.rightDepth A B b i.2.1 (V i)

namespace ReturnGerm
export GermCylinderAPI (cyl_left cyl_right left_cutOf right_cutOf)
end ReturnGerm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
