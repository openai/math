module

import OAI.NumberTheory.Transcendence.Geo.An.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
public import OAI.AlgebraicGeometry.ZilberPink.Degree
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import OAI.AlgebraicGeometry.ZilberPink.AG.Imm
public import OAI.NumberTheory.Transcendence.Geo.An.Immersion

/-!
# Smooth projective embeddings and the twisting line bundle

Fiberwise trivialized by choosing (discontinuous) homogeneous coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Set Filter Topology
open AG _root_.AlgebraicGeometry.PSpace

/-- A smooth projective variety, embedded. -/
structure ProjectiveModel (X ι : Type) [Var X] [Fintype ι] where
  j : X → CP ι
  smooth : _root_.AlgebraicGeometry.Smooth (model X).π
  closedImm : ClosedImm j

namespace ProjectiveModel

variable {X ι : Type} [Var X] [Fintype ι] (B : ProjectiveModel X ι) {x : X}

lemma emb : HolEmbedding B.j := B.closedImm.imm.holEmbedding B.smooth

include B in
lemma compact : CompactSpace X := B.closedImm.isClosedEmbedding.compactSpace

def v (x : X) : ι → ℂ :=
  (CP.exists_rep_norm (B.j x) zero_lt_one).choose

lemma rep (x : X) : Rep (B.j x) (B.v x) :=
  (CP.exists_rep_norm (B.j x) zero_lt_one).choose_spec.1

lemma norm_v (x : X) : ‖B.v x‖ = 1 :=
  (CP.exists_rep_norm (B.j x) zero_lt_one).choose_spec.2

lemma some (x : X) : ∃ i, B.v x i ≠ 0 :=
  Function.ne_iff.mp (CP.rep_ne_zero (B.rep x))

variable {i : ι} {d : ℕ}

lemma chart : InChart (B.j x) i ↔ B.v x i ≠ 0 :=
  (B.rep x).inChart_iff.trans isUnit_iff_ne_zero

lemma open_v (h : B.v x i ≠ 0) : ∀ᶠ y in 𝓝 x, B.v y i ≠ 0 := by
  simp only [← B.chart] at *
  exact B.emb.continuous.continuousAt.eventually (CP.eventually_inChart h)

lemma v_div (h : B.v x i ≠ 0) (k) :
    B.v x k / B.v x i = normVec i (B.j x) k :=
  (div_eq_iff h).mpr (by rw [mul_comm]; exact ((B.rep x).mul_normVec (B.chart.mpr h) k).symm)

lemma ratio (h : B.v x i ≠ 0) (k) :
    HolAt (fun y => B.v y k / B.v y i) x :=
  (((CP.regAt_normVec (B.chart.mpr h)).comp (B.emb.holAt x)).apply k).congr
    ((B.open_v h).mono fun _ hy => (B.v_div hy k).symm)

/-- Holomorphic section of the twisting line bundle. -/
def Twist (d : ℕ) (s : X → ℂ) (x : X) : Prop :=
  ∀ ⦃i⦄, B.v x i ≠ 0 → HolAt (fun y => s y / B.v y i ^ d) x

variable {P : MvPolynomial ι ℂ}

lemma eval_div (hP : P.IsHomogeneous d) (h : B.v x i ≠ 0) :
    P.eval (B.v x) / B.v x i ^ d = P.eval (normVec i (B.j x)) := by
  rw [div_eq_iff (pow_ne_zero _ h), mul_comm]
  apply hom_eval_scale hP _ _ _ (by simp)
  intro k
  simpa using ((B.rep x).mul_normVec (B.chart.mpr h) k).symm

lemma twist_poly (hP : P.IsHomogeneous d) (x) :
    B.Twist d (fun y => P.eval (B.v y)) x :=
  fun _ h => (((CP.regAt_normVec (B.chart.mpr h)).comp (B.emb.holAt x)).mvEval P).congr
    ((B.open_v h).mono fun _ hy => (B.eval_div hP hy).symm)

lemma twist_v (d : ℕ) (i : ι) (x) : B.Twist d (fun y => B.v y i ^ d) x :=
  fun _ h => by simp only [← div_pow]; exact (B.ratio h i).pow d

variable {B} {s t : X → ℂ}

lemma twist_at (h : B.v x i ≠ 0) (hs : HolAt (fun y => s y / B.v y i ^ d) x) :
    B.Twist d s x :=
  fun _ hk => (hs.mul ((B.ratio hk i).pow d)).congr
    ((B.open_v h).mono fun _ hy => by
      dsimp only
      rw [div_pow,← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero d hy)])

namespace Twist

lemma eventually (hs : B.Twist d s x) : ∀ᶠ y in 𝓝 x, B.Twist d s y := by
  obtain ⟨i,h⟩ := B.some x
  exact ((B.open_v h).and (hs h).eventually).mono fun _ hy => twist_at hy.1 hy.2

lemma add (hs : B.Twist d s x) (ht : B.Twist d t x) :
    B.Twist d (fun y => s y + t y) x :=
  fun _ h => by simp only [add_div]; exact (hs h).add (ht h)

lemma const_mul (hs : B.Twist d s x) (c : ℂ) : B.Twist d (fun y => c * s y) x :=
  fun _ h => by simp only [mul_div_assoc]; exact regAt_const.mul (hs h)

lemma mul {e} (hs : B.Twist d s x) (ht : B.Twist e t x) :
    B.Twist (d+e) (fun y => s y * t y) x :=
  fun _ h => by simp only [pow_add, ← div_mul_div_comm]; exact (hs h).mul (ht h)

lemma pow (hs : B.Twist d s x) (n : ℕ) :
    B.Twist (d*n) (fun y => s y ^ n) x :=
  fun _ h => by simp only [pow_mul, ← div_pow]; exact (hs h).pow n

end Twist

def H (B : ProjectiveModel X ι) (d : ℕ) : Submodule ℂ (X → ℂ) where
  carrier := {s | ∀ x, B.Twist d s x}
  zero_mem' := fun _ _ _ => by simp only [Pi.zero_apply, zero_div]; exact regAt_const
  add_mem' hs ht x := (hs x).add (ht x)
  smul_mem' c _ hs x := (hs x).const_mul c

end ProjectiveModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
