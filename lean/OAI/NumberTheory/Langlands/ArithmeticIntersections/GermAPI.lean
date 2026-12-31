module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
public import OAI.Combinatorics.Langlands.ScalesGap
public import OAI.NumberTheory.Langlands.Sb.BoxPlus

/-!
# Germ specialization API

Adds free masks to basic specialization properties. Arbitrary
specialization in a tensor factor acts like a free direct summand as
far as computing lengths in the other factor is concerned.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

/-- Specialized cylinders in one factor scale lengths on the other factor. -/
class GermMaskAPI : Prop extends GermSpecAPI where
  rk_inf_right {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (A B : R.Bundle) (b : ℝ) (X : γ.Cut A b) (Y : PIndex P → B.Cut) :
    rk (γ.left A B b X ⊓ γ.right A B b (γ.specialize B b Y)) =
      rk X * γ.lim fun i => rk (Y i)
  rk_inf_left {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (A B : R.Bundle) (b : ℝ) (X : PIndex P → A.Cut) (Y : γ.Cut B b) :
    rk (γ.right A B b Y ⊓ γ.left A B b (γ.specialize A b X)) =
      rk Y * γ.lim fun i => rk (X i)
  sp_boxPlus {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (A B : R.Bundle) (b : ℝ) (X : PIndex P → A.Cut) (Y : PIndex P → B.Cut) :
    γ.specialize (A.tensor B) b (fun i => (X i).boxPlus (Y i)) =
      γ.left A B b (γ.specialize A b X) ⊔ γ.right A B b (γ.specialize B b Y)
  sp_tensor {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (A B : R.Bundle) (b : ℝ) (X : PIndex P → A.Cut) (Y : PIndex P → B.Cut) :
    γ.specialize (A.tensor B) b (fun i => (tRight B.gen).sub (X i) ⊓ (tLeft A.gen).sub (Y i)) =
      γ.left A B b (γ.specialize A b X) ⊓ γ.right A B b (γ.specialize B b Y)

/-- Full germ specialization API. -/
class GermAPI : Prop extends GermMaskAPI, GermExactAPI

namespace ReturnGerm

open Combinatorics.Langlands

variable {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P}

lemma IsCylinder.scales {A B : R.Bundle} {s : ℝ} {F : ∀ b, γ.Cut A b → γ.Cut B b}
    (h : γ.IsCylinder A B s F) (b : ℝ) : ScalesGap s (F b) :=
  ⟨h.gap_map⟩

namespace Good

export GermMaskAPI (rk_inf_right rk_inf_left sp_boxPlus sp_tensor)

variable [GermMaskAPI] (hg : γ.Good) (A B : R.Bundle) (b : ℝ)
include hg

lemma inf_right (Y : PIndex P → B.Cut) :
    ScalesGap (γ.lim fun i => rk (Y i))
      (fun X => γ.left A B b X ⊓ γ.right A B b (γ.specialize B b Y)) :=
  ((γ.cyl_left A B).scales b).restrict _ fun _ => hg.rk_inf_right ..

lemma inf_left (X : PIndex P → A.Cut) :
    ScalesGap (γ.lim fun i => rk (X i))
      (fun Y => γ.right A B b Y ⊓ γ.left A B b (γ.specialize A b X)) :=
  ((γ.cyl_right A B).scales b).restrict _ fun _ => hg.rk_inf_left ..

lemma sup_right (Y : PIndex P → B.Cut) :
    ScalesGap (B.rank - γ.lim fun i => rk (Y i))
      (fun X => γ.left A B b X ⊔ γ.right A B b (γ.specialize B b Y)) :=
  ((γ.cyl_left A B).scales b).union (hg.inf_right A B b Y)

lemma sup_left (X : PIndex P → A.Cut) :
    ScalesGap (A.rank - γ.lim fun i => rk (X i))
      (fun Y => γ.right A B b Y ⊔ γ.left A B b (γ.specialize A b X)) :=
  ((γ.cyl_right A B).scales b).union (hg.inf_left A B b X)

lemma bar_boxPlus (X : ℝ → A.Cut) (Y : ℝ → B.Cut) :
    γ.bar (A.tensor B) b (fun n => (X n).boxPlus (Y n)) =
      γ.left A B b (γ.bar A b X) ⊔ γ.right A B b (γ.bar B b Y) :=
  hg.sp_boxPlus ..

lemma bar_tensor (X : ℝ → A.Cut) (Y : ℝ → B.Cut) :
    γ.bar (A.tensor B) b (fun n => (tRight B.gen).sub (X n) ⊓ (tLeft A.gen).sub (Y n)) =
      γ.left A B b (γ.bar A b X) ⊓ γ.right A B b (γ.bar B b Y) :=
  hg.sp_tensor ..

end Good
end ReturnGerm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
