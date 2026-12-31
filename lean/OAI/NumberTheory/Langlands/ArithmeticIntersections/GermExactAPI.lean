module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Pay

/-!
# Germ exactness API

Specialization at a germ commutes with lattice operations and arrow
push/pull. For fixed visible cuts, or varying (cheap) cuts. Paper 1
`transfer:kernel` (lines 1125–1133).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

/-- Exactness (depends on the excess bound). -/
class GermExactAPI : Prop extends GermSpecAPI where
  bar_inf {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (b : ℝ) {A : R.Bundle} {X Y : A.Cut} (hx : A.Visible X) (hy : A.Visible Y) :
    γ.bar A b (fun _ => X ⊓ Y) = γ.bar A b (fun _ => X) ⊓ γ.bar A b (fun _ => Y)
  bar_sup {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (b : ℝ) {A : R.Bundle} {X Y : A.Cut} (hx : A.Visible X) (hy : A.Visible Y) :
    γ.bar A b (fun _ => X ⊔ Y) = γ.bar A b (fun _ => X) ⊔ γ.bar A b (fun _ => Y)
  bar_push {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (A B : R.Bundle) (b : ℝ) (f : Mor A.obj B.obj) {X : A.Cut} (hx : A.Visible X) :
    γ.bar B b (fun _ => (A.map B f).push X) =
      γ.forward A B b f (γ.bar A b (fun _ => X))
  bar_pull {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (A B : R.Bundle) (b : ℝ) (f : Mor A.obj B.obj) {Y : B.Cut} (hy : B.Visible Y) :
    γ.bar A b (fun _ => (A.map B f).pull Y) =
      γ.backward A B b f (γ.bar B b (fun _ => Y))
  cheap_inf {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (b : ℝ) {A : R.Bundle} (hA : A.Neutral)
    {X Y : ℝ → A.Cut} (hx : A.Cheap X) (hy : A.Cheap Y) :
    γ.bar A b (fun n => X n ⊓ Y n) = γ.bar A b X ⊓ γ.bar A b Y
  cheap_sup {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (b : ℝ) {A : R.Bundle} (hA : A.Neutral)
    {X Y : ℝ → A.Cut} (hx : A.Cheap X) (hy : A.Cheap Y) :
    γ.bar A b (fun n => X n ⊔ Y n) = γ.bar A b X ⊔ γ.bar A b Y
  cheap_push {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (b : ℝ) {A B : R.Bundle} (hA : A.Neutral) (hB : B.Neutral) (f : Mor A.obj B.obj)
    {X : ℝ → A.Cut} (hx : A.Cheap X) :
    γ.bar B b (fun n => (A.map B f).push (X n)) = γ.forward A B b f (γ.bar A b X)
  cheap_pull {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P} (hg : γ.Good)
    (b : ℝ) {A B : R.Bundle} (hA : A.Neutral) (hB : B.Neutral) (f : Mor A.obj B.obj)
    {Y : ℝ → B.Cut} (hy : B.Cheap Y) :
    γ.bar A b (fun n => (A.map B f).pull (Y n)) = γ.backward A B b f (γ.bar B b Y)

namespace ReturnGerm.Good

export GermExactAPI (bar_inf bar_sup bar_push bar_pull cheap_inf cheap_sup cheap_push cheap_pull)

variable [GermExactAPI] {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P}
variable (hg : γ.Good) (b : ℝ) {A : R.Bundle}
include hg

lemma gap_bar {X Y : A.Cut} (hx : A.Visible X) (hy : A.Visible Y) :
    gap (γ.bar A b (fun _ => X)) (γ.bar A b (fun _ => Y)) = max b 0 * gap X Y := by
  rw [gap, ← hg.bar_inf b hx hy, hg.rk_bar_const, hg.rk_bar_const, gap, mul_sub]

lemma dist_bar {X Y : A.Cut} (hx : A.Visible X) (hy : A.Visible Y) :
    dist (γ.bar A b (fun _ => X)) (γ.bar A b (fun _ => Y)) = max b 0 * dist X Y := by
  change rdist _ _ = _ * rdist X Y
  rw [rdist, hg.gap_bar b hx hy, hg.gap_bar b hy hx, rdist, mul_add]

lemma gap_cheap (hA : A.Neutral) {X Y : ℝ → A.Cut} (hx : A.Cheap X) (hy : A.Cheap Y) :
    gap (γ.bar A b X) (γ.bar A b Y) = max b 0 * γ.lim fun i => gap (X i.1) (Y i.1) := by
  rw [gap, ← hg.cheap_inf b hA hx hy, hg.rk_bar, hg.rk_bar, γ.lim_gap, mul_sub]

lemma dist_cheap (hA : A.Neutral) {X Y : ℝ → A.Cut} (hx : A.Cheap X) (hy : A.Cheap Y) :
    dist (γ.bar A b X) (γ.bar A b Y) = max b 0 * γ.lim fun i => dist (X i.1) (Y i.1) := by
  change rdist _ _ = _ * γ.lim fun i => rdist (X i.1) (Y i.1)
  rw [rdist, hg.gap_cheap b hA hx hy, hg.gap_cheap b hA hy hx, γ.lim_rdist, mul_add]

end ReturnGerm.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections
